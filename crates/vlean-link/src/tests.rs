use super::*;
use openvm_stark_backend::{
    codec::{Decode, Encode},
    prover::stacked_pcs::StackedLayout,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use std::{fs, io::Cursor, time::Instant};
use vlean_hash::{self as hash, Digest};
use vlean_trace::{
    certificate::{emit_selected, Boundary as KernelBoundary},
    env,
};

#[test]
fn weak_kernel_key_is_rejected() {
    let mut params = app_params_with_100_bits_security(24);
    params.logup.pow_bits = 0;
    let (_, vk) = vlean_circuit::KernelCircuit::new().keygen(&Engine::new(params));
    let err = LinkProver::new(Arc::new(vk))
        .err()
        .expect("weak kernel key");
    assert!(err.to_string().starts_with("kernel soundness"));
}

#[test]
fn native_compression_matches_recursion_poseidon2() -> Result<()> {
    use openvm_poseidon2_air::{Poseidon2Config, Poseidon2SubChip};
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (_, kernel) = vlean_circuit::KernelCircuit::new().keygen(&engine);
    let link = LinkProver::new(Arc::new(kernel))?;
    let dag = &link.pk.per_air[17].vk.symbolic_constraints;
    // Generate the witness with the stock subchip, then evaluate the registered AIR.
    let chip = Poseidon2SubChip::<F, 1>::new(Poseidon2Config::default().constants);
    for input in [
        [F::ZERO; 16],
        std::array::from_fn(F::from_usize),
        std::array::from_fn(|i| -F::from_usize(i * i + 1)),
    ] {
        let native = hash::compress(
            input[..8].try_into().unwrap(),
            input[8..].try_into().unwrap(),
        );
        let mut row = chip.generate_trace(vec![input]).values;
        row.extend([F::ZERO, F::ONE]); // one compression, zero permutation lookups
        let values = vlean_spike::interactions::eval_all(
            &dag.constraints.nodes,
            &row,
            &row,
            &[],
            true,
            true,
        );
        assert!(dag
            .constraints
            .constraint_idx
            .iter()
            .all(|&i| values[i] == F::ZERO));
        let mut active = dag
            .interactions
            .iter()
            .filter(|slot| values[slot.count] != F::ZERO);
        let compression = active.next().unwrap();
        assert!(active.next().is_none());
        assert_eq!(values[compression.count], -F::ONE);
        let message: Vec<_> = compression.message.iter().map(|&i| values[i]).collect();
        assert_eq!(message, [input.as_slice(), &native].concat());
    }
    Ok(())
}

fn standalone(
    trusted_vk: &MultiStarkVerifyingKey<SC>,
    proof: &Proof<SC>,
    pin: VkCommit<F>,
    expected_pre_hash: Digest,
    before: Digest,
    after: Digest,
) -> Result<()> {
    ensure!(trusted_vk.pre_hash == expected_pre_hash, "link VK pin");
    let mut meta = [F::ZERO; 66];
    meta[1..9].copy_from_slice(&pin.cached_commit);
    meta[9..17].copy_from_slice(&pin.vk_pre_hash);
    ensure!(
        proof.public_values.len() == 47
            && proof.trace_vdata.len() == 47
            && proof.public_values[2..].iter().all(Vec::is_empty),
        "link public value layout"
    );
    ensure!(proof.public_values[0] == meta, "K key or layer metadata");
    ensure!(
        proof.public_values[1] == [before, after].concat(),
        "link statement"
    );
    ensure!(
        proof
            .trace_vdata
            .iter()
            .enumerate()
            .all(|(i, t)| i == 3 || t.as_ref().is_none_or(|v| v.cached_commitments.is_empty()))
            && proof
                .trace_vdata
                .get(3)
                .and_then(Option::as_ref)
                .is_some_and(|v| v.cached_commitments.as_slice() == [pin.cached_commit]),
        "actual K DAG commitment"
    );
    Engine::new(trusted_vk.inner.params.clone())
        .verify(trusted_vk, proof)
        .map_err(|e| eyre::eyre!("link STARK: {e:?}"))?;
    Ok(())
}

const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
fn check_batch(names: &[&str], empty_exports: bool) -> Result<()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _guard = LOCK.lock().unwrap();
    // Add a definition with exactly one dependency for a real depth-zero import proof.
    let fixture = if names == ["idAlias"] {
        format!(
            r#"{INIT}{{"in":60,"str":{{"pre":0,"str":"idAlias"}}}}
{{"ie":150,"const":{{"name":1,"us":[1]}}}}
{{"def":{{"all":[60],"hints":{{"regular":2}},"levelParams":[2],"name":60,"safety":"safe","type":4,"value":150}}}}
"#
        )
    } else {
        INIT.to_owned()
    };
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(&fixture))?;
    let (env, ds) = env::load(Cursor::new(&fixture)).map_err(eyre::Report::msg)?;
    let base = KernelBoundary::from_export(&env, &ds, &mut source)?;
    let mut cert = emit_selected(
        env,
        ds,
        base,
        &names.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
    )?;
    if empty_exports {
        cert.exports.clear();
    }
    if names == ["id"] {
        assert!(cert.imports.is_empty());
        assert_eq!(cert.exports.len(), 1);
    }
    let checked = vlean_refcheck::check(&cert)?;
    // Resolve export addresses in the independent importer, preserving K order.
    let mut expected = vec![];
    for c in &checked.exports {
        let id = source
            .decls
            .iter()
            .position(|d| hash::to_u32s(&d.address) == c.address)
            .unwrap();
        expected.push(hash::leaf(&source.core(id as u32)));
    }
    let subject = hash::leaf_tree(&expected);
    let k = vlean_circuit::KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = k.keygen(&engine);
    let kproof = vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&cert, &vk)?)?;
    let (openings, context, qs) = make_openings(&checked, 0);
    if names == ["idAlias"] {
        assert_eq!(openings.len(), 1);
        assert!(openings[0].path.is_empty());
    }
    let boundary = Boundary {
        before: context,
        anchor: context,
        anchor_path: &[],
        append: false,
        imports: &openings,
        export_payloads: &qs,
    };
    let link = LinkProver::new(Arc::new(vk))?;
    let proof = link.prove(&kproof, &boundary)?;
    let (trusted_vk, pin) = trusted_keys()?;
    standalone(
        &trusted_vk,
        &proof,
        pin,
        link.pk.get_vk().pre_hash,
        context,
        subject,
    )?;
    let mut other = pin;
    other.vk_pre_hash[0] += F::ONE;
    assert!(standalone(
        &trusted_vk,
        &proof,
        other,
        trusted_vk.pre_hash,
        context,
        subject
    )
    .unwrap_err()
    .to_string()
    .contains("K key"));
    let mut bad = proof.clone();
    bad.trace_vdata[3]
        .as_mut()
        .unwrap()
        .cached_commitments
        .clear();
    assert!(standalone(
        &trusted_vk,
        &bad,
        pin,
        link.pk.get_vk().pre_hash,
        context,
        subject
    )
    .unwrap_err()
    .to_string()
    .contains("actual K DAG"));
    let mut spoofed = pin;
    spoofed.cached_commit[0] += F::ONE;
    let mut bad = proof.clone();
    bad.public_values[0][1] += F::ONE;
    assert!(standalone(
        &trusted_vk,
        &bad,
        spoofed,
        trusted_vk.pre_hash,
        context,
        subject
    )
    .unwrap_err()
    .to_string()
    .contains("actual K DAG"));
    if names == ["id"] {
        negative::check_proof_count(&link, &kproof, &boundary);
        for path in [
            vec![],
            vec![
                Level {
                    sibling: hash::empty(),
                    current_on_right: true,
                },
                Level {
                    sibling: subject,
                    current_on_right: false,
                },
                Level {
                    sibling: hash::node(&subject, &subject),
                    current_on_right: true,
                },
            ],
        ] {
            let anchor = subject;
            let mut before = anchor;
            let mut after = hash::node(&anchor, &subject);
            for level in &path {
                let parent = |value| {
                    if level.current_on_right {
                        hash::node(&level.sibling, &value)
                    } else {
                        hash::node(&value, &level.sibling)
                    }
                };
                before = parent(before);
                after = parent(after);
            }
            let placed = Boundary {
                before,
                anchor,
                anchor_path: &path,
                append: true,
                ..boundary
            };
            let proof = link.prove(&kproof, &placed)?;
            standalone(
                &trusted_vk,
                &proof,
                pin,
                link.pk.get_vk().pre_hash,
                before,
                after,
            )?;
        }
    }
    Ok(())
}

fn make_openings(
    checked: &vlean_refcheck::CheckedBatch,
    min_depth: usize,
) -> (Vec<Opening>, Digest, Vec<Digest>) {
    let cores: Vec<_> = checked
        .imports
        .iter()
        .map(|x| {
            hash::core(
                &hash::from_u32s(x.address),
                &hash::from_u32s(x.info),
                &hash::from_u32s(x.axioms),
            )
        })
        .collect();
    let mut leaves: Vec<_> = cores.iter().map(hash::leaf).collect();
    let mut openings: Vec<_> = cores
        .iter()
        .map(|&core| Opening { core, path: vec![] })
        .collect();
    leaves.resize(leaves.len().next_power_of_two(), hash::empty());
    let frontier_depth = leaves.len().ilog2() as usize;
    let mut empty = hash::empty();
    // Space the actual imports across the depth-20 context. Fold homogeneous
    // empty subtrees without materializing a million leaves.
    for _ in frontier_depth..min_depth {
        for o in &mut openings {
            o.path.push(Level {
                sibling: empty,
                current_on_right: false,
            });
        }
        for d in &mut leaves {
            *d = hash::node(d, &empty);
        }
        empty = hash::node(&empty, &empty);
    }
    let mut level = 0;
    while leaves.len() > 1 {
        for (i, o) in openings.iter_mut().enumerate() {
            let pos = i >> level;
            o.path.push(Level {
                sibling: leaves[pos ^ 1],
                current_on_right: pos % 2 == 1,
            });
        }
        leaves = leaves
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| hash::node(&p[0], &p[1]))
            .collect();
        level += 1;
    }
    let qs: Vec<_> = checked
        .exports
        .iter()
        .map(|c| {
            hash::compress(
                &hash::compress(&hash::from_u32s(c.address), &hash::from_u32s(c.info)),
                &hash::from_u32s(c.axioms),
            )
        })
        .collect();
    (openings, leaves[0], qs)
}

fn trusted_keys() -> Result<(MultiStarkVerifyingKey<SC>, VkCommit<F>)> {
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (_, expected_k) = vlean_circuit::KernelCircuit::new().keygen(&engine);
    let expected_k = Arc::new(expected_k);
    let sub = SubCircuit::new_with_options(
        expected_k.clone(),
        VerifierConfig {
            continuations_enabled: true,
            ..Default::default()
        },
    );
    let parent_engine = Engine::new(leaf_params_with_100_bits_security());
    let pin = VkCommit {
        cached_commit: generator(&sub)
            .commit_child_vk(&parent_engine, &expected_k)
            .commitment,
        vk_pre_hash: expected_k.pre_hash,
    };
    let trusted_vk = LinkProver::new(expected_k)?.pk.get_vk();
    Ok((trusted_vk, pin))
}

#[test]
#[ignore = "requires an emitted Init certificate and its real_fit K proof"]
fn measure_link() -> Result<()> {
    let cert = vlean_cert::Certificate::read(
        fs::File::open(std::env::var("VLEAN_LINK_CERT")?)?,
        vlean_cert::Format::Bincode,
        1 << 30,
    )?;
    let checked = vlean_refcheck::check(&cert)?;
    drop(cert);
    let (openings, context, qs) = make_openings(&checked, 20);
    ensure!(!openings.is_empty(), "measurement needs import openings");
    assert!(openings.iter().all(|o| o.path.len() == 20));
    let prefix = std::path::PathBuf::from(std::env::var("VLEAN_LINK_CHILD")?);
    let kproof = Proof::decode_from_bytes(&fs::read(prefix.with_extension("proof"))?)?;
    let vk = bincode::deserialize(&fs::read(prefix.with_extension("vk"))?)?;
    let link = LinkProver::new(Arc::new(vk))?;
    // The cached expression trace reserves every child DAG node, plus one row
    // per multiplicity, message component and bus index of each interaction.
    let dag_rows: usize = link
        .kernel
        .inner
        .per_air
        .iter()
        .map(|a| {
            a.symbolic_constraints.constraints.nodes.len()
                + a.symbolic_constraints
                    .interactions
                    .iter()
                    .map(|i| i.message.len() + 2)
                    .sum::<usize>()
        })
        .sum();
    let (trusted_vk, pin) = trusted_keys()?;
    let subject = hash::leaf_tree(
        &checked
            .exports
            .iter()
            .map(|c| {
                hash::leaf(&hash::core(
                    &hash::from_u32s(c.address),
                    &hash::from_u32s(c.info),
                    &hash::from_u32s(c.axioms),
                ))
            })
            .collect::<Vec<_>>(),
    );
    let boundary = Boundary {
        before: context,
        anchor: context,
        anchor_path: &[],
        append: false,
        imports: &openings,
        export_payloads: &qs,
    };
    let start = Instant::now();
    let ctx = link.proving_ctx(&kproof, &boundary)?;
    let load_before = fs::read_to_string("/proc/loadavg")?;
    let setup = start.elapsed().as_secs_f64();
    let mut dimensions = vec![];
    let tables: Vec<_> = ctx
        .per_trace
        .iter()
        .map(|(i, t)| {
            let air = &link.pk.per_air[*i];
            let a = &air.vk;
            dimensions.push((a.params.width.common_main, t.height().ilog2() as usize));
            let m = &t.common_main;
            let live = if air.air_name.contains("Poseidon2Air") {
                Some(
                    m.values
                        .chunks_exact(m.width)
                        .filter(|r| r[m.width - 1] != F::ZERO || r[m.width - 2] != F::ZERO)
                        .count(),
                )
            } else if air.air_name.contains("FinalPolyQueryEvalAir") {
                Some(
                    m.values
                        .chunks_exact(m.width)
                        .filter(|r| r[0] == F::ONE)
                        .count(),
                )
            } else {
                None
            };
            serde_json::json!({
                "enabled_rows":live, "id":i, "name":air.air_name, "height":t.height(),
                "columns":a.params.width.total_width(),
                "constraints":a.symbolic_constraints.constraints.constraint_idx.len(),
                "interactions":a.num_interactions(), "degree":a.max_constraint_degree,
            })
        })
        .collect();
    dimensions.sort_by_key(|(_, h)| std::cmp::Reverse(*h));
    let params = &link.pk.params;
    let common =
        StackedLayout::new(params.l_skip, params.log_stacked_height(), dimensions)?.width();
    let start = Instant::now();
    let proof = link
        .engine
        .prove(&link.device_pk, ctx)
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    let elapsed = start.elapsed().as_secs_f64();
    standalone(
        &trusted_vk,
        &proof,
        pin,
        link.pk.get_vk().pre_hash,
        context,
        subject,
    )?;
    if let Ok(path) = std::env::var("VLEAN_LINK_PROOF") {
        fs::write(path, proof.encode_to_vec()?)?;
    }
    let path = std::env::var("VLEAN_LINK_REPORT")?;
    let group = fs::read_to_string("/proc/self/cgroup")?;
    let peak = fs::read_to_string(format!(
        "/sys/fs/cgroup/{}/memory.peak",
        group.trim().trim_start_matches("0::/")
    ))?;
    let report = serde_json::json!({
        "imports":openings.len(),"exports":qs.len(),"depth":20,
        "trace_s":setup,"prove_s":elapsed,"proof_bytes":proof.encode_to_vec()?.len(),
        "test_scope_peak_bytes":peak.trim().parse::<u64>()?,"airs":tables,
        "common_stacked_width":common,
        "stacked_width":proof.stacking_proof.stacking_openings.iter().map(Vec::len).sum::<usize>(),
        "cached_dag_rows_from_vk":dag_rows, "load_before_prove":load_before.trim(),
        "load_end":fs::read_to_string("/proc/loadavg")?.trim(),
        "vk_soundness_bits":link.soundness_bits,
    });
    fs::write(path, serde_json::to_vec_pretty(&report)?)?;
    Ok(())
}

#[test]
fn init_many_imports_and_several_exports() {
    check_batch(
        &[
            "id",
            "Function.comp",
            "Function.const",
            "Eq.symm",
            "Eq.trans",
        ],
        false,
    )
    .unwrap();
}
#[test]
fn singleton_export_without_imports() {
    check_batch(&["id"], false).unwrap();
}
#[test]
fn empty_exports() {
    check_batch(&["Eq.symm"], true).unwrap();
}

#[test]
fn singleton_import_at_depth_zero() {
    check_batch(&["idAlias"], false).unwrap();
}

mod audit;
mod negative;
