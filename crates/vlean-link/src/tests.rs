use super::*;
use openvm_stark_backend::{
    codec::Encode, prover::stacked_pcs::StackedLayout, soundness::SoundnessCalculator,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use std::{fs, io::Cursor, time::Instant};
use vlean_hash::{self as hash, Digest};
use vlean_trace::{
    certificate::{emit_selected, Boundary as KernelBoundary},
    env,
};

fn standalone(
    link: &LinkProver,
    proof: &Proof<SC>,
    pin: VkCommit<F>,
    subject: Digest,
    context: Digest,
) -> Result<()> {
    link.engine
        .verify(&link.pk.get_vk(), proof)
        .map_err(|e| eyre::eyre!("link STARK: {e:?}"))?;
    let mut meta = [F::ZERO; 66];
    meta[1..9].copy_from_slice(&pin.cached_commit);
    meta[9..17].copy_from_slice(&pin.vk_pre_hash);
    ensure!(proof.public_values[0] == meta, "K key or layer metadata");
    ensure!(
        proof.public_values[1] == [subject, context].concat(),
        "link statement"
    );
    ensure!(
        proof
            .trace_vdata
            .get(3)
            .and_then(Option::as_ref)
            .and_then(|v| v.cached_commitments.first())
            == Some(&pin.cached_commit),
        "actual K DAG commitment"
    );
    Ok(())
}

const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
fn check_batch(names: &[&str], empty_exports: bool, sizing: bool) -> Result<()> {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(INIT))?;
    let (env, ds) = env::load(Cursor::new(INIT)).map_err(eyre::Report::msg)?;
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
    let checked = vlean_refcheck::check(&cert)?;
    if names == ["id"] {
        assert!(cert.imports.is_empty());
        assert_eq!(cert.exports.len(), 1);
    }
    // K permits repeated import occurrences, including unused ones. Repeat actual
    // openings to exercise a large committed boundary on the small Init fixture.
    if sizing {
        cert.imports = cert.imports.iter().cycle().take(384).cloned().collect();
        assert_eq!(cert.imports.len(), 384);
    }
    let cores: Vec<_> = cert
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
    let mut leaves: Vec<_> = cores.iter().map(|x| hash::leaf(x, 0).unwrap()).collect();
    let mut openings: Vec<_> = cores
        .iter()
        .map(|&core| Opening {
            core,
            stratum: 0,
            path: vec![],
        })
        .collect();
    leaves.resize(leaves.len().next_power_of_two(), hash::empty());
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
            .chunks_exact(2)
            .map(|p| hash::node(&p[0], &p[1]))
            .collect();
        level += 1;
    }
    let mut context = leaves[0];
    if sizing {
        for _ in level..20 {
            for o in &mut openings {
                o.path.push(Level {
                    sibling: hash::empty(),
                    current_on_right: false,
                });
            }
            context = hash::node(&context, &hash::empty());
        }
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
    // Resolve export addresses in the independent importer, preserving K order.
    let mut expected = vec![];
    for c in &checked.exports {
        let id = source
            .decls
            .iter()
            .position(|d| hash::to_u32s(&d.address) == c.address)
            .unwrap();
        expected.push(hash::leaf(&source.core(id as u32), 1)?);
    }
    let subject = hash::leaf_tree(&expected);
    let k = vlean_circuit::KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = k.keygen(&engine);
    let link = LinkProver::new(Arc::new(vk.clone()))?;
    let kproof = vlean_spike::kernel::circuit::prove(&engine, &pk, &k.traces(&cert, &vk)?)?;
    let boundary = Boundary {
        context,
        stratum: 1,
        imports: &openings,
        export_payloads: &qs,
    };
    let start = Instant::now();
    let ctx = link.proving_ctx(&kproof, &boundary)?;
    let setup = start.elapsed().as_secs_f64();
    let mut dimensions = vec![];
    let tables: Vec<_> = ctx
        .per_trace
        .iter()
        .map(|(i, t)| {
            let air = &link.pk.per_air[*i];
            let a = &air.vk;
            dimensions.push((a.params.width.common_main, t.height().ilog2() as usize));
            serde_json::json!({
                "id":i, "name":air.air_name, "height":t.height(),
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
    standalone(&link, &proof, link.kernel_pin(), subject, context)?;
    let mut other = link.kernel_pin();
    other.vk_pre_hash[0] += F::ONE;
    assert!(standalone(&link, &proof, other, subject, context)
        .unwrap_err()
        .to_string()
        .contains("K key"));
    if sizing {
        if let Some(path) = std::env::var_os("VLEAN_LINK_REPORT") {
            let group = fs::read_to_string("/proc/self/cgroup")?;
            let peak = fs::read_to_string(format!(
                "/sys/fs/cgroup/{}/memory.peak",
                group.trim().trim_start_matches("0::/")
            ))?;
            let report = serde_json::json!({"imports":openings.len(),"exports":qs.len(),"depth":20,"trace_s":setup,"prove_s":elapsed,"proof_bytes":proof.encode_to_vec()?.len(),"test_scope_peak_bytes":peak.trim().parse::<u64>()?,"airs":tables,"common_stacked_width":common,"stacked_width":proof.stacking_proof.stacking_openings.iter().map(Vec::len).sum::<usize>(),"vk_soundness_bits":SoundnessCalculator::calculate_from_vk(&link.pk.get_vk()).total_bits});
            fs::write(path, serde_json::to_vec_pretty(&report)?)?;
        }
    }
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
        true,
    )
    .unwrap();
}
#[test]
fn singleton_export_without_imports() {
    check_batch(&["id"], false, false).unwrap();
}
#[test]
fn empty_exports() {
    check_batch(&["Eq.symm"], true, false).unwrap();
}

mod attacks;
