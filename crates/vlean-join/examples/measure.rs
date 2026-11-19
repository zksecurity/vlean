//! Measure one node in a fresh memory-limited scope. Arguments: output prefix,
//! one or two child proof files. Two Replace children must chain at the selected subtree.
use eyre::{ensure, Result};
use openvm_stark_backend::{
    codec::{Decode, Encode},
    proof::Proof,
    prover::{stacked_pcs::StackedLayout, DeviceDataTransporter},
    StarkEngine,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use serde_json::json;
use std::{fs, path::PathBuf, sync::Arc, time::Instant};
use vlean_spike::{Engine, F, SC};
fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let out = PathBuf::from(
        args.next()
            .ok_or_else(|| eyre::eyre!("missing output prefix"))?,
    );
    let paths: Vec<_> = args.map(PathBuf::from).collect();
    let children = paths
        .iter()
        .map(|p| Ok(Proof::<SC>::decode_from_bytes(&fs::read(p)?)?))
        .collect::<Result<Vec<_>>>()?;
    ensure!((1..=2).contains(&children.len()));
    let (_, vk) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let vk = Arc::new(vk);
    let (first, recursive) = vlean_join::generate_keys(vk.clone())?;
    if let Ok(count) = std::env::var("VLEAN_CHAIN_LIFTS") {
        let count: usize = count.parse()?;
        ensure!(
            children.len() == 1 && count > 0,
            "one recursive child per lift"
        );
        let mut proof = children.into_iter().next().unwrap();
        let link = vlean_link::LinkProver::new(vk)?;
        let pins = vlean_join::expected_keys(&link, &first, &recursive)?;
        let mut source = vlean_import::Import::new();
        source.read(std::io::Cursor::new(include_str!(
            "../../../tests/lean/InitSelected.ndjson"
        )))?;
        let mut leaves = Vec::new();
        for name in ["Eq", "Eq.refl", "Eq.rec"] {
            let index = source
                .decls
                .iter()
                .position(|d| source.name_string(d.name) == name)
                .ok_or_else(|| eyre::eyre!("missing Init declaration {name}"))?;
            leaves.push(vlean_hash::leaf(&source.core(index as u32)));
        }
        let after = vlean_hash::leaf_tree(&leaves);
        let check = |p: &Proof<SC>| {
            vlean_join::verify_root(
                &first,
                &recursive,
                p,
                &pins,
                vlean_join::Before::Empty,
                after,
            )
        };
        check(&proof)?;
        ensure!(
            proof.public_values[0][0] == F::TWO,
            "requires a recursive child"
        );
        let start = Instant::now();
        for step in 1..=count {
            proof = recursive.prove(&[proof], vlean_join::Mode::Replace(&[]))?;
            ensure!(proof.public_values[0][49] == F::TWO);
            check(&proof)?;
            println!(
                "verified lift {step} of {count} at {:.2}s",
                start.elapsed().as_secs_f64()
            );
        }
        let bytes = proof.encode_to_vec()?;
        let report = json!({"lifts":count,"seconds":start.elapsed().as_secs_f64(),"scope_peak_bytes":scope_peak_bytes()?,
            "input":paths[0],"output":out.with_extension("proof"),"proof_bytes":bytes.len(),
            "before":vlean_hash::to_u32s(&vlean_hash::empty()),"after":vlean_hash::to_u32s(&after)});
        fs::write(out.with_extension("proof"), bytes)?;
        fs::write(
            out.with_extension("json"),
            serde_json::to_vec_pretty(&report)?,
        )?;
        return Ok(());
    }
    let flag = children[0].public_values[0][0].as_canonical_u32();
    let key = if flag == 0 { &first } else { &recursive };
    let pk = key.proving_key();
    let engine = Engine::new(pk.params.clone());
    let target = children[0].public_values[1][8..].try_into()?;
    let path_len = std::env::var("VLEAN_REPLACE_LEVELS").map_or(Ok(0usize), |x| x.parse())?;
    ensure!(path_len <= 256);
    let mut path = Vec::with_capacity(path_len);
    for i in 0..path_len {
        let sibling = [F::from_usize(i + 1); 8];
        path.push(vlean_link::Level {
            sibling,
            current_on_right: false,
        });
    }
    let now = Instant::now();
    use vlean_join::{Item, Mode};
    let items = [
        Item::Open(target, &[]),
        Item::Empty,
        Item::Branch,
        Item::Open(target, &[]),
        Item::Branch,
    ];
    let rearrange = std::env::var_os("VLEAN_REARRANGE").is_some();
    let ctx = key.proving_ctx(
        &children,
        if rearrange {
            Mode::Rearrange(&items)
        } else {
            Mode::Replace(&path)
        },
    )?;
    let trace_s = now.elapsed().as_secs_f64();
    let params = &pk.params;
    let mut slots = 0;
    let mut dims = vec![];
    let mut widths = vec![];
    let mut tables = vec![];
    for (i, a) in pk.per_air.iter().enumerate() {
        let mut height = 0;
        let mut live = 0;
        if let Some((_, t)) = ctx.per_trace.iter().find(|(idx, _)| *idx == i) {
            height = t.height();
            let log = height.ilog2() as usize;
            dims.push((a.vk.params.width.common_main, log));
            for &w in &a.vk.params.width.cached_mains {
                widths.push(
                    StackedLayout::new(params.l_skip, params.log_stacked_height(), vec![(w, log)])?
                        .width(),
                );
            }
            slots += height.max(1 << params.l_skip) * a.vk.num_interactions();
            let m = &t.common_main;
            live = match i {
                0 => children.len(),
                1 => 1,
                2 => 0,
                // The cached expression table reserves one row per DAG record.
                3 => t.cached_mains[0]
                    .trace
                    .values
                    .chunks_exact(t.cached_mains[0].trace.width)
                    .filter(|r| r.iter().any(|x| *x != F::ZERO))
                    .count(),
                21 | 40 => height, // fixed lookup domains
                _ => m
                    .values
                    .chunks_exact(m.width)
                    .filter(|r| match i {
                        19 => r[1] + r[3] == F::ONE, // includes the per-proof summary
                        15 | 26..=28 | 30 | 31 => r[1] == F::ONE,
                        16 => r[4] == F::ONE, // first transcript mask
                        17 => r[m.width - 1] != F::ZERO || r[m.width - 2] != F::ZERO,
                        18 => r[2] == F::ONE,
                        29 => r[1] + r[2] == F::ONE, // includes reserved stacking rows
                        35 => r[9] == F::ONE,
                        42 | 43 => r[0] + r[1] == F::ONE,
                        44 => r[0] + r[1] + r[2] == F::ONE,
                        _ => r[0] == F::ONE,
                    })
                    .count(),
            };
        }
        tables.push(json!({"air":i,"name":a.air_name,"columns":a.vk.params.width.total_width(),"constraints":a.vk.symbolic_constraints.constraints.constraint_idx.len(),"slots":a.vk.num_interactions(),"height":height,"live_or_reserved":live}));
    }
    dims.sort_by_key(|d| std::cmp::Reverse(d.1));
    widths.insert(
        0,
        StackedLayout::new(params.l_skip, params.log_stacked_height(), dims)?.width(),
    );
    let mut report = json!({"tables":tables,"stacked_widths":widths,"lifted_interactions":slots,"trace_seconds":trace_s,"vk_bits":key.soundness_bits,"child_flag":flag,"child_depths":children.iter().map(|p|p.public_values[0][49].as_canonical_u32()).collect::<Vec<_>>(),"child_stacked_widths":children.iter().map(|p|p.stacking_proof.stacking_openings.iter().map(Vec::len).collect::<Vec<_>>()).collect::<Vec<_>>()});
    fs::write(
        out.with_extension("json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    ensure!(
        widths.iter().sum::<usize>() <= params.w_stack
            && slots < (params.logup.max_interaction_count as usize)
            && ctx
                .per_trace
                .iter()
                .all(|(_, t)| t.height() <= 1 << params.log_stacked_height()),
        "trace exceeds internal parameters"
    );
    report["replace_levels"] = path_len.into();
    report["load_before_prove"] = fs::read_to_string("/proc/loadavg")?.trim().into();
    report["child_before_roots"] = json!(children
        .iter()
        .map(|p| p.public_values[1][..8]
            .iter()
            .map(|x| x.as_canonical_u32())
            .collect::<Vec<_>>())
        .collect::<Vec<_>>());
    let now = Instant::now();
    let proof = engine
        .prove(&engine.device().transport_pk_to_device(pk), ctx)
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    report["prove_seconds"] = now.elapsed().as_secs_f64().into();
    engine
        .verify(&pk.get_vk(), &proof)
        .map_err(|e| eyre::eyre!("native verify {e:?}"))?;
    report["statement"] = json!(proof.public_values[1]
        .iter()
        .map(|x| x.as_canonical_u32())
        .collect::<Vec<_>>());
    let bytes = proof.encode_to_vec()?;
    report["proof_bytes"] = bytes.len().into();
    report["scope_peak_bytes"] = scope_peak_bytes()?.into();
    fs::write(out.with_extension("proof"), bytes)?;
    fs::write(
        out.with_extension("json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    Ok(())
}

fn scope_peak_bytes() -> Result<u64> {
    let cg = fs::read_to_string("/proc/self/cgroup")?;
    Ok(fs::read_to_string(
        PathBuf::from("/sys/fs/cgroup")
            .join(cg.trim().trim_start_matches("0::/"))
            .join("memory.peak"),
    )?
    .trim()
    .parse::<u64>()?)
}
