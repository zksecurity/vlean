//! Run each stage in a separate memory-limited cgroup.
use std::{fs, path::Path, sync::Arc, time::Instant};

use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::VerifierCircuitType;
use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::{
    codec::{Decode, Encode},
    keygen::types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
    proof::Proof,
    prover::{
        stacked_pcs::StackedLayout, AirProvingContext, DeviceDataTransporter, ProvingContext,
    },
    soundness::SoundnessCalculator,
    StarkEngine,
};
use openvm_stark_sdk::config::{
    app_params_with_100_bits_security, internal_params_with_100_bits_security,
    leaf_params_with_100_bits_security,
};
use p3_field::PrimeCharacteristicRing;
use serde_json::json;
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR};
use vlean_prove::KernelTraces;
use vlean_spike::{
    agg::{AggProver, ChildKind},
    Engine, SC,
};

fn measure(
    engine: &Engine,
    pk: &MultiStarkProvingKey<SC>,
    ctx: ProvingContext<CpuBackend<SC>>,
    out: &Path,
    names: Vec<String>,
    start: Instant,
) -> Result<Proof<SC>> {
    let vk = pk.get_vk();
    let mut heights = vec![0; names.len()];
    for (id, air) in &ctx.per_trace {
        heights[*id] = air.height();
    }
    let mut cells = 0;
    let airs: Vec<_> = vk.inner.per_air.iter().enumerate().map(|(i, air)| {
        let columns = air.params.width.total_width();
        cells += columns * heights[i];
        json!({"id":i,"name":names[i],"height":heights[i],"columns":columns,
            "interactions":air.num_interactions(),"constraints":air.symbolic_constraints.constraints.constraint_idx.len()})
    }).collect();
    let mut report = json!({"airs":airs,"cells":cells,"vk_soundness_bits":SoundnessCalculator::calculate_from_vk(&vk).total_bits,
        "load_before_prove":fs::read_to_string("/proc/loadavg")?.trim(),"setup_s":start.elapsed().as_secs_f64()});
    // Column zero is is_enabled in the pinned FinalPolyQueryEvalCols.
    if let Some((_, air)) = ctx
        .per_trace
        .iter()
        .find(|(i, _)| names[*i].contains("FinalPolyQueryEvalAir"))
    {
        report["final_poly_query_live_rows"] = air
            .common_main
            .values
            .chunks_exact(air.common_main.width)
            .filter(|row| row[0] == vlean_spike::F::ONE)
            .count()
            .into();
    }
    let mut dims = ctx
        .per_trace
        .iter()
        .map(|(i, air)| {
            (
                vk.inner.per_air[*i].params.width.common_main,
                air.height().ilog2() as usize,
            )
        })
        .collect::<Vec<_>>();
    dims.sort_by_key(|&(_, height)| std::cmp::Reverse(height));
    let params = &vk.inner.params;
    report["common_stacked_width"] =
        StackedLayout::new(params.l_skip, params.log_stacked_height(), dims)?
            .width()
            .into();
    fs::write(
        out.with_extension("json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    let now = Instant::now();
    let d_pk = engine.device().transport_pk_to_device(pk);
    report["transport_s"] = now.elapsed().as_secs_f64().into();
    let now = Instant::now();
    let proof = engine.prove(&d_pk, ctx).map_err(|e| eyre::eyre!("{e:?}"))?;
    report["prove_s"] = now.elapsed().as_secs_f64().into();
    let now = Instant::now();
    engine
        .verify(&vk, &proof)
        .map_err(|e| eyre::eyre!("{e:?}"))?;
    report["verify_s"] = now.elapsed().as_secs_f64().into();
    report["stacked_width"] = proof
        .stacking_proof
        .stacking_openings
        .iter()
        .map(Vec::len)
        .sum::<usize>()
        .into();
    let bytes = proof.encode_to_vec()?;
    report["proof_bytes"] = bytes.len().into();
    fs::write(out.with_extension("proof"), bytes)?;
    fs::write(out.with_extension("vk"), bincode::serialize(&vk)?)?;
    let cg = fs::read_to_string("/proc/self/cgroup")?;
    let path = Path::new("/sys/fs/cgroup").join(cg.trim().strip_prefix("0::/").unwrap());
    report["memory_peak_bytes"] = fs::read_to_string(path.join("memory.peak"))?
        .trim()
        .parse::<u64>()?
        .into();
    report["load_end"] = fs::read_to_string("/proc/loadavg")?.trim().into();
    fs::write(
        out.with_extension("json"),
        serde_json::to_vec_pretty(&report)?,
    )?;
    Ok(proof)
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [stage, input, output] = args.as_slice() else {
        eyre::bail!("expected kernel|link|join INPUT OUTPUT_PREFIX")
    };
    let out = Path::new(output);
    let start = Instant::now();
    if stage == "kernel" {
        let cert = vlean_cert::Certificate::read(
            fs::File::open(input)?,
            vlean_cert::Format::Bincode,
            1 << 30,
        )?;
        let checked = vlean_refcheck::check(&cert)?;
        assert_eq!(
            (IMPORTS_AIR, EXPORTS_AIR),
            (
                vlean_spike::kernel::air_id::IMPORT,
                vlean_spike::kernel::air_id::EXPORT
            )
        );
        let circuit = KernelCircuit::new();
        let engine = Engine::new(app_params_with_100_bits_security(24));
        let (pk, vk) = circuit.keygen(&engine);
        let traces = circuit.traces(&cert, &vk)?;
        let names = (0..traces.len())
            .map(|i| circuit.air_name(i).unwrap().to_owned())
            .collect();
        let live_rows = |rule| {
            let (air, selector) = circuit.locate(rule).unwrap();
            traces[air].as_ref().map_or(0, |trace| {
                trace
                    .matrix
                    .values
                    .chunks_exact(trace.matrix.width)
                    .filter(|row| row[selector.unwrap_or(0)] == vlean_spike::F::ONE)
                    .count()
            })
        };
        let mut openings = std::collections::BTreeSet::new();
        for row in cert.rules.iter().filter(|r| r.rule == "block-type") {
            let [u, params, count] = ["u", "params", "count"].map(|key| match row.fields[key] {
                vlean_cert::Field::Integer(n) => n,
                _ => unreachable!("checked natural field"),
            });
            let vlean_cert::Field::Digests(specs) = &row.fields["specs"] else {
                unreachable!("checked block opening");
            };
            openings.insert((u, params, count, specs));
        }
        let absorptions: usize = openings.iter().map(|(_, _, _, specs)| specs.len()).sum();
        let prefix_rows = live_rows("block-spec-prefix");
        ensure!(
            prefix_rows == openings.len() + absorptions,
            "block prefix row count"
        );
        println!(
            "{}",
            json!({
                "certificate_rule_rows": cert.rules.len(),
                "block_type_rows_and_terminal_lookups": live_rows("block-type"),
                "distinct_block_openings": openings.len(),
                "block_spec_prefix_rows": prefix_rows,
                "block_spec_absorptions_and_recursive_lookups": absorptions,
            })
        );
        drop(cert);
        let ctx = ProvingContext::new(
            traces
                .into_iter()
                .enumerate()
                .filter_map(|(i, t)| {
                    t.map(|t| (i, AirProvingContext::simple(t.matrix, t.public_values)))
                })
                .collect(),
        );
        let proof = measure(&engine, &pk, ctx, out, names, start)?;
        ensure!(proof.public_values[IMPORTS_AIR] == vlean_hash::from_u32s(checked.import_chain));
        ensure!(proof.public_values[EXPORTS_AIR] == vlean_hash::from_u32s(checked.export_root));
    } else {
        let prefix = Path::new(input);
        let child_vk: MultiStarkVerifyingKey<SC> =
            bincode::deserialize(&fs::read(prefix.with_extension("vk"))?)?;
        let child = Proof::decode_from_bytes(&fs::read(prefix.with_extension("proof"))?)?;
        let (params, layer, kind, children) = match stage.as_str() {
            "link" => (
                leaf_params_with_100_bits_security(),
                VerifierCircuitType::Leaf,
                ChildKind::Kernel,
                vec![child],
            ),
            "join" => (
                internal_params_with_100_bits_security(),
                VerifierCircuitType::InternalForLeaf,
                ChildKind::Standard,
                vec![child.clone(), child],
            ),
            _ => eyre::bail!("unknown stage {stage}"),
        };
        let agg = AggProver::new(Arc::new(child_vk), params, layer);
        let ctx = agg.proving_ctx(&children, kind);
        let names = agg
            .pk
            .per_air
            .iter()
            .map(|air| air.air_name.clone())
            .collect();
        measure(&agg.engine, &agg.pk, ctx, out, names, start)?;
    }
    Ok(())
}
