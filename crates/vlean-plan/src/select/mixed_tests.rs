use super::*;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_circuit::Engine;
use vlean_prove::{prove, KernelTraces};

fn index(src: &Source, name: &str) -> usize {
    src.recorder
        .declarations()
        .iter()
        .position(|d| src.recorder.name(members(d)[0]) == name)
        .expect("fixture unit")
}

#[test]
fn mixed_admissions_verify_with_the_production_kernel() -> Result<()> {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
    let src = Source::recorded(&fixture)?;
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = vlean_circuit::KernelCircuit::new();
    let (pk, vk) = circuit.keygen(&engine);
    // Each case produces a distinct proof. These cases import the nested blocks, which are
    // admitted on their own through the Lean nested rule's certificate. Rose.leaf_isLeaf uses
    // Rose.isLeaf. Reversing that order must fail even on a reused Source.
    let container = index(&src, "Rose.isLeaf");
    let user = index(&src, "Rose.leaf_isLeaf");
    assert!(src.assemble(&[index(&src, "Rose")], Some(1 << 24)).is_ok());
    for names in [
        &["Rose.isLeaf", "Rose.leaf_isLeaf"][..],
        &["NestedVector", "Rose.isBare"][..],
        &["LeftContainer", "PropContainer", "Rose.node_nil_isBare"][..],
    ] {
        let indices: Vec<_> = names.iter().map(|n| index(&src, n)).collect();
        let cert = src.assemble(&indices, Some(1 << 24))?;
        let checked = vlean_refcheck::check(&cert)?;
        src.check_exports(&indices, checked.exports.iter().map(core))?;
        let imports: HashSet<_> = checked.imports.iter().map(core).collect();
        assert!(checked.exports.iter().all(|e| !imports.contains(&core(e))));
        if indices == [container, user] {
            let mut partial = cert.clone();
            partial.exports.pop();
            let partial = vlean_refcheck::check(&partial)?;
            assert!(src
                .check_exports(&indices, partial.exports.iter().map(core))
                .is_err());
            assert!(src.assemble(&[user, container], Some(1 << 24)).is_err());
        }
        let traces = circuit.traces(&cert, &vk)?;
        let proof = prove(&engine, &pk, &traces)?;
        engine
            .verify(&vk, &proof)
            .map_err(|e| eyre!("K verification: {e:?}"))?;
        assert_eq!(
            proof.public_values[vlean_circuit::IMPORTS_AIR],
            h::from_u32s(checked.import_chain)
        );
        assert_eq!(
            proof.public_values[vlean_circuit::EXPORTS_AIR],
            h::from_u32s(checked.export_root)
        );
    }
    Ok(())
}

/// The process's peak resident memory in MiB (`VmHWM`).
fn peak_mib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| {
            s.lines()
                .find(|l| l.starts_with("VmHWM:"))
                .and_then(|l| l.split_whitespace().nth(1)?.parse::<u64>().ok())
        })
        .map_or(0, |kb| kb / 1024)
}

/// Price all nested groups at the row counts of Lean.Meta.Grind.Arith.Cutsat.EqCnstr
/// (Lean 4.36.0). Freeze the cost of the other AIRs. Re-measure from an export with
/// export_nested_blocks_full_path, VLEAN_MEASURE_SHAPE and VLEAN_MEASURE_RULES.
#[test]
fn nested_groups_fit_the_interaction_budget_of_eq_cnstr() {
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = vlean_circuit::KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine);
    let slots = |name: &str, height: u64| {
        let air = vk
            .inner
            .per_air
            .iter()
            .enumerate()
            .find(|(i, _)| circuit.air_name(*i) == Some(name))
            .unwrap_or_else(|| panic!("missing {name}"))
            .1;
        height.max(1 << vk.inner.params.l_skip) * air.num_interactions() as u64
    };
    let groups: [(&str, u64); 17] = [
        ("group-np-class", 1953),
        ("group-np-frequent-0", 54727),
        ("group-np-frequent-1", 32601),
        ("group-np-frequent-2", 27754),
        ("group-np-frequent-3", 32128),
        ("group-np-frequent-4", 16325),
        ("group-np-frequent-5", 3826),
        ("group-np-infer", 826),
        ("group-np-iota", 1371),
        ("group-np-level", 150),
        ("group-np-occur", 949),
        ("group-np-recursor", 941),
        ("group-np-replace", 884),
        ("group-np-seal", 978),
        ("group-np-select", 946),
        ("group-np-shift", 2064),
        ("group-np-walk", 1871),
    ];
    // The production preset charges a different minimum height from
    // the debugger. Subtract the groups above from the full production
    // trace (62,707,760 slots), leaving the non-nested AIRs.
    let other = 11_137_584u64;
    let total = other
        + groups
            .iter()
            .map(|&(name, rows)| slots(name, rows.next_power_of_two()))
            .sum::<u64>();
    // The backend reserves a leaf after the last interaction.
    assert!(total < 1 << 26, "{total} slots");
    assert!(
        total < u64::from(vk.inner.params.logup.max_interaction_count),
        "{total} slots"
    );
}

/// Prove nested certificates with the production kernel, including the stored wrapper alias
/// comparison in OptRose. ApLevels exercises the nested selector groups.
#[test]
fn mixed_admissions_verify_with_the_production_kernel_for_nested_blocks() -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
    prove_nested_blocks(&[
        (root.join("NestedApart.ndjson"), "ApLevels", true),
        (root.join("NestedProducerShapes.ndjson"), "OptRose", false),
        (root.join("KernelNames.ndjson"), "Lean.Syntax", false),
    ])
}

/// Measure a single exported block in its own process with --ignored --nocapture.
/// VLEAN_ONLY is the first type of the mutual block. Earlier declarations are imports.
#[test]
#[ignore]
fn exported_nested_block_verifies_with_the_production_kernel() -> Result<()> {
    let path = std::env::var("VLEAN_EXPORT")?;
    let block = std::env::var("VLEAN_ONLY")?;
    prove_nested_blocks(&[(path.into(), &block, false)])
}

fn prove_nested_blocks(blocks: &[(std::path::PathBuf, &str, bool)]) -> Result<()> {
    use p3_matrix::Matrix;
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = vlean_circuit::KernelCircuit::new();
    let (pk, vk) = circuit.keygen(&engine);
    for (path, block, all_new) in blocks {
        let src = Source::recorded(path)?;
        let indices = [index(&src, block)];
        let start = std::time::Instant::now();
        let cert = src.assemble(&indices, Some(1 << 24))?;
        let recorded = start.elapsed();
        let checked = vlean_refcheck::check(&cert)?;
        src.check_exports(&indices, checked.exports.iter().map(core))?;
        drop(src);
        let rows = cert.rules.len();
        let traces = circuit.traces(&cert, &vk)?;
        let shape = crate::cut::kernel_shape(&vk, &traces);
        let interactions = shape.interaction_slots;
        assert_eq!(
            circuit.measure_shape_owned(cert, &vk)?,
            (shape.padded_cells, shape.gkr_leaves, interactions),
            "{block}: planner and prover must price the same certificate identically"
        );
        let mut new = vec![];
        for (air, trace) in traces.iter().enumerate() {
            let Some(trace) = trace else { continue };
            let height = trace.matrix.height();
            let name = circuit.air_name(air).unwrap_or("?");
            if name.starts_with("group-np-") || name == "block-spec-prefix" {
                new.push((name.to_string(), height));
            }
        }
        if *all_new {
            assert_eq!(new.len(), 18, "{block}: the new AIRs with rows: {new:?}");
        }
        let start = std::time::Instant::now();
        let proof = prove(&engine, &pk, &traces)?;
        let proved = start.elapsed();
        engine
            .verify(&vk, &proof)
            .map_err(|e| eyre!("{block}: K verification: {e:?}"))?;
        assert_eq!(
            proof.public_values[vlean_circuit::IMPORTS_AIR],
            h::from_u32s(checked.import_chain)
        );
        assert_eq!(
            proof.public_values[vlean_circuit::EXPORTS_AIR],
            h::from_u32s(checked.export_root)
        );
        let bound = u64::from(vk.inner.params.logup.max_interaction_count);
        assert!(interactions < bound);
        eprintln!(
            "{block}: {} rows, recorded in {recorded:?}, proved in {proved:?}, peak {} MiB; \
             interactions {interactions} of {bound}; {} padded cells; new AIR heights {new:?}",
            rows,
            peak_mib(),
            shape.padded_cells
        );
    }
    Ok(())
}

#[test]
fn partial_public_block_is_rejected_at_the_plan_boundary() -> Result<()> {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
    let src = Source::new(&fixture)?;
    let mut records = Coverage::default();
    // Selection uses the full inventory, even when replaying only List.
    for (index, decl) in src.recorder.declarations().iter().enumerate() {
        let names: Vec<_> = members(decl).iter().map(|c| src.recorder.name(c)).collect();
        records.insert(Record {
            index: Some(index),
            name: names[0].clone(),
            members: names,
            class: "ok".into(),
            rule_rows: Some(1),
            store_rows: Some(StoreRows { expressions: 1 }),
        });
    }
    let mut plan = plan_selected(
        &fixture,
        &records,
        Budget {
            rows: 10_000,
            memory_mib: 2048,
        },
        Mode::Strict,
        None,
        &Selection {
            names: HashSet::from(["List".into()]),
            ..Default::default()
        },
    )?;
    assert_eq!(plan.batches.len(), 1);
    src.check_planned_exports(&plan, 0)?;
    let omitted = plan.manifest.batches[0].pop().unwrap();
    assert_eq!(omitted.name, "List.rec");
    assert_eq!(
        src.check_planned_exports(&plan, 0).unwrap_err().to_string(),
        "export differs from whole admission units"
    );
    Ok(())
}
