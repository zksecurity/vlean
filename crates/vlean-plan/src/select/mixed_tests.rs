use super::*;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_circuit::Engine;
use vlean_prove::{prove, KernelTraces};

fn index(src: &Source, name: &str) -> usize {
    src.decls
        .iter()
        .position(|d| src.env.name_string(members(d)[0].name) == name)
        .expect("fixture unit")
}

#[test]
fn mixed_admissions_verify_with_the_production_kernel() -> Result<()> {
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
    let mut src = Source::new(&fixture)?;
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = vlean_circuit::KernelCircuit::new();
    let (pk, vk) = circuit.keygen(&engine);
    // Each case produces a distinct proof. These cases import the nested blocks, which are
    // admitted on their own through the Lean nested rule's certificate. Rose.leaf_isLeaf uses
    // Rose.isLeaf. Reversing that order must fail even on a reused Source.
    let container = index(&src, "Rose.isLeaf");
    let user = index(&src, "Rose.leaf_isLeaf");
    assert!(src.emit(&[index(&src, "Rose")], 1 << 24).is_ok());
    for names in [
        &["Rose.isLeaf", "Rose.leaf_isLeaf"][..],
        &["NestedVector", "Rose.isBare"][..],
        &["LeftContainer", "PropContainer", "Rose.node_nil_isBare"][..],
    ] {
        let indices: Vec<_> = names.iter().map(|n| index(&src, n)).collect();
        let cert = src.emit(&indices, 1 << 24)?;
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
            assert!(src.emit(&[user, container], 1 << 24).is_err());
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

/// Price the two shift groups with the production key at the heights measured on
/// Lean.Meta.Grind.Arith.Cutsat.EqCnstr (Lean 4.36.0). Freeze the cost of the other AIRs.
/// The ignored export_nested_blocks_full_path test measures the whole block from an export.
#[test]
fn the_shift_groups_fit_the_interaction_budget_of_eq_cnstr() {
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
    // Of 1,509,543 shift rows, 1,494,916 were inst1/abs1 and 14,627 were other
    // shifts. Round each count up to a power of two. At the measured key the two
    // groups had 223 and 830 interactions per row, out of 846,459,020 slots total.
    let other = 846_459_020 - 223 * (1u64 << 21) - 830 * (1u64 << 14);
    let total = other + slots("group-np-shift-single", 1 << 21) + slots("group-np-shift", 1 << 14);
    assert!(
        total < u64::from(vk.inner.params.logup.max_interaction_count),
        "{total} slots"
    );
}

/// Nested blocks recorded through the Lean nested rule's certificate are proved and verified by
/// the production kernel. `ApLevels` reaches all 17 nested public AIRs (the 16 groups and
/// `block-spec-prefix`). `OptRose` needs the stored wrapper alias comparison. Prints each AIR's
/// trace height, the total interaction count against the LogUp bound, and the proving time.
#[test]
fn mixed_admissions_verify_with_the_production_kernel_for_nested_blocks() -> Result<()> {
    use p3_matrix::Matrix;
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let circuit = vlean_circuit::KernelCircuit::new();
    let (pk, vk) = circuit.keygen(&engine);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
    for (fixture, block, all_new) in [
        ("NestedApart.ndjson", "ApLevels", true),
        ("NestedProducerShapes.ndjson", "OptRose", false),
        ("KernelNames.ndjson", "Lean.Syntax", false),
    ] {
        let mut src = Source::new(&root.join(fixture))?;
        let indices = [index(&src, block)];
        let start = std::time::Instant::now();
        let cert = src.emit(&indices, 1 << 24)?;
        let recorded = start.elapsed();
        let checked = vlean_refcheck::check(&cert)?;
        src.check_exports(&indices, checked.exports.iter().map(core))?;
        let traces = circuit.traces(&cert, &vk)?;
        let mut new = vec![];
        let mut interactions = 0u64;
        for (air, trace) in traces.iter().enumerate() {
            let Some(trace) = trace else { continue };
            let height = trace.matrix.height();
            let count = vk.inner.per_air[air]
                .symbolic_constraints
                .interactions
                .len();
            interactions += (count * height.max(1 << vk.inner.params.l_skip)) as u64;
            let name = circuit.air_name(air).unwrap_or("?");
            if name.starts_with("group-np-") || name == "block-spec-prefix" {
                new.push((name.to_string(), height));
            }
        }
        if all_new {
            assert_eq!(new.len(), 17, "{block}: the new AIRs with rows: {new:?}");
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
             interactions {interactions} of {bound}; new AIR heights {new:?}",
            cert.rules.len(),
            peak_mib()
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
    for (index, decl) in src.decls.iter().enumerate() {
        let names: Vec<_> = members(decl)
            .iter()
            .map(|c| src.env.name_string(c.name))
            .collect();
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
