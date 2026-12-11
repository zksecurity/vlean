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
