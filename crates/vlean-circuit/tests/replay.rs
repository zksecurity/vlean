use std::io::Cursor;

use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
use vlean_cert::Certificate;
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, PRIMS_AIR};
use vlean_hash as hash;
use vlean_spike::{kernel::circuit::proving_ctx, Engine};
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

const PHASE: &str = include_str!("../../../tests/lean/PhaseA.ndjson");
const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
const EXISTS_TRUE_LEFT: &str = include_str!("../../../tests/lean/ExistsTrueLeft.ndjson");
const ETA_DOMAIN: &str = include_str!("../../../tests/lean/EtaDomain.ndjson");
const PHASE_EXPORTS: &[&str] = &[
    "baseP",
    "baseProof",
    "polyId",
    "deltaId",
    "letId",
    "idProof",
    "useAxiom",
    "propAlias",
    "throughDelta",
    "throughLet",
];

fn emit(source: &str, names: &[&str]) -> Certificate {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    emit_selected(
        env,
        decls,
        boundary,
        &names.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
        [7; 8],
    )
    .unwrap()
}

fn engine() -> Engine {
    Engine::new(test_system_params_small(2, 17, 3))
}

#[test]
fn emitted_certificates_match_replay_commitments() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (source, names) in [
        (PHASE, PHASE_EXPORTS),
        (PHASE, &["throughDelta", "throughLet"][..]),
        (
            INIT,
            &[
                "id",
                "Function.comp",
                "Function.const",
                "Eq.symm",
                "Eq.trans",
            ][..],
        ),
        (EXISTS_TRUE_LEFT, &["exists_true_left"][..]),
        (ETA_DOMAIN, &["witness"][..]),
    ] {
        let cert = emit(source, names);
        let reference = vlean_refcheck::check(&cert).unwrap();
        let traces = circuit
            .traces(&cert, &vk)
            .unwrap_or_else(|e| panic!("{names:?}: {e:?}"));
        let ctx = proving_ctx(&traces);
        engine.debug(&circuit.airs(), &ctx);
        for (index, expected) in [
            (IMPORTS_AIR, reference.import_chain),
            (EXPORTS_AIR, reference.export_root),
            (PRIMS_AIR, reference.prims),
        ] {
            assert_eq!(
                traces[index].as_ref().unwrap().public_values,
                hash::from_u32s(expected)
            );
        }
        eprintln!("{names:?}: {} active AIRs", traces.iter().flatten().count());
    }
}
