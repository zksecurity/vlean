use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
use vlean_spike::{
    kernel::{air_id, circuit, circuit::KernelCircuit, examples},
    Engine,
};

pub fn kernel_engine() -> Engine {
    Engine::new(test_system_params_small(2, 10, 3))
}

#[test]
fn honest_full_debug_prove_verify() {
    let engine = kernel_engine();
    let kc = KernelCircuit::new(0);
    let (pk, vk) = kc.keygen(&engine);
    let b = examples::full();
    let (traces, left) = b.build_traces(&kc, &vk, |_| {});
    assert!(left.is_empty(), "unprovided lookups: {left:?}");
    circuit::debug(&engine, &kc, &traces);
    let proof = circuit::prove(&engine, &pk, &traces).unwrap();
    engine.verify(&vk, &proof).unwrap();
    assert_eq!(
        proof.public_values[air_id::IMPORT],
        b.imports_digest().to_vec()
    );
    assert_eq!(
        proof.public_values[air_id::EXPORT],
        b.exports_digest().to_vec()
    );
}

#[test]
fn spike_export_chain_rejects_raw_poseidon_output() {
    use std::borrow::BorrowMut;
    use vlean_spike::{kernel::airs::ExportCols, F};

    let engine = kernel_engine();
    let kc = KernelCircuit::new(0);
    let (_, vk) = kc.keygen(&engine);
    let (mut traces, left) = examples::full().build_traces(&kc, &vk, |_| {});
    assert!(left.is_empty());
    circuit::debug(&engine, &kc, &traces);

    let trace = traces[air_id::EXPORT].as_mut().unwrap();
    let width = trace.matrix.width;
    let last: &mut ExportCols<F> = trace.matrix.values[width..].borrow_mut();
    for (out, left) in last.acc.iter_mut().zip(last.prev) {
        *out -= left;
    }
    trace.public_values.copy_from_slice(&last.acc);
    assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        circuit::debug(&engine, &kc, &traces);
    }))
    .is_err());
}
