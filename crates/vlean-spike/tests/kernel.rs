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
fn optional_air_absent() {
    let engine = kernel_engine();
    let kc = KernelCircuit::new(0);
    let (pk, vk) = kc.keygen(&engine);
    let b = examples::beta_only(1);
    let (traces, left) = b.build_traces(&kc, &vk, |_| {});
    assert!(left.is_empty());
    assert!(traces[air_id::RED_STEP].is_none());
    let proof = circuit::prove(&engine, &pk, &traces).unwrap();
    engine.verify(&vk, &proof).unwrap();
    assert!(proof.trace_vdata[air_id::RED_STEP].is_none());
    assert!(proof.trace_vdata[air_id::RED_BETA].is_some());
}
