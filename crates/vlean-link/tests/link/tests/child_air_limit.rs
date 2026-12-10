//! The recursive verifier's bound on the number of child AIRs (DESIGN.md section 8.13).
use super::*;

/// K's key is accepted, a key padded to 256 AIRs is accepted, and one more AIR is refused
/// when the verifier sub-circuit is constructed.
#[test]
fn recursion_verifier_refuses_more_than_256_child_airs() {
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (_, vk) = vlean_circuit::KernelCircuit::new().keygen(&engine);
    let airs = vk.inner.per_air.len();
    assert_eq!(airs, 253);
    let build = |extra: usize| {
        let mut padded = vk.clone();
        let filler = padded.inner.per_air[vlean_circuit::RANGE12_AIR].clone();
        padded
            .inner
            .per_air
            .extend(std::iter::repeat_n(filler, extra));
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            SubCircuit::new_with_options(
                Arc::new(padded),
                VerifierConfig {
                    continuations_enabled: true,
                    ..Default::default()
                },
            );
        }))
    };
    assert!(build(0).is_ok(), "K's own key");
    assert!(build(256 - airs).is_ok(), "256 AIRs");
    let refused = build(257 - airs).expect_err("257 AIRs");
    let message = refused
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| refused.downcast_ref::<&str>().copied())
        .unwrap_or_default();
    assert!(message.contains("at most 256 AIRs"), "{message}");
}
