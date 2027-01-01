//! Witness generation for the kernel, link, join and Z0 circuits, and proving of the first three.
//!
//! Nothing in this crate is trusted by a verifier: the constraints live in `vlean-circuit`,
//! `vlean-link` and `vlean-join`, and a proof built from a wrong witness does not verify.
pub mod join;
pub mod kernel;
pub mod link;
pub mod z0;

pub use join::{Item, JoinProver, Mode};
pub use kernel::{prove, prove_owned, proving_ctx, repack_stores, KernelTraces};
pub use link::{Boundary, Level, LinkProver, Opening};

// The SDK's CPU transcript grinds multiple candidates per permutation.
// Keep the original engine (and its duplex sponge) for keygen and verification.
type ProvingEngine = openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2CpuEngine;

#[cfg(test)]
mod tests {
    use super::ProvingEngine;
    use openvm_stark_backend::{
        test_utils::{test_system_params_small, FibFixture, MixtureFixture, TestFixture},
        StarkEngine,
    };
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2RefEngine;
    use vlean_circuit::SC;

    #[test]
    fn cpu_proofs_match_reference() {
        let mut params = test_system_params_small(3, 5, 3);
        // Force a unique grinding result for the proof equality check only.
        params.logup.pow_bits = 0;
        params.whir.mu_pow_bits = 0;
        params.whir.query_phase_pow_bits = 0;
        params.whir.folding_pow_bits = 0;
        let reference: BabyBearPoseidon2RefEngine = StarkEngine::new(params.clone());
        let cpu = ProvingEngine::new(params);
        let compare = |fixture: &MixtureFixture<SC>| {
            let (pk, vk) = fixture.keygen(&reference);
            let expected = fixture.prove(&reference, &pk);
            let actual = fixture.prove(&cpu, &pk);
            reference.verify(&vk, &actual).unwrap();
            assert_eq!(expected, actual);
        };
        // Include next-row constraints, preprocessed and cached columns,
        // lookup messages, and heights on both sides of the lifting threshold.
        for log_height in [2, 5] {
            compare(&MixtureFixture::standard(
                log_height,
                reference.config().clone(),
            ));
        }
        let (vk, proof) = FibFixture::new(0, 1, 32).keygen_and_prove(&cpu);
        reference.verify(&vk, &proof).unwrap();
    }

    #[test]
    fn reference_verifies_packed_grinding() {
        let params = test_system_params_small(2, 5, 3);
        let reference: BabyBearPoseidon2RefEngine = StarkEngine::new(params.clone());
        let cpu = ProvingEngine::new(params);
        let fixture = MixtureFixture::standard(5, reference.config().clone());
        let (pk, vk) = fixture.keygen(&reference);
        reference.verify(&vk, &fixture.prove(&cpu, &pk)).unwrap();
    }
}
