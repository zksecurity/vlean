//! Witness generation and proving for the kernel, link and join circuits.
//!
//! Nothing in this crate is trusted by a verifier: the constraints live in `vlean-circuit`,
//! `vlean-link` and `vlean-join`, and a proof built from a wrong witness does not verify.
pub mod join;
pub mod kernel;
pub mod link;

pub use join::{Item, JoinProver, Mode};
pub use kernel::{prove, prove_owned, proving_ctx, repack_stores, KernelTraces};
pub use link::{Boundary, Level, LinkProver, Opening};

// The SDK's CPU transcript grinds multiple candidates per permutation.
// Keep the original engine (and its duplex sponge) for keygen and verification.
type ProvingEngine = openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2CpuEngine;

use openvm_cpu_backend::{CpuBackend, CpuProverError};
use openvm_stark_backend::{
    proof::Proof,
    prover::{AirProvingContext, DeviceMultiStarkProvingKey, ProverBackend, ProvingContext},
    StarkEngine,
};
use vlean_circuit::SC;
use vlean_hash::{Digest, F};

/// Where a link or join witness is built. The recursive verifier generates its own traces there,
/// and the boundary rows are built on the host and uploaded.
pub trait RecursionDevice {
    type Backend: ProverBackend<Val = F, Commitment = Digest>;
    /// The context that the recursive trace generator of `Backend` runs in.
    type Ctx: Clone + Send + Sync;
    fn ctx(&self) -> &Self::Ctx;
    fn upload(
        &self,
        trace: AirProvingContext<CpuBackend<SC>>,
    ) -> eyre::Result<AirProvingContext<Self::Backend>>;
}

/// The CPU, where uploading is the identity.
struct Host;

impl RecursionDevice for Host {
    type Backend = CpuBackend<SC>;
    type Ctx = ();
    fn ctx(&self) -> &() {
        &()
    }
    fn upload(
        &self,
        trace: AirProvingContext<CpuBackend<SC>>,
    ) -> eyre::Result<AirProvingContext<CpuBackend<SC>>> {
        Ok(trace)
    }
}

fn prove_main(
    engine: &ProvingEngine,
    pk: &DeviceMultiStarkProvingKey<CpuBackend<SC>>,
    ctx: ProvingContext<CpuBackend<SC>>,
) -> Result<Proof<SC>, CpuProverError> {
    openvm_cpu_backend::prove_main(engine.device(), engine.initial_transcript(), pk, ctx)
}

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
    fn cpu_proofs_match_release() {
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
            use openvm_stark_backend::prover::DeviceDataTransporter;
            let device = cpu.device();
            let actual = super::prove_main(
                &cpu,
                &device.transport_pk_to_device(&pk),
                device.transport_proving_ctx_to_device(&fixture.generate_proving_ctx()),
            )
            .unwrap();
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
    fn release_verifies_packed_grinding() {
        let params = test_system_params_small(2, 5, 3);
        let reference: BabyBearPoseidon2RefEngine = StarkEngine::new(params.clone());
        let cpu = ProvingEngine::new(params);
        let fixture = MixtureFixture::standard(5, reference.config().clone());
        let (pk, vk) = fixture.keygen(&reference);
        use openvm_stark_backend::prover::DeviceDataTransporter;
        let device = cpu.device();
        let actual = super::prove_main(
            &cpu,
            &device.transport_pk_to_device(&pk),
            device.transport_proving_ctx_to_device(&fixture.generate_proving_ctx()),
        )
        .unwrap();
        reference.verify(&vk, &actual).unwrap();
    }
}
