//! Host preparation for the GPU pipeline and device trace generation.
pub mod join;
pub mod kernel;
pub mod link;

pub use join::{Item, Mode};
pub use kernel::KernelTraces;
pub use link::{Boundary, Level, Opening};

use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::prover::{AirProvingContext, ProverBackend};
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
