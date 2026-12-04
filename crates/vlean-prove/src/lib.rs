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
