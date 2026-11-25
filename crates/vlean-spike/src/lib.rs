//! vlean stack spike: a toy kernel and the aggregation layers built on OpenVM's recursion
//! circuit. Production crates reuse its engine, [`agg`], [`interactions`] and parts of the
//! toy kernel.
//!
//! * [`kernel`]: a toy kernel circuit K with an expression store split over two AIRs, the
//!   structural function `Inst` for one variable, a ranked judgment `Red` provided by two rule
//!   AIRs, a required import AIR with a chained hash, and optional rule AIRs.
//! * [`agg`]: one aggregation circuit used for the link layer (child: K) and the join layers
//!   (child: link or join), built on OpenVM's `VerifierSubCircuit` and `VerifierPvsAir`.
//! * [`interactions`]: evaluation of an AIR's symbolic interactions on concrete rows, used to fill
//!   provider multiplicities and lookup tables so that trace generation cannot drift from the AIRs.

pub mod agg;
pub mod interactions;
pub mod kernel;

pub use openvm_stark_sdk::config::baby_bear_poseidon2::{
    BabyBearPoseidon2Config as SC, BabyBearPoseidon2CpuEngine as CpuEngine, DuplexSponge, F,
};

pub type Engine = CpuEngine<DuplexSponge>;
