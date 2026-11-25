//! vlean stack spike: a toy kernel and the aggregation layers built on OpenVM's recursion
//! circuit. Production crates reuse its engine, [`agg`], [`interactions`] and parts of the
//! toy kernel.

pub mod agg;
pub mod interactions;
pub mod kernel;

pub use openvm_stark_sdk::config::baby_bear_poseidon2::{
    BabyBearPoseidon2Config as SC, BabyBearPoseidon2CpuEngine as CpuEngine, DuplexSponge, F,
};

pub type Engine = CpuEngine<DuplexSponge>;
