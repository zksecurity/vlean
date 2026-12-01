pub mod agg;
pub mod interactions;
pub mod kernel;

pub use openvm_stark_sdk::config::baby_bear_poseidon2::{
    BabyBearPoseidon2Config as SC, BabyBearPoseidon2CpuEngine as CpuEngine, DuplexSponge, F,
};

pub type Engine = CpuEngine<DuplexSponge>;
