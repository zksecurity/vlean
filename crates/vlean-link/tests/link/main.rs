//! Tests of the link circuit against witnesses built by `vlean-prove`.
#![allow(unused_imports)]
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::{
    bus::PvsAirConsistencyBus, unset, verifier, ProofsType, VerifierCircuitType,
};
use openvm_cpu_backend::CpuBackend;
use openvm_recursion_circuit::system::{
    AggregationSubCircuit, CachedTraceCtx, VerifierConfig, VerifierExternalData, VerifierTraceGen,
};
use openvm_stark_backend::{
    interaction::PermutationCheckBus,
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    proof::Proof,
    prover::{
        CommittedTraceData, DeviceDataTransporter, DeviceMultiStarkProvingKey, ProvingContext,
    },
    AirRef, StarkEngine,
};
use openvm_stark_sdk::config::{
    baby_bear_poseidon2::default_duplex_sponge_recorder, leaf_params_with_100_bits_security,
};
use openvm_verify_stark_host::pvs::VkCommit;
use std::sync::Arc;
use vlean_circuit::{Engine, SC};
use vlean_hash::F;
use vlean_link::{
    air::*, airs, buses, double_path_air, layer_airs, path_air, Level, LinkKey, SubCircuit,
};
use vlean_prove::{
    link::{double_path_trace, item_paths, Boundary, LinkProver, Opening, Requests},
    KernelTraces,
};

type PB = CpuBackend<SC>;
fn generator(sub: &SubCircuit) -> &impl VerifierTraceGen<PB, SC, ()> {
    sub
}

mod tests;
