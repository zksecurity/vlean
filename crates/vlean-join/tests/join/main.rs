//! Tests of the join circuit against witnesses built by `vlean-prove`.
#![allow(unused_imports)]
use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::{bus::PvsAirConsistencyBus, VerifierCircuitType};
use openvm_recursion_circuit::system::{
    check_param_compatibility, AggregationSubCircuit, VerifierConfig,
};
use openvm_stark_backend::{
    interaction::PermutationCheckBus,
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    StarkEngine, SystemParams,
};
use openvm_stark_sdk::config::internal_params_with_100_bits_security;
use openvm_verify_stark_host::pvs::VkCommit;
use std::sync::Arc;
use vlean_circuit::{Engine, SC};
use vlean_hash::F;
use vlean_join::{
    air::{ItemAir, KeyAir, StatementAir},
    prehashed::{Assumption, PrehashedOpening},
    *,
};
use vlean_link::{layer_airs, LinkKey, SubCircuit};
use vlean_prove::{Item, JoinProver, KernelTraces, LinkProver, Mode};

mod tests;
