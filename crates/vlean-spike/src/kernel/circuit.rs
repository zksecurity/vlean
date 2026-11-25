//! The AIR list of K, keygen with required AIRs, and proving.

use std::sync::Arc;

use openvm_cpu_backend::CpuBackend;
use openvm_poseidon2_air::{Poseidon2Config, Poseidon2SubChip};
use openvm_stark_backend::{
    keygen::{
        types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
        MultiStarkKeygenBuilder,
    },
    proof::Proof,
    prover::{AirProvingContext, DeviceDataTransporter, ProvingContext},
    AirRef, StarkEngine,
};

use super::{
    air_id,
    airs::{
        kernel_poseidon2_air, ExportAir, ExprLeafAir, ExprNodeAir, ImportAir, InstAir, PadAir,
        RangeAir, RedBetaAir, RedStepAir,
    },
    RANGE_BITS,
};
use crate::{interactions::Traces, Engine, F, SC};

#[derive(Clone)]
pub struct KernelCircuit {
    /// Number of padding AIRs appended to the AIR list (measurement only).
    pub num_pad_airs: usize,
    /// `false` builds the deliberately broken `RedStepAir` without rank checks.
    pub check_ranks: bool,
    /// `false` builds `RedStepAir` without the range check on its own rank.
    pub check_rank_width: bool,
    pub poseidon2: Arc<Poseidon2SubChip<F, 1>>,
}

impl Default for KernelCircuit {
    fn default() -> Self {
        Self::new(0)
    }
}

impl KernelCircuit {
    pub fn new(num_pad_airs: usize) -> Self {
        Self {
            num_pad_airs,
            check_ranks: true,
            check_rank_width: true,
            poseidon2: Arc::new(Poseidon2SubChip::new(Poseidon2Config::default().constants)),
        }
    }

    pub fn num_airs(&self) -> usize {
        air_id::FIRST_PAD + self.num_pad_airs
    }

    pub fn airs(&self) -> Vec<AirRef<SC>> {
        let mut airs: Vec<AirRef<SC>> = vec![
            Arc::new(RangeAir {
                bits: RANGE_BITS,
                bus: super::bus::RANGE,
            }),
            Arc::new(kernel_poseidon2_air(self.poseidon2.air.clone())),
            Arc::new(ImportAir),
            Arc::new(ExportAir),
            Arc::new(ExprLeafAir),
            Arc::new(ExprNodeAir),
            Arc::new(InstAir),
            Arc::new(RedBetaAir),
            Arc::new(RedStepAir {
                check_ranks: self.check_ranks,
                check_rank_width: self.check_rank_width,
            }),
        ];
        for i in 0..self.num_pad_airs {
            airs.push(Arc::new(PadAir { idx: i as u32 }));
        }
        airs
    }

    /// AIRs that every proof must contain: the range table and the two AIRs that expose public
    /// values (section 12, item 3).
    pub fn is_required(idx: usize) -> bool {
        matches!(idx, air_id::RANGE | air_id::IMPORT | air_id::EXPORT)
    }

    pub fn keygen(
        &self,
        engine: &Engine,
    ) -> (MultiStarkProvingKey<SC>, MultiStarkVerifyingKey<SC>) {
        let mut kb = MultiStarkKeygenBuilder::new(engine.config().clone());
        for (i, air) in self.airs().into_iter().enumerate() {
            if Self::is_required(i) {
                kb.add_required_air(air);
            } else {
                kb.add_air(air);
            }
        }
        let pk = kb.generate_pk().unwrap();
        let vk = pk.get_vk();
        (pk, vk)
    }
}

pub fn proving_ctx(traces: &Traces) -> ProvingContext<CpuBackend<SC>> {
    proving_ctx_owned(traces.clone())
}

fn proving_ctx_owned(traces: Traces) -> ProvingContext<CpuBackend<SC>> {
    ProvingContext::new(
        traces
            .into_iter()
            .enumerate()
            .filter_map(|(i, t)| {
                t.map(|t| (i, AirProvingContext::simple(t.matrix, t.public_values)))
            })
            .collect(),
    )
}

/// Constraint and bus check without proving. Panics on failure.
pub fn debug(engine: &Engine, circuit: &KernelCircuit, traces: &Traces) {
    engine.debug(&circuit.airs(), &proving_ctx(traces));
}

pub fn prove(
    engine: &Engine,
    pk: &MultiStarkProvingKey<SC>,
    traces: &Traces,
) -> eyre::Result<Proof<SC>> {
    prove_owned(engine, pk, traces.clone())
}

/// Consume the K matrices so the backend can retain their original allocations.
pub fn prove_owned(
    engine: &Engine,
    pk: &MultiStarkProvingKey<SC>,
    traces: Traces,
) -> eyre::Result<Proof<SC>> {
    let d_pk = engine.device().transport_pk_to_device(pk);
    engine
        .prove(&d_pk, proving_ctx_owned(traces))
        .map_err(|e| eyre::eyre!("prover error: {e:?}"))
}
