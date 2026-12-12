use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::{
    keygen::types::MultiStarkProvingKey,
    proof::Proof,
    prover::{AirProvingContext, DeviceDataTransporter, ProvingContext},
    StarkEngine,
};

use super::interactions::Traces;
use vlean_circuit::{Engine, SC};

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

pub fn prove(
    engine: &Engine,
    pk: &MultiStarkProvingKey<SC>,
    traces: &Traces,
) -> eyre::Result<Proof<SC>> {
    prove_owned(engine, pk, traces.clone())
}

/// Consume the trace matrices so the backend can retain their original allocations.
pub fn prove_owned(
    engine: &Engine,
    pk: &MultiStarkProvingKey<SC>,
    traces: Traces,
) -> eyre::Result<Proof<SC>> {
    let d_pk = engine.device().transport_pk_to_device(pk);
    crate::prove_main(
        &crate::ProvingEngine::new(engine.device().params().clone()),
        &d_pk,
        proving_ctx_owned(traces),
    )
    .map_err(|e| eyre::eyre!("prover error: {e:?}"))
}
