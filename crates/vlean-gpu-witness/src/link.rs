//! Witness and proof of the link circuit for one kernel proof.
mod trace;

use eyre::{ensure, Result};
use openvm_continuations::circuit::inner::{unset, verifier, ProofsType};

use openvm_recursion_circuit::system::{CachedTraceCtx, VerifierExternalData, VerifierTraceGen};
use openvm_stark_backend::{
    proof::Proof,
    prover::{CommittedTraceData, MatrixDimensions, ProverBackend, ProvingContext},
};
use openvm_stark_sdk::config::baby_bear_poseidon2::default_duplex_sponge_recorder;

pub use trace::{double_path_trace, item_paths, traces, Boundary, Opening, Requests};
use vlean_circuit::SC;
use vlean_hash::F;
use vlean_link::air::Statement;
use vlean_link::SubCircuit;
pub use vlean_link::{Level, LinkKey};

/// Build the link witness on `device`. `cache` is the kernel key committed there, and `proof`
/// must verify under that key: the recursive trace generator indexes it unchecked.
pub fn proving_ctx_on<D: crate::RecursionDevice>(
    key: &LinkKey,
    device: &D,
    cache: &CommittedTraceData<D::Backend>,
    proof: &Proof<SC>,
    boundary: &Boundary<'_>,
) -> Result<ProvingContext<D::Backend>>
where
    SubCircuit: VerifierTraceGen<D::Backend, SC, D::Ctx>,
    <D::Backend as ProverBackend>::Matrix: Clone,
{
    proving_ctx_from_traces(key, device, cache, proof, trace::traces(boundary)?)
}

type HostTrace =
    openvm_stark_backend::prover::AirProvingContext<openvm_cpu_backend::CpuBackend<SC>>;
pub type BoundaryTraces = (HostTrace, [HostTrace; 5], Requests);

/// As in [`proving_ctx_on`], the child proof must have been verified first.
/// Separate host preparation so that the worker can time it independently.
pub fn proving_ctx_from_traces<D: crate::RecursionDevice>(
    key: &LinkKey,
    device: &D,
    cache: &CommittedTraceData<D::Backend>,
    proof: &Proof<SC>,
    tables: BoundaryTraces,
) -> Result<ProvingContext<D::Backend>>
where
    SubCircuit: VerifierTraceGen<D::Backend, SC, D::Ctx>,
    <D::Backend as ProverBackend>::Matrix: Clone,
{
    use std::borrow::Borrow;
    let (stmt, tables, mut req) = tables;
    let row: &Statement<F> = stmt.common_main.values.as_slice().borrow();
    for (id, expected) in [
        (vlean_circuit::IMPORTS_AIR, row.imports),
        (vlean_circuit::EXPORTS_AIR, row.exports),
    ] {
        ensure!(
            proof
                .public_values
                .get(id)
                .is_some_and(|p| p.as_slice() == expected),
            "boundary mismatch at kernel AIR {id}"
        );
    }
    let proofs = std::slice::from_ref(proof);
    let vp = verifier::generate_proving_ctx(proofs, ProofsType::Vm, true, key.kernel_pin(), false);
    req.compress.extend(vp.poseidon2_compress_inputs);
    req.bytes.extend(vp.range_check_inputs);
    let mut external = VerifierExternalData {
        poseidon2_compress_inputs: &req.compress,
        poseidon2_permute_inputs: &vp.poseidon2_permute_inputs,
        range_check_inputs: &req.bytes,
        power_check_inputs: &req.powers,
        required_heights: None,
        final_transcript_state: None,
    };
    let sub = key
        .sub()
        .generate_proving_ctxs(
            key.kernel(),
            CachedTraceCtx::PcsData(cache.clone()),
            proofs,
            &mut external,
            device.ctx(),
            default_duplex_sponge_recorder(),
        )
        .ok_or_else(|| eyre::eyre!("verifier trace generation failed"))?;
    let mut per_trace = Vec::new();
    for host in [
        vp.air_proving_ctx,
        stmt,
        unset::generate_proving_ctx(&[], true),
    ] {
        per_trace.push(device.upload(host)?);
    }
    per_trace.extend(sub);
    for host in tables {
        per_trace.push(device.upload(host)?);
    }
    let ctx = ProvingContext::new(per_trace.into_iter().enumerate().collect());
    for (i, t) in &ctx.per_trace {
        ensure!(t.height() <= 1 << 21, "AIR {i} exceeds leaf height limit");
    }
    for constraint in &key.proving_key().trace_height_constraints {
        let sum: u64 = ctx
            .per_trace
            .iter()
            .map(|(i, t)| u64::from(constraint.coefficients[*i]) * t.height() as u64)
            .sum();
        ensure!(
            sum < u64::from(constraint.threshold),
            "link interaction-height limit"
        );
    }
    let params = &key.proving_key().params;
    let mut common: Vec<_> = ctx
        .per_trace
        .iter()
        .map(|(i, t)| {
            (
                key.proving_key().per_air[*i].vk.params.width.common_main,
                t.height().ilog2() as usize,
            )
        })
        .collect();
    common.sort_by_key(|(_, h)| std::cmp::Reverse(*h));
    let width = |dims| {
        openvm_stark_backend::prover::stacked_pcs::StackedLayout::new(
            params.l_skip,
            params.log_stacked_height(),
            dims,
        )
        .map(|l| l.width())
    };
    let cached = width(vec![(cache.trace.width(), cache.height().ilog2() as usize)])?;
    ensure!(
        width(common)? + cached <= params.w_stack,
        "link stacked width"
    );
    Ok(ctx)
}
