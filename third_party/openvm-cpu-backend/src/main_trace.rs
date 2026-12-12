//! Commit the witness in the proving coordinator. Key generation and
//! cached child VKs still use the release CpuDevice directly.
use crate::{
    merkle::{build_digest_layers, CpuMerkleTree},
    pcs_data::CpuStackedPcsData,
    two_adic::DftTwiddles,
    whir::hash_queries,
    CpuBackend, CpuDevice, CpuProverError,
};
use openvm_stark_backend::{
    proof::{BatchConstraintProof, GkrProof, Proof, StackingProof, WhirProof},
    prover::{
        error::StackedPcsError, poly::Mle, stacked_pcs::StackedLayout, ColMajorMatrix, Coordinator,
        DeviceMultiStarkProvingKey, MatrixDimensions, MultiRapProver, OpeningProver, Prover,
        ProverDevice, ProvingContext, TraceCommitter,
    },
    FiatShamirTranscript, StarkProtocolConfig,
};
use p3_baby_bear::BabyBear as F;
use p3_dft::{Radix2DFTSmallBatch, TwoAdicSubgroupDft};
use p3_field::{PrimeCharacteristicRing, TwoAdicField};
use p3_matrix::dense::RowMajorMatrix;
use p3_maybe_rayon::prelude::*;
use p3_util::log2_strict_usize;

type Digest = [F; 8];
type Data = CpuStackedPcsData<F, Digest>;
type Key<SC> = DeviceMultiStarkProvingKey<CpuBackend<SC>>;
type Context<SC> = ProvingContext<CpuBackend<SC>>;

/// Use the release coordinator and transcript with a dedicated committer
/// for the common main trace. Requires the SDK's default BabyBear Poseidon2.
pub fn prove_main<SC, TS>(
    device: &CpuDevice<SC>,
    transcript: TS,
    key: &Key<SC>,
    ctx: Context<SC>,
) -> Result<Proof<SC>, CpuProverError>
where
    SC: StarkProtocolConfig<F = F, Digest = Digest>,
    SC::EF: TwoAdicField + Ord,
    TS: FiatShamirTranscript<SC>,
{
    Coordinator::<SC, _, _, _>::new(CpuBackend::new(), Main(device), transcript).prove(key, ctx)
}

struct Main<'a, SC>(&'a CpuDevice<SC>);

impl<SC, TS> ProverDevice<CpuBackend<SC>, TS> for Main<'_, SC>
where
    SC: StarkProtocolConfig<F = F, Digest = Digest>,
    SC::EF: TwoAdicField + Ord,
    TS: FiatShamirTranscript<SC>,
{
    type Error = CpuProverError;
    type DeviceCtx = ();
    fn device_ctx(&self) -> &() {
        &()
    }
}

impl<SC, TS> MultiRapProver<CpuBackend<SC>, TS> for Main<'_, SC>
where
    SC: StarkProtocolConfig<F = F, Digest = Digest>,
    SC::EF: TwoAdicField + Ord,
    TS: FiatShamirTranscript<SC>,
{
    type PartialProof = (GkrProof<SC>, BatchConstraintProof<SC>);
    type Artifacts = Vec<SC::EF>;
    type Error = CpuProverError;

    fn prove_rap_constraints(
        &self,
        transcript: &mut TS,
        key: &Key<SC>,
        ctx: &Context<SC>,
        data: &Data,
    ) -> Result<(Self::PartialProof, Self::Artifacts), Self::Error> {
        self.0.prove_rap_constraints(transcript, key, ctx, data)
    }
}

impl<SC, TS> OpeningProver<CpuBackend<SC>, TS> for Main<'_, SC>
where
    SC: StarkProtocolConfig<F = F, Digest = Digest>,
    SC::EF: TwoAdicField + Ord,
    TS: FiatShamirTranscript<SC>,
{
    type OpeningProof = (StackingProof<SC>, WhirProof<SC>);
    type OpeningPoints = Vec<SC::EF>;
    type Error = CpuProverError;

    fn prove_openings(
        &self,
        transcript: &mut TS,
        key: &Key<SC>,
        ctx: Context<SC>,
        data: Data,
        r: Vec<SC::EF>,
    ) -> Result<Self::OpeningProof, Self::Error> {
        self.0.prove_openings(transcript, key, ctx, data, r)
    }
}

impl<SC: StarkProtocolConfig<F = F, Digest = Digest>> TraceCommitter<CpuBackend<SC>>
    for Main<'_, SC>
{
    type Error = CpuProverError;

    #[tracing::instrument(level = "info", name = "trace_commit_cpu", skip_all)]
    fn commit(&self, traces: &[&RowMajorMatrix<F>]) -> Result<(Digest, Data), Self::Error> {
        let params = self.0.params();
        let log_height = params.l_skip + params.n_stack;
        let dims = traces
            .iter()
            .map(|m| (m.width, log2_strict_usize(m.height())))
            .collect();
        let layout = StackedLayout::new(params.l_skip, log_height, dims)?;
        let height = layout.height();
        let width = layout.width();
        let len = width
            .checked_mul(height)
            .ok_or(StackedPcsError::StackedMatrixOverflow)?;
        let mut values = F::zero_vec(len);
        // The layout is dense, in descending height order. A short column
        // has zeros between its entries, not repeated rows.
        let mut rest = values.as_mut_slice();
        let mut columns = Vec::with_capacity(layout.sorted_cols.len());
        for &(mat, col, slice) in &layout.sorted_cols {
            assert_eq!(slice.col_idx * height + slice.row_idx, len - rest.len());
            let (out, tail) = rest.split_at_mut(slice.len(params.l_skip));
            columns.push((traces[mat], col, slice.stride(params.l_skip), out));
            rest = tail;
        }
        columns
            .into_par_iter()
            .for_each(|(matrix, col, stride, out)| {
                for (dst, row) in out
                    .iter_mut()
                    .step_by(stride)
                    .zip(matrix.values.chunks_exact(matrix.width))
                {
                    *dst = row[col];
                }
            });
        let matrix = ColMajorMatrix::new(values, width);
        let twiddles = DftTwiddles::new(params.l_skip);
        let code_height = height << params.log_blowup;
        let mut encoded = F::zero_vec(code_height * width);
        // Transpose one PLE block at a time after the two local transforms.
        let block = width * twiddles.size();
        let tile = block * (8192 / block).max(1);
        encoded[..len]
            .par_chunks_mut(tile)
            .enumerate()
            .for_each(|(t, rows)| {
                let mut buf = F::zero_vec(twiddles.size());
                for (i, dst) in rows.chunks_exact_mut(block).enumerate() {
                    let start = t * (tile / width) + i * twiddles.size();
                    for j in 0..width {
                        buf.copy_from_slice(&matrix.column(j)[start..start + twiddles.size()]);
                        twiddles.idft_inplace(&mut buf);
                        Mle::coeffs_to_evals_inplace(&mut buf);
                        for (row, &v) in dst.chunks_exact_mut(width).zip(buf.iter()) {
                            row[j] = v;
                        }
                    }
                }
            });
        let backing = Radix2DFTSmallBatch::default().dft_batch(RowMajorMatrix::new(encoded, width));
        let rows = 1 << params.k_whir();
        let digests = hash_queries(&backing.values, width, rows);
        let layers = build_digest_layers::<F, _>(digests, 1, self.0.config().hasher());
        // SAFETY: Each leaf is the root of exactly one interleaved query
        // in backing, then build_digest_layers hashes the ordinary ancestors.
        let tree = unsafe { CpuMerkleTree::from_raw_parts(backing, layers, rows) };
        Ok((tree.root()?, Data::new(layout, matrix, tree)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    #[test]
    fn main_trace_matches_release_device() {
        let mut params = openvm_stark_sdk::config::internal_params_with_100_bits_security();
        params.l_skip = 4;
        params.n_stack = 9;
        let device = CpuDevice::new(SC::default_from_params(params));
        let trace =
            |h, w| RowMajorMatrix::new((0..h * w).map(|i| F::from_usize(i * i + 3)).collect(), w);
        for width in [1, 4, 9] {
            let tall = trace(8192, width);
            let short = trace(2, 5);
            let traces = [&tall, &short];
            let (root, reference) = device.commit(&traces).unwrap();
            let (actual, data) = Main(&device).commit(&traces).unwrap();
            assert_eq!(root, actual);
            assert_eq!(reference.matrix.values, data.matrix.values);
            assert_eq!(reference.tree.backing_matrix(), data.tree.backing_matrix());
            assert_eq!(reference.tree.digest_layers(), data.tree.digest_layers());
            assert_eq!(reference.tree.rows_per_query(), data.tree.rows_per_query());
        }
    }
}
