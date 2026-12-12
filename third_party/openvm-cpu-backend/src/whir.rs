//! Optimized WHIR opening prover for the CPU backend.
//!
//! Key optimizations over the shared `prove_whir_opening`:
//! - Uses blocked transforms for MLE conversion
//! - Parallelized sumcheck inner loop and folding
//! - Fused w_evals accumulation without intermediate vector allocation
//! - Early drop of large intermediate data structures

use itertools::Itertools;
use openvm_stark_backend::{
    hasher::MerkleHasher,
    poly_common::Squarable,
    proof::{MerkleProof, WhirProof},
    prover::{
        error::WhirProverError,
        poly::{evals_mobius_eq_hypercube, Mle},
        ColMajorMatrix, MatrixDimensions,
    },
    FiatShamirTranscript, StarkProtocolConfig, WhirConfig,
};
use p3_baby_bear::BabyBear;
use p3_dft::{Radix2DitParallel, TwoAdicSubgroupDft};
use p3_field::{BasedVectorSpace, ExtensionField, PrimeCharacteristicRing, TwoAdicField};
use p3_maybe_rayon::prelude::*;
use p3_util::log2_strict_usize;
use tracing::instrument;

use crate::{
    merkle::{build_digest_layers, hash_rows_with_padding, reinterpret_vec, CpuMerkleTree},
    two_adic::DftTwiddles,
};

// The PLE conversion applies a subset sum on the low bits after the
// inverse DFT. WHIR applies a second subset sum over *all* bits. Finish
// both low-bit passes in cache before combining the larger blocks.
fn column_mle<F: TwoAdicField>(col: &[F], twiddles: &DftTwiddles<F>) -> Vec<F> {
    let mut x = col.to_vec();
    let tile = x.len().min(twiddles.size().max(4096));
    x.par_chunks_exact_mut(tile).for_each(|block| {
        for chunk in block.chunks_exact_mut(twiddles.size()) {
            twiddles.idft_inplace(chunk);
            Mle::coeffs_to_evals_inplace(chunk);
        }
        Mle::coeffs_to_evals_inplace(block);
    });
    let mut step = tile;
    while step < x.len() {
        x.par_chunks_exact_mut(2 * step).for_each(|block| {
            let (lo, hi) = block.split_at_mut(step);
            for (dst, src) in hi.iter_mut().zip(lo) {
                *dst += *src;
            }
        });
        step *= 2;
    }
    x
}

// A transform with a base-field root acts independently on each
// coefficient in the extension basis. Check the actual choice of root.
fn codeword<SC: StarkProtocolConfig>(coeffs: Vec<SC::EF>) -> Vec<SC::EF>
where
    SC::EF: TwoAdicField + Ord,
    SC::F: TwoAdicField + Ord,
{
    let log_n = log2_strict_usize(coeffs.len());
    if log_n > 0
        && log_n <= SC::F::TWO_ADICITY
        && SC::EF::two_adic_generator(log_n) == SC::F::two_adic_generator(log_n).into()
    {
        let matrix = p3_matrix::dense::RowMajorMatrix::new(
            <SC::EF as BasedVectorSpace<SC::F>>::flatten_to_base(coeffs),
            SC::D_EF,
        );
        let values = p3_dft::Radix2DFTSmallBatch::default()
            .dft_batch(matrix)
            .values;
        <SC::EF as BasedVectorSpace<SC::F>>::reconstitute_from_base(values)
    } else {
        Radix2DitParallel::default().dft(coeffs)
    }
}

/// Optimized WHIR opening prover for the CPU backend.
///
/// Same protocol as `prove_whir_opening` in stark-backend, but with:
/// - Blocked MLE conversion
/// - Parallelized sumcheck evaluation and folding
/// - Fused w_evals accumulation (no intermediate Vec allocation)
/// - Early memory deallocation
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[instrument(name = "prove_whir_opening_cpu", skip_all)]
pub fn prove_whir_opening_cpu<SC, TS>(
    transcript: &mut TS,
    hasher: &SC::Hasher,
    l_skip: usize,
    log_blowup: usize,
    whir_params: &WhirConfig,
    committed_mats: &[(&ColMajorMatrix<SC::F>, &CpuMerkleTree<SC::F, SC::Digest>)],
    u: &[SC::EF],
) -> Result<WhirProof<SC>, WhirProverError>
where
    SC: StarkProtocolConfig,
    SC::F: TwoAdicField + Ord,
    SC::EF: TwoAdicField + ExtensionField<SC::F> + Ord,
    TS: FiatShamirTranscript<SC>,
{
    // PoW grinding before μ batching challenge.
    let mu_pow_witness = transcript.grind(whir_params.mu_pow_bits);

    let mu: SC::EF = transcript.sample_ext();
    let total_width: usize = committed_mats.iter().map(|(mat, _)| mat.width()).sum();
    let mu_powers: Vec<SC::EF> = mu.powers().take(total_width).collect_vec();

    let height = committed_mats[0].0.height();
    debug_assert!(committed_mats.iter().all(|(mat, _)| mat.height() == height));
    let mut m = log2_strict_usize(height);

    let k_whir = whir_params.k;
    let num_whir_rounds = whir_params.num_whir_rounds();
    let num_sumcheck_rounds = whir_params.num_sumcheck_rounds();
    let twiddles = DftTwiddles::new(l_skip);

    // Phase 1: MLE conversion using allocation-free eval_to_coeff_cpu
    let mles: Vec<Vec<SC::F>> = tracing::info_span!("whir_mle_conversion").in_scope(|| {
        committed_mats
            .par_iter()
            .flat_map(|(mat, _)| mat.par_columns().map(|col| column_mle(col, &twiddles)))
            .collect()
    });

    // Phase 2: Batch into f_evals, then drop mles to free ~300MB
    let mut f_evals: Vec<SC::EF> = tracing::info_span!("whir_f_evals_batch").in_scope(|| {
        (0..1usize << m)
            .into_par_iter()
            .map(|i| {
                mles.iter()
                    .zip(mu_powers.iter())
                    .fold(SC::EF::ZERO, |acc, (mle_j, mu_j)| acc + *mu_j * mle_j[i])
            })
            .collect()
    });
    drop(mles);

    let mut w_evals = evals_mobius_eq_hypercube(u);

    let mut whir_sumcheck_polys: Vec<[SC::EF; 2]> = Vec::with_capacity(num_sumcheck_rounds);
    let mut codeword_commits = vec![];
    let mut ood_values = vec![];
    let mut initial_round_opened_rows: Vec<Vec<Vec<Vec<SC::F>>>> =
        vec![vec![]; committed_mats.len()];
    let mut initial_round_merkle_proofs: Vec<Vec<MerkleProof<SC::Digest>>> =
        vec![vec![]; committed_mats.len()];
    let mut codeword_opened_values: Vec<Vec<Vec<SC::EF>>> = Vec::with_capacity(num_whir_rounds - 1);
    let mut codeword_merkle_proofs: Vec<Vec<MerkleProof<SC::Digest>>> =
        Vec::with_capacity(num_whir_rounds - 1);
    let mut folding_pow_witnesses = Vec::with_capacity(num_sumcheck_rounds);
    let mut query_phase_pow_witnesses = Vec::with_capacity(num_whir_rounds);
    let mut rs_tree: Option<CpuMerkleTree<SC::EF, SC::Digest>> = None;
    let mut log_rs_domain_size = m + log_blowup;
    let mut final_poly = None;

    for (whir_round, round_params) in whir_params.rounds.iter().enumerate() {
        let is_last_round = whir_round == num_whir_rounds - 1;

        // Sumcheck rounds with parallelized evaluation and folding
        tracing::info_span!("whir_sumcheck", round = whir_round).in_scope(|| {
            for round in 0..k_whir {
                debug_assert_eq!(f_evals.len(), 1 << (m - round));

                // Both samples use the same pairs. At x=1 take the
                // odd row, and at x=2 add the first difference once.
                let samples = f_evals
                    .par_chunks_exact(2)
                    .zip(w_evals.par_chunks_exact(2))
                    .map(|(f, w)| {
                        let f2 = f[1] + (f[1] - f[0]);
                        let w2 = w[1] + (w[1] - w[0]);
                        [f[1] * w[1], f2 * w2]
                    });
                let zero = [SC::EF::ZERO; 2];
                let add = |a: [SC::EF; 2], b: [SC::EF; 2]| [a[0] + b[0], a[1] + b[1]];
                #[cfg(feature = "parallel")]
                let s_evals = samples.with_min_len(256).reduce(|| zero, add);
                #[cfg(not(feature = "parallel"))]
                let s_evals = samples.fold(zero, add);
                for eval in s_evals {
                    transcript.observe_ext(eval);
                }
                whir_sumcheck_polys.push(s_evals);

                folding_pow_witnesses.push(transcript.grind(whir_params.folding_pow_bits));
                let alpha: SC::EF = transcript.sample_ext();

                // Parallelized folding
                let half = f_evals.len() / 2;
                let new_f: Vec<SC::EF> = (0..half)
                    .into_par_iter()
                    .map(|y| {
                        let eval_0 = f_evals[y << 1];
                        let eval_1 = f_evals[(y << 1) + 1];
                        eval_0 + alpha * (eval_1 - eval_0)
                    })
                    .collect();
                let new_w: Vec<SC::EF> = (0..half)
                    .into_par_iter()
                    .map(|y| {
                        let eval_0 = w_evals[y << 1];
                        let eval_1 = w_evals[(y << 1) + 1];
                        eval_0 + alpha * (eval_1 - eval_0)
                    })
                    .collect();
                f_evals = new_f;
                w_evals = new_w;
            }
        });

        // Build g_mle from folded evaluations
        let g_mle = Mle::from_evaluations(&f_evals);
        let (g_tree, z_0) = if !is_last_round {
            let g_tree =
                tracing::info_span!("whir_dft_merkle", round = whir_round).in_scope(|| {
                    let mut g_coeffs = g_mle.coeffs().to_vec();
                    debug_assert_eq!(g_coeffs.len(), 1 << (m - k_whir));
                    g_coeffs.resize(1 << (log_rs_domain_size - 1), SC::EF::ZERO);
                    let g_rs = codeword::<SC>(g_coeffs);
                    build_ef_merkle_tree_packed::<SC>(hasher, g_rs, 1 << k_whir)
                });
            let g_commit = g_tree.root()?;
            transcript.observe_commit(g_commit);
            codeword_commits.push(g_commit);

            let z_0: SC::EF = transcript.sample_ext();
            let z_0_vec: Vec<SC::EF> = z_0.exp_powers_of_2().take(m - k_whir).collect_vec();
            let g_opened_value = g_mle.eval_at_point_inplace::<SC::EF>(&z_0_vec);
            transcript.observe_ext(g_opened_value);
            ood_values.push(g_opened_value);

            (Some(g_tree), Some(z_0))
        } else {
            let coeffs = g_mle.into_coeffs();
            for coeff in &coeffs {
                transcript.observe_ext(*coeff);
            }
            final_poly = Some(coeffs);
            (None, None)
        };

        // Query phase
        let omega: SC::F = SC::F::two_adic_generator(log_rs_domain_size - k_whir);
        let num_queries = round_params.num_queries;
        let mut query_indices = Vec::with_capacity(num_queries);
        query_phase_pow_witnesses.push(transcript.grind(whir_params.query_phase_pow_bits));
        for _ in 0..num_queries {
            let index = transcript.sample_bits(log_rs_domain_size - k_whir);
            query_indices.push(index as usize);
        }
        let mut zs = Vec::with_capacity(num_queries);
        if !is_last_round {
            codeword_opened_values.push(vec![]);
            codeword_merkle_proofs.push(vec![]);
        }
        for (query_idx, index) in query_indices.into_iter().enumerate() {
            let z_i = omega.exp_u64(index as u64);
            zs.push(z_i);

            let depth = log_rs_domain_size.saturating_sub(k_whir);
            if whir_round == 0 {
                #[allow(clippy::needless_range_loop)]
                for com_idx in 0..committed_mats.len() {
                    debug_assert_eq!(initial_round_merkle_proofs[com_idx].len(), query_idx);
                    let tree = &committed_mats[com_idx].1;
                    assert_eq!(tree.backing_matrix().height(), 1 << log_rs_domain_size);
                    let opened_rows = tree.get_opened_rows(index)?;
                    initial_round_opened_rows[com_idx].push(opened_rows);
                    debug_assert_eq!(tree.proof_depth(), depth);
                    let proof = tree.query_merkle_proof(index)?;
                    debug_assert_eq!(proof.len(), depth);
                    initial_round_merkle_proofs[com_idx].push(proof);
                }
            } else {
                let tree: &CpuMerkleTree<SC::EF, SC::Digest> = rs_tree.as_ref().unwrap();
                assert_eq!(tree.backing_matrix().width(), 1);
                let opened_rows = tree
                    .get_opened_rows(index)?
                    .into_iter()
                    .flatten()
                    .collect_vec();
                codeword_opened_values[whir_round - 1].push(opened_rows);
                debug_assert_eq!(tree.proof_depth(), depth);
                let proof = tree.query_merkle_proof(index)?;
                debug_assert_eq!(proof.len(), depth);
                codeword_merkle_proofs[whir_round - 1].push(proof);
            }
        }
        rs_tree = g_tree;

        let gamma: SC::EF = transcript.sample_ext();

        if !is_last_round {
            // Fused w_evals accumulation without intermediate allocation
            tracing::info_span!("whir_w_evals_accum", round = whir_round).in_scope(|| {
                // z_0 is in extension field — must use EF arithmetic
                w_evals_accumulate_ef::<SC>(&mut w_evals, z_0.unwrap(), gamma);
                // z_i values are in base field — use base field eq + EF accumulate
                accumulate_queries::<SC>(&mut w_evals, &zs, gamma);
            });
        }

        m -= k_whir;
        log_rs_domain_size -= 1;
    }

    Ok(WhirProof::<SC> {
        mu_pow_witness,
        whir_sumcheck_polys,
        codeword_commits,
        ood_values,
        folding_pow_witnesses,
        query_phase_pow_witnesses,
        initial_round_opened_rows,
        initial_round_merkle_proofs,
        codeword_opened_values,
        codeword_merkle_proofs,
        final_poly: final_poly.ok_or(WhirProverError::FinalPolyNone)?,
    })
}

/// w_evals accumulation when z is in the extension field.
/// Computes eq evaluations in EF and accumulates into w_evals.
fn w_evals_accumulate_ef<SC: StarkProtocolConfig>(w_evals: &mut [SC::EF], z: SC::EF, gamma: SC::EF)
where
    SC::EF: ExtensionField<SC::F>,
{
    let dim = log2_strict_usize(w_evals.len());
    let powers: Vec<_> = z.exp_powers_of_2().take(dim).collect();
    let low = (dim / 2).min(10);
    let block = 1 << low;
    let left = crate::eq_table(&powers[..low], gamma);
    let right = crate::eq_table(&powers[low..], SC::EF::ONE);
    w_evals
        .par_chunks_exact_mut(block)
        .zip(&right)
        .for_each(|(chunk, &scale)| {
            for (target, &factor) in chunk.iter_mut().zip(&left) {
                *target += scale * factor;
            }
        });
}

/// Split each query's equality polynomial at a cache-sized block boundary.
/// The high bits are constant across a block. This avoids a full scratch
/// vector and a parallel pass over w_evals for each individual query.
fn accumulate_queries<SC: StarkProtocolConfig>(w: &mut [SC::EF], zs: &[SC::F], gamma: SC::EF)
where
    SC::F: TwoAdicField,
    SC::EF: ExtensionField<SC::F>,
{
    let dim = log2_strict_usize(w.len());
    let low = (dim / 2).min(10);
    let block = 1 << low;
    let factors: Vec<_> = zs
        .iter()
        .copied()
        .zip(gamma.powers().skip(2))
        .map(|(z, weight)| {
            let powers: Vec<_> = z.exp_powers_of_2().take(dim).collect();
            let left = crate::eq_table(&powers[..low], SC::F::ONE);
            let right = crate::eq_table(&powers[low..], SC::F::ONE);
            (left, right, weight)
        })
        .collect();
    w.par_chunks_exact_mut(block)
        .enumerate()
        .for_each(|(i, chunk)| {
            for (left, right, weight) in &factors {
                let scale = *weight * right[i];
                for (target, &factor) in chunk.iter_mut().zip(left) {
                    *target += scale * factor;
                }
            }
        });
}

/// Build a Merkle tree from extension field codeword values using packed SIMD hashing.
fn build_ef_merkle_tree_packed<SC>(
    hasher: &SC::Hasher,
    g_rs: Vec<SC::EF>,
    rows_per_query: usize,
) -> CpuMerkleTree<SC::EF, SC::Digest>
where
    SC: StarkProtocolConfig,
    SC::F: TwoAdicField + Ord,
    SC::EF: TwoAdicField + ExtensionField<SC::F>,
{
    use std::any::TypeId;

    let height = g_rs.len();
    let num_leaves = height.next_power_of_two();
    let ef_width = SC::D_EF;

    // Phase 1: Leaf hashing — packed SIMD for BabyBear, allocation-free fallback otherwise.
    let (row_hashes, remaining): (Vec<SC::Digest>, usize) = tracing::info_span!("merkle_tree")
        .in_scope(|| {
            if TypeId::of::<SC::F>() == TypeId::of::<BabyBear>()
                && TypeId::of::<SC::Digest>() == TypeId::of::<[BabyBear; 8]>()
            {
                // SAFETY: BinomialExtensionField<BabyBear, 4> is #[repr(C)] with value: [BabyBear; 4],
                // so the memory layout is contiguous BabyBear values.
                let bb_vals: &[BabyBear] = unsafe {
                    std::slice::from_raw_parts(g_rs.as_ptr().cast::<BabyBear>(), height * ef_width)
                };
                let bb_digests = hash_queries(bb_vals, ef_width, rows_per_query);
                // SAFETY: TypeId checks guarantee SC::Digest = [BabyBear; 8].
                (unsafe { reinterpret_vec(bb_digests) }, 1)
            } else {
                let zero_row = vec![SC::F::ZERO; ef_width];
                (
                    hash_rows_with_padding(
                        num_leaves,
                        height,
                        |r| hasher.hash_slice(g_rs[r].as_basis_coefficients_slice()),
                        || hasher.hash_slice(&zero_row),
                    ),
                    rows_per_query,
                )
            }
        });

    // Phase 2: Build Merkle digest layers using shared helper.
    let layers = build_digest_layers::<SC::F, SC::Hasher>(row_hashes, remaining, hasher);

    let backing_matrix = p3_matrix::dense::RowMajorMatrix::new(g_rs, 1);
    // SAFETY: layers were just computed as correct Merkle hashes over backing_matrix.
    unsafe { CpuMerkleTree::from_raw_parts(backing_matrix, layers, rows_per_query) }
}

/// Hash rows and reduce the interleaved rows of each query before
/// unpacking the SIMD lanes. Only query roots and their ancestors are
/// retained in the proof tree. Avoid materializing all the row digests
/// and re-packing them once per level.
pub(crate) fn hash_queries(
    values: &[BabyBear],
    width: usize,
    rows_per_query: usize,
) -> Vec<[BabyBear; 8]> {
    use openvm_stark_backend::p3_symmetric::{
        CryptographicHasher, PaddingFreeSponge, PseudoCompressionFunction, TruncatedPermutation,
    };
    use p3_baby_bear::default_babybear_poseidon2_16;
    use p3_field::{Field, PackedValue, PrimeCharacteristicRing};

    type P = <BabyBear as Field>::Packing;
    let perm = default_babybear_poseidon2_16();
    let sponge = PaddingFreeSponge::<_, 16, 8, 8>::new(perm.clone());
    let compressor = TruncatedPermutation::<_, 2, 8, 16>::new(perm);
    // WHIR evaluates on a power-of-two domain, so no leaf padding is needed.
    let stride = values.len() / width / rows_per_query;
    assert!(stride.is_power_of_two() && rows_per_query.is_power_of_two());
    assert_eq!(values.len(), stride * width * rows_per_query);
    let mut digests = vec![[BabyBear::ZERO; 8]; stride];
    // One scratch buffer per tile, even when the host only has scalar arithmetic.
    digests
        .par_chunks_mut(P::WIDTH * 128)
        .enumerate()
        .for_each(|(tile, out)| {
            let mut scratch = vec![[P::default(); 8]; rows_per_query];
            for (pack, chunk) in out.chunks_mut(P::WIDTH).enumerate() {
                let base = (tile * 128 + pack) * P::WIDTH;
                for (row, digest) in scratch.iter_mut().enumerate() {
                    let start = row * stride + base;
                    *digest = sponge.hash_iter((0..width).map(|col| {
                        P::from_fn(|lane| {
                            if lane < chunk.len() {
                                values[(start + lane) * width + col]
                            } else {
                                BabyBear::ZERO
                            }
                        })
                    }));
                }
                let mut size = rows_per_query;
                while size > 1 {
                    size /= 2;
                    for i in 0..size {
                        scratch[i] = compressor.compress([scratch[2 * i], scratch[2 * i + 1]]);
                    }
                }
                for (lane, digest) in chunk.iter_mut().enumerate() {
                    *digest = scratch[0].map(|v| v.as_slice()[lane]);
                }
            }
        });
    digests
}

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_backend::{prover::poly::evals_eq_hypercube, FiatShamirTranscript};
    use openvm_stark_sdk::config::baby_bear_poseidon2::{
        default_duplex_sponge, BabyBearPoseidon2Config as SC, EF, F,
    };

    #[test]
    fn blocked_transforms_match_release_across_tiles() {
        for skip in [2, 4, 8] {
            let twiddles = DftTwiddles::new(skip);
            let input: Vec<_> = (0..16384).map(|i| F::from_usize(i * i + 3)).collect();
            let mut reference = crate::device::eval_to_coeff_cpu(&input, &twiddles);
            Mle::coeffs_to_evals_inplace(&mut reference);
            assert_eq!(column_mle(&input, &twiddles), reference);
        }
        let input: Vec<EF> = (0..8192)
            .map(|i| {
                <EF as BasedVectorSpace<F>>::from_basis_coefficients_fn(|j| {
                    F::from_usize(i * i + j * 7)
                })
            })
            .collect();
        assert_eq!(
            codeword::<SC>(input.clone()),
            Radix2DitParallel::default().dft(input)
        );
    }

    #[test]
    fn matches_release_opening_and_transcript() {
        use crate::device::CpuDevice;
        use openvm_stark_backend::prover::{
            stacked_pcs::stacked_commit, whir::prove_whir_opening, DeviceDataTransporter,
        };

        let mut params = openvm_stark_sdk::config::internal_params_with_100_bits_security();
        // Small deterministic fixture. Disable grinding only here so the
        // witness chosen by racing threads cannot change the transcript.
        let whir = &mut params.whir;
        whir.k = 2;
        whir.rounds = vec![openvm_stark_backend::WhirRoundConfig { num_queries: 7 }; 3];
        whir.mu_pow_bits = 0;
        whir.query_phase_pow_bits = 0;
        whir.folding_pow_bits = 0;
        let config = SC::default_from_params(params.clone());
        let hasher = config.hasher();
        let trace = ColMajorMatrix::new((0..768).map(|i| F::from_usize(i * i + 1)).collect(), 3);
        let (_, data) = stacked_commit(hasher, 3, 5, 1, 2, &[&trace]).unwrap();
        let cpu = CpuDevice::new(config.clone()).transport_pcs_data_to_device(&data);
        let mut reference = default_duplex_sponge();
        let point = (0..8)
            .map(|_| FiatShamirTranscript::<SC>::sample_ext(&mut reference))
            .collect_vec();
        let mut actual = reference.clone();
        let expected = prove_whir_opening::<SC, _>(
            &mut reference,
            hasher,
            3,
            1,
            &params.whir,
            &[(&data.matrix, &data.tree)],
            &point,
        )
        .unwrap();
        let got = prove_whir_opening_cpu::<SC, _>(
            &mut actual,
            hasher,
            3,
            1,
            &params.whir,
            &[(&cpu.matrix, &cpu.tree)],
            &point,
        )
        .unwrap();
        assert_eq!(expected, got);
        assert_eq!(
            FiatShamirTranscript::<SC>::sample_ext(&mut reference),
            FiatShamirTranscript::<SC>::sample_ext(&mut actual)
        );
    }

    #[test]
    fn query_roots_match_separate_layers() {
        for (height, width, rows) in [(16, 4, 16), (64, 1, 4), (256, 9, 16), (65536, 4, 16)] {
            let input: Vec<_> = (0..height * width).map(F::from_usize).collect();
            let hashes = crate::merkle::hash_rows_packed_babybear(&input, width, height, height);
            let config = SC::default_from_params(
                openvm_stark_sdk::config::internal_params_with_100_bits_security(),
            );
            let reference = build_digest_layers::<F, _>(hashes, rows, config.hasher());
            assert_eq!(hash_queries(&input, width, rows), reference[0]);
        }
    }

    #[test]
    fn blocked_weights_match_full_equality_vectors() {
        let mut sponge = default_duplex_sponge();
        let gamma = FiatShamirTranscript::<SC>::sample_ext(&mut sponge);
        let z0 = FiatShamirTranscript::<SC>::sample_ext(&mut sponge);
        let queries = [F::ZERO, F::ONE, F::from_usize(7), F::from_usize(7)];
        for dim in [0, 1, 6, 13] {
            let mut expected = vec![EF::ONE; 1 << dim];
            let mut actual = expected.clone();
            let points = std::iter::once(z0).chain(queries.map(EF::from));
            for (point, weight) in points.zip(gamma.powers().skip(1)) {
                let powers: Vec<_> = point.exp_powers_of_2().take(dim).collect();
                for (e, v) in expected.iter_mut().zip(evals_eq_hypercube(&powers)) {
                    *e += weight * v;
                }
            }
            w_evals_accumulate_ef::<SC>(&mut actual, z0, gamma);
            accumulate_queries::<SC>(&mut actual, &queries, gamma);
            assert_eq!(actual, expected);
        }
    }
}
