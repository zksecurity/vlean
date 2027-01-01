//! Trace generation helpers for OpenVM's public primitive & folding AIRs reused verbatim
//! (zero patches to `openvm-recursion-circuit` or `openvm-poseidon2-air`):
//! - `Poseidon2Air<F, 1>` (serves both `Poseidon2PermuteBus` and `Poseidon2CompressBus`)
//! - `TranscriptAir` (serves `TranscriptBus`, exact match to `DuplexTranscript`)
//! - `ExpBitsLenAir` (serves `ExpBitsLenBus` & `RightShiftBus`, BabyBear `< p` canonicality)
//! - `PowerCheckerAir<2, 32>` & `RangeCheckerAir<8>`
//! - `WhirFoldingAir` (serves `WhirFoldingBus`, exact match to `binary_k_fold`)

use core::borrow::BorrowMut;
use std::collections::HashMap;

use eyre::{ensure, Result};
use openvm_poseidon2_air::{
    Poseidon2Config, Poseidon2Constants, Poseidon2SubChip, POSEIDON2_WIDTH,
};
use openvm_recursion_circuit::{
    primitives::{
        exp_bits_len::ExpBitsLenCpuTraceGenerator, pow::PowerCheckerCols, range::RangeCheckerCols,
    },
    transcript::{
        poseidon2::{Poseidon2Cols, CHUNK},
        transcript::TranscriptCols,
    },
    whir::folding::WhirFoldingCols,
};
use p3_air::BaseAir;
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32, TwoAdicField};
use p3_matrix::dense::RowMajorMatrix;
use p3_symmetric::Permutation;
use vlean_zk_verify::transcript::{
    poseidon2_tx, EF, F, RC16_SALT_BEGIN, RC16_SALT_END, RC16_SALT_PARTIAL, RC16_TRANSCRIPT_BEGIN,
    RC16_TRANSCRIPT_END, RC16_TRANSCRIPT_PARTIAL,
};

/// Build `openvm-poseidon2-air`'s `Poseidon2Constants<F>` for dedicated `P_tx` (`RC16_TRANSCRIPT`).
pub fn poseidon2_tx_constants() -> Poseidon2Constants<F> {
    Poseidon2Constants {
        beginning_full_round_constants: RC16_TRANSCRIPT_BEGIN.map(|r| r.map(F::from_u32)),
        partial_round_constants: RC16_TRANSCRIPT_PARTIAL.map(F::from_u32),
        ending_full_round_constants: RC16_TRANSCRIPT_END.map(|r| r.map(F::from_u32)),
    }
}

/// Build `openvm-poseidon2-air`'s `Poseidon2Constants<F>` for dedicated `P_salt` (`RC16_SALT`).
pub fn poseidon2_salt_constants() -> Poseidon2Constants<F> {
    Poseidon2Constants {
        beginning_full_round_constants: RC16_SALT_BEGIN.map(|r| r.map(F::from_u32)),
        partial_round_constants: RC16_SALT_PARTIAL.map(F::from_u32),
        ending_full_round_constants: RC16_SALT_END.map(|r| r.map(F::from_u32)),
    }
}

/// Recorded duplex transcript event `(value, is_sample)` for one child proof.
#[derive(Clone, Debug, Default)]
pub struct RecordedTranscript {
    pub ops: Vec<(F, bool)>,
}

impl RecordedTranscript {
    pub fn observe(&mut self, v: F) {
        self.ops.push((v, false));
    }
    pub fn observe_slice(&mut self, vs: &[F]) {
        for &v in vs {
            self.observe(v);
        }
    }
    pub fn observe_ext(&mut self, e: EF) {
        for &c in <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&e) {
            self.observe(c);
        }
    }
    pub fn sample(&mut self, v: F) {
        self.ops.push((v, true));
    }
    pub fn sample_ext(&mut self, e: EF) {
        for &c in <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&e) {
            self.sample(c);
        }
    }
}

/// Generate the `TranscriptAir` trace for 1 or 2 child proofs, returning `(matrix, poseidon2_perm_inputs)`.
///
/// Exact match to OpenVM's `TranscriptAir` constraints (`transcript/transcript/air.rs`) and
/// `vlean_zk_verify::transcript::DuplexTranscript`.
pub fn generate_transcript_trace(
    proofs: &[RecordedTranscript],
    required_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<[F; POSEIDON2_WIDTH]>)> {
    let perm = poseidon2_tx();
    let width = TranscriptCols::<F>::width();
    let mut rows: Vec<TranscriptCols<F>> = Vec::new();
    let mut perm_inputs: Vec<[F; POSEIDON2_WIDTH]> = Vec::new();

    for (proof_idx, rec) in proofs.iter().enumerate() {
        ensure!(
            !rec.ops.is_empty(),
            "proof {proof_idx} has empty transcript"
        );
        // Group consecutive operations into segments of length 1..=8 with identical `is_sample`.
        let mut segments: Vec<(bool, usize, Vec<F>)> = Vec::new();
        let mut i = 0usize;
        while i < rec.ops.len() {
            let is_sample = rec.ops[i].1;
            let start_tidx = i;
            let mut vals = Vec::with_capacity(CHUNK);
            while i < rec.ops.len() && rec.ops[i].1 == is_sample && vals.len() < CHUNK {
                vals.push(rec.ops[i].0);
                i += 1;
            }
            segments.push((is_sample, start_tidx, vals));
        }

        let mut state = [F::ZERO; POSEIDON2_WIDTH];
        for (si, (is_sample, tidx, vals)) in segments.iter().enumerate() {
            let is_first = si == 0;
            let next_is_sample = segments.get(si + 1).map(|s| s.0);
            let mut mask = [F::ZERO; CHUNK];
            let mut prev_state = state;

            if !*is_sample {
                for (j, &v) in vals.iter().enumerate() {
                    mask[j] = F::ONE;
                    prev_state[j] = v;
                }
            } else {
                for (j, &v) in vals.iter().enumerate() {
                    mask[j] = F::ONE;
                    ensure!(
                        prev_state[CHUNK - 1 - j] == v,
                        "TranscriptAir sample mismatch at proof={proof_idx} tidx={}",
                        tidx + j
                    );
                }
            }

            // Permute on every non-final segment except sample -> observe transitions.
            let permuted = match next_is_sample {
                None => false,
                Some(ns) => !(*is_sample && !ns),
            };
            let mut post_state = prev_state;
            if permuted {
                perm.permute_mut(&mut post_state);
                perm_inputs.push(prev_state);
            }
            state = post_state;

            rows.push(TranscriptCols {
                proof_idx: F::from_usize(proof_idx),
                is_proof_start: F::from_bool(is_first),
                tidx: F::from_usize(*tidx),
                is_sample: F::from_bool(*is_sample),
                mask,
                prev_state,
                post_state,
            });
        }
    }

    let height = rows.len().max(required_height).next_power_of_two();
    let mut flat = vec![F::ZERO; height * width];
    for (r, row) in rows.into_iter().enumerate() {
        let dst: &mut TranscriptCols<F> = flat[r * width..(r + 1) * width].borrow_mut();
        *dst = row;
    }
    Ok((RowMajorMatrix::new(flat, width), perm_inputs))
}

/// Generate the `Poseidon2Air<F, 1>` trace serving all deduplicated `permute` and `compress` calls
/// using stock Horizen `RC16` (`P_std`).
pub fn generate_poseidon2_trace(
    perm_inputs: &[[F; POSEIDON2_WIDTH]],
    compress_inputs: &[[F; POSEIDON2_WIDTH]],
    required_height: usize,
) -> Result<RowMajorMatrix<F>> {
    generate_poseidon2_trace_with_constants(
        Poseidon2Config::default().constants,
        perm_inputs,
        compress_inputs,
        required_height,
    )
}

/// Generate a `Poseidon2Air<F, 1>` trace for an explicit round-constant schedule (`P_std`, `P_tx`,
/// or `P_salt`).
pub fn generate_poseidon2_trace_with_constants(
    constants: Poseidon2Constants<F>,
    perm_inputs: &[[F; POSEIDON2_WIDTH]],
    compress_inputs: &[[F; POSEIDON2_WIDTH]],
    required_height: usize,
) -> Result<RowMajorMatrix<F>> {
    let mut counts: HashMap<[u32; POSEIDON2_WIDTH], ([F; POSEIDON2_WIDTH], usize, usize)> =
        HashMap::new();
    for &inp in perm_inputs {
        let key = inp.map(|x| x.as_canonical_u32());
        let e = counts.entry(key).or_insert((inp, 0, 0));
        e.1 += 1;
    }
    for &inp in compress_inputs {
        let key = inp.map(|x| x.as_canonical_u32());
        let e = counts.entry(key).or_insert((inp, 0, 0));
        e.2 += 1;
    }
    let entries: Vec<([F; POSEIDON2_WIDTH], usize, usize)> = counts.into_values().collect();
    let entries_len = entries.len();
    let height = entries_len.max(required_height).next_power_of_two();
    let width = Poseidon2Cols::<F, 1>::width();
    let sub_chip = Poseidon2SubChip::<F, 1>::new(constants);
    let inner_width = sub_chip.air.width();

    let mut states: Vec<[F; POSEIDON2_WIDTH]> = entries.iter().map(|e| e.0).collect();
    states.resize(height, [F::ZERO; POSEIDON2_WIDTH]);
    let inner_trace = sub_chip.generate_trace(states);

    let mut flat = vec![F::ZERO; height * width];
    for r in 0..height {
        let row = &mut flat[r * width..(r + 1) * width];
        row[..inner_width]
            .copy_from_slice(&inner_trace.values[r * inner_width..(r + 1) * inner_width]);
        if r < entries_len {
            let cols: &mut Poseidon2Cols<F, 1> = row.borrow_mut();
            cols.permute_mult = F::from_usize(entries[r].1);
            cols.compress_mult = F::from_usize(entries[r].2);
        }
    }
    Ok(RowMajorMatrix::new(flat, width))
}

/// Generate the `ExpBitsLenAir` trace via OpenVM's public `ExpBitsLenCpuTraceGenerator`.
///
/// Each request is `(base, bit_src, num_bits, shift_bits, shift_mult)`.
pub fn generate_exp_bits_len_trace(
    requests: &[(F, F, usize, usize, u32)],
    required_height: usize,
) -> Result<RowMajorMatrix<F>> {
    let gen = ExpBitsLenCpuTraceGenerator::default();
    gen.add_requests_with_shift(requests.iter().copied());
    let needed = requests.len() * 32;
    let h = needed.max(required_height).next_power_of_two();
    gen.generate_trace_row_major(Some(h))
        .ok_or_else(|| eyre::eyre!("ExpBitsLen trace height overflow"))
}

/// Generate `PowerCheckerAir<2, 32>` trace (`height = 32`).
pub fn generate_power_checker_trace(
    pow_mults: &[usize; 32],
    range_mults: &[usize; 32],
) -> RowMajorMatrix<F> {
    let width = PowerCheckerCols::<F>::width();
    let mut flat = vec![F::ZERO; 32 * width];
    let mut p = F::ONE;
    for i in 0..32 {
        let cols: &mut PowerCheckerCols<F> = flat[i * width..(i + 1) * width].borrow_mut();
        cols.log = F::from_usize(i);
        cols.pow = p;
        cols.mult_pow = F::from_usize(pow_mults[i]);
        cols.mult_range = F::from_usize(range_mults[i]);
        p = p.double();
    }
    RowMajorMatrix::new(flat, width)
}

/// Generate `RangeCheckerAir<8>` trace (`height = 256`).
pub fn generate_range_checker_trace(mults: &[usize; 256]) -> RowMajorMatrix<F> {
    let width = RangeCheckerCols::<F>::width();
    let mut flat = vec![F::ZERO; 256 * width];
    for i in 0..256 {
        let cols: &mut RangeCheckerCols<F> = flat[i * width..(i + 1) * width].borrow_mut();
        cols.value = F::from_usize(i);
        cols.mult = F::from_usize(mults[i]);
    }
    RowMajorMatrix::new(flat, width)
}

/// Witness for one `2^k`-leaf binary fold executed on OpenVM's public `WhirFoldingAir`.
#[derive(Clone, Debug)]
pub struct WhirFoldQueryWitness {
    pub proof_idx: usize,
    pub whir_round: usize,
    pub query_idx: usize,
    pub coset_shift: F,
    pub leaves: Vec<EF>,
    pub alphas: Vec<EF>,
}

/// Generate the `WhirFoldingAir` trace for a batch of `k`-fold queries, returning
/// `(matrix, Vec<(z_final, y_final)>)`.
pub fn generate_whir_folding_trace(
    queries: &[WhirFoldQueryWitness],
    k: usize,
    required_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(F, EF)>)> {
    let n = 1usize << k;
    let omega_k = F::two_adic_generator(k);
    let omega_k_inv = omega_k.inverse();
    let tw: Vec<F> = omega_k.powers().take(n / 2).collect();
    let inv_tw: Vec<F> = omega_k_inv.powers().take(n / 2).collect();

    let width = WhirFoldingCols::<F>::width();
    let mut rows: Vec<WhirFoldingCols<F>> = Vec::with_capacity(queries.len() * (n - 1));
    let mut outputs = Vec::with_capacity(queries.len());

    for q in queries {
        ensure!(q.leaves.len() == n && q.alphas.len() == k, "bad fold shape");
        let z_final = q.coset_shift.exp_power_of_2(k);
        let mut cur = q.leaves.clone();
        let mut x_pow = q.coset_shift;
        let mut x_inv_pow = q.coset_shift.inverse();
        let start_idx = rows.len();

        for (j, &alpha) in q.alphas.iter().enumerate() {
            let m = n >> (j + 1);
            let mut next = Vec::with_capacity(m);
            for i in 0..m {
                let tw_i = tw[i << j];
                let t = tw_i * x_pow;
                let t_inv = inv_tw[i << j] * x_inv_pow;
                let lv = cur[i];
                let rv = cur[i + m];
                let val = lv + (alpha - t) * (lv - rv) * t_inv.halve();
                next.push(val);

                let mut c = WhirFoldingCols {
                    is_valid: F::ONE,
                    proof_idx: F::from_usize(q.proof_idx),
                    whir_round: F::from_usize(q.whir_round),
                    query_idx: F::from_usize(q.query_idx),
                    is_root: F::from_bool(m == 1),
                    coset_shift: x_pow,
                    coset_idx: F::from_usize(i),
                    height: F::from_usize(j + 1),
                    twiddle: tw_i,
                    coset_size: F::from_usize(m),
                    z_final,
                    value: [F::ZERO; 4],
                    left_value: [F::ZERO; 4],
                    right_value: [F::ZERO; 4],
                    y_final: [F::ZERO; 4],
                    alpha: [F::ZERO; 4],
                };
                c.value.copy_from_slice(val.as_basis_coefficients_slice());
                c.left_value
                    .copy_from_slice(lv.as_basis_coefficients_slice());
                c.right_value
                    .copy_from_slice(rv.as_basis_coefficients_slice());
                c.alpha.copy_from_slice(alpha.as_basis_coefficients_slice());
                rows.push(c);
            }
            cur = next;
            x_pow = x_pow.square();
            x_inv_pow = x_inv_pow.square();
        }
        let y_final = cur[0];
        let yf_arr = y_final.as_basis_coefficients_slice();
        for row in &mut rows[start_idx..] {
            row.y_final.copy_from_slice(yf_arr);
        }
        outputs.push((z_final, y_final));
    }

    let height = rows.len().max(required_height).next_power_of_two();
    let mut flat = vec![F::ZERO; height * width];
    for (r, row) in rows.into_iter().enumerate() {
        let dst: &mut WhirFoldingCols<F> = flat[r * width..(r + 1) * width].borrow_mut();
        *dst = row;
    }
    Ok((RowMajorMatrix::new(flat, width), outputs))
}

#[cfg(test)]
mod tests {
    use core::borrow::Borrow;
    use std::sync::Arc;

    use openvm_recursion_circuit::{
        bus::{Poseidon2CompressBus, Poseidon2PermuteBus},
        transcript::poseidon2::{Poseidon2Air, Poseidon2Cols},
    };
    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use p3_field::PrimeField32;
    use p3_matrix::Matrix;
    use vlean_zk_prove::extract::{eval_row_base_raw, extract_air_vk};
    use vlean_zk_verify::transcript::{poseidon2_salt, poseidon2_tx};

    use super::*;

    #[test]
    fn test_poseidon2_tx_and_salt_air_match_native_kat() {
        let input: [F; POSEIDON2_WIDTH] = core::array::from_fn(F::from_usize);

        const KAT_PTX_0_15: [u32; POSEIDON2_WIDTH] = [
            1_408_327_810,
            1_633_106_941,
            1_826_680_314,
            135_604_384,
            1_491_120_161,
            1_254_278_457,
            746_395_730,
            1_691_894_070,
            47_673_061,
            927_055_061,
            212_774_846,
            718_214_333,
            63_258_972,
            159_184_912,
            251_907_081,
            1_066_999_737,
        ];
        const KAT_PSALT_0_15: [u32; POSEIDON2_WIDTH] = [
            331_290_117,
            573_540_771,
            128_069_812,
            1_311_468_061,
            189_895_908,
            566_032_059,
            1_612_424_918,
            1_742_689_035,
            1_502_597_319,
            1_581_687_522,
            1_998_004_015,
            942_834_014,
            426_494_048,
            956_677_347,
            223_798_497,
            482_070_162,
        ];
        let mut expected_tx = input;
        poseidon2_tx().permute_mut(&mut expected_tx);
        assert_eq!(expected_tx.map(|x| x.as_canonical_u32()), KAT_PTX_0_15);
        let mut expected_salt = input;
        poseidon2_salt().permute_mut(&mut expected_salt);
        assert_eq!(expected_salt.map(|x| x.as_canonical_u32()), KAT_PSALT_0_15);

        for (label, constants, expected_out) in [
            ("P_tx", poseidon2_tx_constants(), expected_tx),
            ("P_salt", poseidon2_salt_constants(), expected_salt),
        ] {
            let trace =
                generate_poseidon2_trace_with_constants(constants, &[input], &[], 4).expect(label);
            let w = Poseidon2Cols::<F, 1>::width();
            let row0: &Poseidon2Cols<F, 1> = trace.values[..w].borrow();
            assert_eq!(row0.inner.inputs, input, "{label} AIR input mismatch");
            assert_eq!(
                row0.inner.ending_full_rounds[3].post, expected_out,
                "{label} AIR output != native permutation output"
            );

            let air: AirRef<SC> = Arc::new(Poseidon2Air::<F, 1> {
                subair: Poseidon2SubChip::<F, 1>::new(constants).air,
                poseidon2_permute_bus: Poseidon2PermuteBus::new(0),
                poseidon2_compress_bus: Poseidon2CompressBus::new(1),
            });
            let h = trace.height();
            let air_vk =
                extract_air_vk(0, &air, h, h, (2 * h).max(128), None).expect("extract p2 air");
            for r in 0..h {
                let vals = eval_row_base_raw(
                    &air_vk,
                    &[],
                    &trace.values,
                    &[],
                    r,
                    (r + 1) % h,
                    F::from_bool(r == 0),
                    F::from_bool(r + 1 == h),
                    F::from_bool(r + 1 < h),
                );
                for (ci, &cid) in air_vk.constraints.iter().enumerate() {
                    assert_eq!(
                        vals[cid],
                        F::ZERO,
                        "{label} constraint {ci} failed at row {r}"
                    );
                }
            }
            let _ = expected_out.map(|x| x.as_canonical_u32());
        }
    }
}
