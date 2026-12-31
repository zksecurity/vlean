//! BaseCaseZkProof Horner spot-check AIR (exact per-mask `vlean-z0-1` verification).
//!
//! Evaluates `eval_poly_horner(coeffs, w_pt) == fresh_val + gamma_fin * carried_val` for both
//! `t_fin` source spot checks (`w_pt = zi in F`) and all `mask_queries` individual mask spot checks
//! (`w_pt = omega_mask^idx in F`).
//!
//! Processes up to 4 `EF` coefficients per row in highest-degree-first order. Short final chunks
//! (`chunk_len in {1, 2, 3}`) are right-aligned in `(c0, c1, c2, c3)` with constrained leading
//! zeros and one-hot `len_sel[0..4]` selecting `w_step in {w, w^2, w^3, w^4}` so ONE degree-2
//! Horner update handles every chunk length `1..=4`:
//!   `acc_out = prev_acc * w_step + c0 * w3 + c1 * w2 + c2 * w1 + c3`.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{D_EF, EF, F};

use crate::{
    assert_ext_eq, base_case_target::BlindedCoeffLookupBus, ef_to_array, ext_add, ext_mul,
    ext_scale,
};

#[derive(Clone, Copy, Debug)]
pub struct BaseCaseSpotResultBus(pub PermutationCheckBus);

impl BaseCaseSpotResultBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct BaseCaseSpotCheckCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    /// Polynomial identifier: `0` = source `f*_full`, `1..=num_masks` = blinded masks `xi*_full`.
    pub poly_id: T,
    /// Expected full polynomial length (message + randomness), constrained on `is_first` and emitted on `result_bus`.
    pub poly_len: T,
    pub query_idx: T,
    pub is_first: T,
    pub is_last: T,
    /// `is_valid * (1 - is_first)` (precomputed boolean to keep transition checks <= deg 3).
    pub is_cont: T,
    /// One-hot chunk length selector: `len_sel[k] == 1` means `chunk_len = k + 1` (`1..=4`).
    pub len_sel: [T; 4],
    /// Index of the highest-degree active coefficient in this row (counts down by 4 per row to `chunk_len - 1`).
    pub top_idx: T,

    /// Base-field evaluation point `w` and powers `w^2, w^3, w^4`, plus selected `w^{chunk_len}`.
    pub w1: T,
    pub w2: T,
    pub w3: T,
    pub w4: T,
    pub w_step: T,

    pub prev_acc: [T; D_EF],
    pub c0: [T; D_EF],
    pub c1: [T; D_EF],
    pub c2: [T; D_EF],
    pub c3: [T; D_EF],
    pub acc_out: [T; D_EF],

    /// Terminal spot-check operands (constrained on `is_last == 1`):
    /// `acc_out == fresh_val + gamma_fin * carried_val`.
    pub fresh_val: [T; D_EF],
    pub carried_val: [T; D_EF],
    pub gamma_fin: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct BaseCaseSpotCheckAir {
    pub coeff_lookup_bus: BlindedCoeffLookupBus,
    pub result_bus: BaseCaseSpotResultBus,
}

impl BaseAir<F> for BaseCaseSpotCheckAir {
    fn width(&self) -> usize {
        BaseCaseSpotCheckCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for BaseCaseSpotCheckAir {}
impl PartitionedBaseAir<F> for BaseCaseSpotCheckAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for BaseCaseSpotCheckAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &BaseCaseSpotCheckCols<AB::Var> = (*loc).borrow();
            let nr: &BaseCaseSpotCheckCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont] {
            builder.assert_bool(bit);
        }
        for bit in l.len_sel {
            builder.assert_bool(bit);
        }
        builder.assert_eq(
            l.len_sel[0] + l.len_sel[1] + l.len_sel[2] + l.len_sel[3],
            l.is_valid,
        );
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder
            .when(l.is_first)
            .assert_eq(l.top_idx + AB::Expr::ONE, l.poly_len);

        // Only the last row of a polynomial evaluation may have a short chunk (< 4 coeffs),
        // and on the last row `top_idx` must equal `chunk_len - 1` so the chunk ends at coeff 0.
        let is_short: AB::Expr = l.len_sel[0] + l.len_sel[1] + l.len_sel[2];
        builder.when(is_short).assert_one(l.is_last);
        let chunk_minus_1: AB::Expr =
            l.len_sel[1] + l.len_sel[2] * AB::Expr::TWO + l.len_sel[3] * AB::Expr::from_u32(3);
        builder
            .when(l.is_last)
            .assert_eq(l.top_idx, chunk_minus_1.clone());

        // Enforce leading zero coefficients for right-aligned short chunks
        let zero_ef = [
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        assert_ext_eq(
            &mut builder.when(l.len_sel[0] + l.len_sel[1] + l.len_sel[2]),
            l.c0.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.len_sel[0] + l.len_sel[1]),
            l.c1.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.len_sel[0]),
            l.c2.map(Into::into),
            zero_ef.clone(),
        );

        // Powers of base-field evaluation point w (degree 2)
        builder.when(l.is_valid).assert_eq(l.w2, l.w1 * l.w1);
        builder.when(l.is_valid).assert_eq(l.w3, l.w2 * l.w1);
        builder.when(l.is_valid).assert_eq(l.w4, l.w2 * l.w2);
        builder.assert_eq(
            l.w_step,
            l.len_sel[0] * l.w1 + l.len_sel[1] * l.w2 + l.len_sel[2] * l.w3 + l.len_sel[3] * l.w4,
        );

        // Start of evaluation: prev_acc == 0
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_acc.map(Into::into),
            zero_ef,
        );

        // Unified degree-3 Horner step across all chunk lengths 1..=4
        let step = ext_add(
            ext_add(
                ext_scale(l.prev_acc.map(Into::into), l.w_step.into()),
                ext_scale(l.c0.map(Into::into), l.w3.into()),
            ),
            ext_add(
                ext_add(
                    ext_scale(l.c1.map(Into::into), l.w2.into()),
                    ext_scale(l.c2.map(Into::into), l.w1.into()),
                ),
                l.c3.map(Into::into),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.acc_out.map(Into::into),
            step,
        );

        // Terminal spot-check equation: acc_out == fresh_val + gamma_fin * carried_val (degree 3)
        let rhs = ext_add(
            l.fresh_val.map(Into::into),
            ext_mul(l.gamma_fin.map(Into::into), l.carried_val.map(Into::into)),
        );
        assert_ext_eq(&mut builder.when(l.is_last), l.acc_out.map(Into::into), rhs);

        // Transitions across consecutive chunks of the same evaluation (all <= degree 3)
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_zero(l.is_last);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.poly_id, l.poly_id);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.poly_len, l.poly_len);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.query_idx, l.query_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.top_idx + AB::Expr::from_u32(4), l.top_idx);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.w1, l.w1);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_acc.map(Into::into),
            l.acc_out.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // Bind every active Horner coefficient directly to the shared transcript-observed blinded table
        let en0: AB::Expr = l.len_sel[3].into();
        let en1: AB::Expr = l.len_sel[2] + l.len_sel[3];
        let en2: AB::Expr = l.len_sel[1] + l.len_sel[2] + l.len_sel[3];
        let idx0: AB::Expr = l.top_idx.into();
        let idx1: AB::Expr = l.top_idx - l.len_sel[3];
        let idx2: AB::Expr = l.top_idx - l.len_sel[2] - l.len_sel[3] * AB::Expr::TWO;
        let idx3: AB::Expr = l.top_idx - chunk_minus_1;
        for (c_arr, c_idx, en) in [
            (l.c0, idx0, en0),
            (l.c1, idx1, en1),
            (l.c2, idx2, en2),
            (l.c3, idx3, l.is_valid.into()),
        ] {
            let mut lmsg = Vec::with_capacity(3 + D_EF);
            lmsg.push(l.proof_idx.into());
            lmsg.push(l.poly_id.into());
            lmsg.push(c_idx);
            lmsg.extend(c_arr.map(Into::into));
            self.coeff_lookup_bus.0.lookup_key(builder, lmsg, en);
        }

        // Emit verified spot-check record on `is_last == 1`
        let mut msg = Vec::with_capacity(5 + 3 * D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.poly_id.into());
        msg.push(l.poly_len.into());
        msg.push(l.query_idx.into());
        msg.push(l.w1.into());
        msg.extend(l.fresh_val.map(Into::into));
        msg.extend(l.carried_val.map(Into::into));
        msg.extend(l.gamma_fin.map(Into::into));
        self.result_bus.0.send(builder, msg, l.is_last);
    }
}

/// Witness for one BaseCase Horner spot-check evaluation.
#[derive(Clone, Debug)]
pub struct SpotCheckWitness {
    pub proof_idx: usize,
    pub poly_id: usize,
    pub query_idx: usize,
    /// Polynomial coefficients in ascending degree order `[a_0, a_1, ..., a_{L-1}]`.
    pub coeffs: Vec<EF>,
    pub w: F,
    pub fresh_val: EF,
    pub carried_val: EF,
    pub gamma_fin: EF,
}

/// Generate padded power-of-two trace rows for `BaseCaseSpotCheckAir`.
pub fn generate_spot_check_trace(
    witnesses: &[SpotCheckWitness],
    min_height: usize,
) -> Result<RowMajorMatrix<F>> {
    let mut rows: Vec<BaseCaseSpotCheckCols<F>> = Vec::new();
    for sc in witnesses {
        ensure!(!sc.coeffs.is_empty(), "empty spot-check polynomial");
        let w1 = sc.w;
        let w2 = w1 * w1;
        let w3 = w2 * w1;
        let w4 = w2 * w2;
        let w_pows = [w1, w2, w3, w4];

        // Traverse coefficients in highest-degree-first order in chunks of up to 4.
        let rev: Vec<EF> = sc.coeffs.iter().rev().copied().collect();
        let num_chunks = rev.len().div_ceil(4);
        let mut acc = EF::ZERO;

        for (ci, chunk) in rev.chunks(4).enumerate() {
            let k = chunk.len(); // 1..=4
            let is_first = ci == 0;
            let is_last = ci + 1 == num_chunks;
            let mut len_sel = [F::ZERO; 4];
            len_sel[k - 1] = F::ONE;
            let w_step = w_pows[k - 1];

            // Right-align chunk into [c0, c1, c2, c3] with leading zeros when k < 4
            let mut cs = [EF::ZERO; 4];
            for (j, &coeff) in chunk.iter().enumerate() {
                cs[4 - k + j] = coeff;
            }
            let prev_acc = acc;
            acc = prev_acc * w_step + cs[0] * w3 + cs[1] * w2 + cs[2] * w1 + cs[3];

            if is_last {
                ensure!(
                    acc == sc.fresh_val + sc.gamma_fin * sc.carried_val,
                    "spot-check polynomial evaluation mismatch on poly_id={} query={}",
                    sc.poly_id,
                    sc.query_idx
                );
            }

            rows.push(BaseCaseSpotCheckCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(sc.proof_idx),
                poly_id: F::from_usize(sc.poly_id),
                poly_len: F::from_usize(sc.coeffs.len()),
                query_idx: F::from_usize(sc.query_idx),
                is_first: F::from_bool(is_first),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(!is_first),
                len_sel,
                top_idx: F::from_usize(sc.coeffs.len() - 1 - 4 * ci),
                w1,
                w2,
                w3,
                w4,
                w_step,
                prev_acc: ef_to_array(prev_acc),
                c0: ef_to_array(cs[0]),
                c1: ef_to_array(cs[1]),
                c2: ef_to_array(cs[2]),
                c3: ef_to_array(cs[3]),
                acc_out: ef_to_array(acc),
                fresh_val: ef_to_array(if is_last { sc.fresh_val } else { EF::ZERO }),
                carried_val: ef_to_array(if is_last { sc.carried_val } else { EF::ZERO }),
                gamma_fin: ef_to_array(if is_last { sc.gamma_fin } else { EF::ZERO }),
            });
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, BaseCaseSpotCheckCols::default());
    let width = BaseCaseSpotCheckCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.poly_id,
            r.poly_len,
            r.query_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.len_sel[0],
            r.len_sel[1],
            r.len_sel[2],
            r.len_sel[3],
            r.top_idx,
            r.w1,
            r.w2,
            r.w3,
            r.w4,
            r.w_step,
        ]);
        for arr in [
            r.prev_acc,
            r.c0,
            r.c1,
            r.c2,
            r.c3,
            r.acc_out,
            r.fresh_val,
            r.carried_val,
            r.gamma_fin,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok(RowMajorMatrix::new(flat, width))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef, random_f},
    };
    use vlean_zk_verify::params::eval_poly_horner;

    use super::*;

    #[test]
    fn test_base_case_spot_check_all_mod4_lengths_and_tamper() {
        let mut rng = os_rng().expect("os rng");
        let gamma_fin = random_ef(&mut rng);

        // Cover all 4 remainder classes mod 4: lengths 1 (1%4), 10 (2%4), 15 (3%4), 12 (0%4), plus 209 (source length)!
        let mut witnesses = Vec::new();
        for (pid, len) in [1usize, 10, 15, 12, 209].into_iter().enumerate() {
            let coeffs: Vec<EF> = (0..len).map(|_| random_ef(&mut rng)).collect();
            let w = random_f(&mut rng);
            let eval = eval_poly_horner(&coeffs, w);
            let carried_val = random_ef(&mut rng);
            let fresh_val = eval - gamma_fin * carried_val;
            witnesses.push(SpotCheckWitness {
                proof_idx: 0,
                poly_id: pid,
                query_idx: 0,
                coeffs,
                w,
                fresh_val,
                carried_val,
                gamma_fin,
            });
        }

        let trace = generate_spot_check_trace(&witnesses, 128).expect("trace");
        let air = BaseCaseSpotCheckAir {
            coeff_lookup_bus: BlindedCoeffLookupBus::new(0),
            result_bus: BaseCaseSpotResultBus::new(1),
        };
        let air_ref: AirRef<SC> = Arc::new(air);
        let h = trace.height();
        let air_vk = extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");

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
                assert_eq!(vals[cid], F::ZERO, "constraint {ci} failed at row {r}");
            }
        }

        // Negative test: non-zero leading coefficient `c0` on a short final chunk (row 0, len=1) fails!
        let mut bad = trace.values.clone();
        bad[18 + D_EF] = F::ONE; // c0[0] on row 0 (len_sel[0] == 1)
        let vals = eval_row_base_raw(&air_vk, &[], &bad, &[], 0, 1, F::ONE, F::ZERO, F::ONE);
        assert!(air_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));
    }
}
