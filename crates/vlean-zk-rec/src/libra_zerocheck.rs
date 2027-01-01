//! `l_skip = 0` degree-7 Libra-masked ZeroCheck multilinear sumcheck AIR.
//!
//! Instead of computing degree-7 Lagrange interpolation in-circuit, each round row witnesses the
//! 8 monomial coefficients `c[0..8]` (`p(X) = sum_{d=0}^7 c_d X^d`) of the round polynomial:
//! - `p(0) + p(1) == cur_sum` (degree 1)
//! - `p(k) == s_eval[k - 1]` for `k = 1..=7` (degree 1, matching the 7 transcript-observed evals)
//! - `r_pow[d] = r^d` for `d = 2..=7` (degree 2)
//! - `next_sum = c_0 + sum_{d=1}^7 c_d * r^d` (degree 2)
//! - On the final round (`is_last == 1`), checks `lambda_g * g_r_target == next_sum - f_at_r`
//!   (degree 2) and emits `g_r_target` for `BaseCaseTargetAir`.
//!
//! Maximum constraint degree across the entire AIR is 3.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::bus::{TranscriptBus, TranscriptBusMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::{
    params::{interpolate_at_0_to_d, precompute_inv_fact, ZEROCHECK_S_DEG},
    transcript::{D_EF, EF, F},
};

use crate::{
    assert_ext_eq, ef_to_array,
    eq_eval::{ChallengeVecLookupBus, VEC_R},
    ext_add, ext_mul, ext_scale, ext_sub,
};

pub const S_DEG: usize = ZEROCHECK_S_DEG; // 7
pub const NUM_COEFFS: usize = S_DEG + 1; // 8

#[derive(Clone, Copy, Debug)]
pub struct LibraZeroCheckEndBus(pub PermutationCheckBus);

impl LibraZeroCheckEndBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct LibraZeroCheckCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub round_idx: T,
    pub is_first: T,
    pub is_last: T,
    /// `is_valid * (1 - is_first)`
    pub is_cont: T,
    /// Transcript offset at start of this round, and carried start offset for the proof.
    pub tidx: T,
    pub tidx_start: T,
    /// Multiplicity of `(proof_idx, VEC_R, round_idx, r_pows[0])` served on `ChallengeVecLookupBus`.
    pub r_num_lookups: T,

    pub cur_sum: [T; D_EF],
    pub next_sum: [T; D_EF],
    /// Monomial coefficients `c_0 .. c_7` of `p(X)`.
    pub coeffs: [[T; D_EF]; NUM_COEFFS],
    /// Transcript-observed evaluations `s(1) .. s(7)`.
    pub evals: [[T; D_EF]; S_DEG],
    /// Round challenge `r` and powers `r^2 .. r^7`.
    pub r_pows: [[T; D_EF]; S_DEG],

    /// Initial & final Libra binding fields (carried on `is_first` / `is_last`).
    pub lambda_g: [T; D_EF],
    pub lambda_g_inv: [T; D_EF],
    pub libra_g: [T; D_EF],
    pub f_at_r: [T; D_EF],
    pub g_r_target: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct LibraZeroCheckAir {
    pub transcript_bus: TranscriptBus,
    pub challenge_bus: ChallengeVecLookupBus,
    pub end_bus: LibraZeroCheckEndBus,
}

impl BaseAir<F> for LibraZeroCheckAir {
    fn width(&self) -> usize {
        LibraZeroCheckCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for LibraZeroCheckAir {}
impl PartitionedBaseAir<F> for LibraZeroCheckAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for LibraZeroCheckAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &LibraZeroCheckCols<AB::Var> = (*loc).borrow();
            let nr: &LibraZeroCheckCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.round_idx);
        builder.when(l.is_first).assert_eq(l.tidx, l.tidx_start);

        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        // Enforce lambda_g != 0 on first row (matches verifier.rs:104)
        let lam_prod = ext_mul(l.lambda_g.map(Into::into), l.lambda_g_inv.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_first), lam_prod, one_ef);

        // Initial sum: cur_sum == lambda_g * libra_g (degree 3)
        let init_sum = ext_mul(l.lambda_g.map(Into::into), l.libra_g.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.cur_sum.map(Into::into),
            init_sum,
        );

        // Sumcheck consistency: p(0) + p(1) = 2*c_0 + sum_{d=1}^7 c_d == cur_sum (degree 2)
        let mut p0_plus_p1 = ext_add(l.coeffs[0].map(Into::into), l.coeffs[0].map(Into::into));
        for d in 1..NUM_COEFFS {
            p0_plus_p1 = ext_add(p0_plus_p1, l.coeffs[d].map(Into::into));
        }
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            p0_plus_p1,
            l.cur_sum.map(Into::into),
        );

        // Monomial consistency with the 7 observed evaluations s(k) = sum_d k^d * c_d (degree 2)
        for k in 1..=S_DEG {
            let mut acc = l.coeffs[0].map(Into::into);
            let mut kp: u32 = k as u32;
            for d in 1..NUM_COEFFS {
                acc = ext_add(
                    acc,
                    ext_scale(l.coeffs[d].map(Into::into), AB::Expr::from_u32(kp)),
                );
                kp *= k as u32;
            }
            assert_ext_eq(
                &mut builder.when(l.is_valid),
                acc,
                l.evals[k - 1].map(Into::into),
            );
        }

        // Challenge powers r^2 .. r^7 (degree 3)
        for d in 1..S_DEG {
            let prod = ext_mul(l.r_pows[d - 1].map(Into::into), l.r_pows[0].map(Into::into));
            assert_ext_eq(
                &mut builder.when(l.is_valid),
                l.r_pows[d].map(Into::into),
                prod,
            );
        }

        // Evaluate p(r) = c_0 + sum_{d=1}^7 c_d * r^d == next_sum (degree 3)
        let mut p_at_r = l.coeffs[0].map(Into::into);
        for d in 1..NUM_COEFFS {
            p_at_r = ext_add(
                p_at_r,
                ext_mul(l.coeffs[d].map(Into::into), l.r_pows[d - 1].map(Into::into)),
            );
        }
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.next_sum.map(Into::into),
            p_at_r,
        );

        // Terminal Libra check: lambda_g * g_r_target == next_sum - f_at_r (degree 3)
        let lhs_fin = ext_mul(l.lambda_g.map(Into::into), l.g_r_target.map(Into::into));
        let rhs_fin = ext_sub(l.next_sum.map(Into::into), l.f_at_r.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_last), lhs_fin, rhs_fin);

        // Transitions across consecutive rounds of one proof (all <= degree 3)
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
            .assert_eq(n.round_idx, l.round_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_usize((S_DEG + 1) * D_EF));
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.tidx_start, l.tidx_start);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.cur_sum.map(Into::into),
            l.next_sum.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.lambda_g.map(Into::into),
            l.lambda_g.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.libra_g.map(Into::into),
            l.libra_g.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // Consume 7 observed EF evals (28 F) and 1 sampled EF challenge r_j (4 F) directly from TranscriptBus
        for k in 0..S_DEG {
            for j in 0..D_EF {
                self.transcript_bus.receive(
                    builder,
                    l.proof_idx,
                    TranscriptBusMessage {
                        tidx: l.tidx + AB::Expr::from_usize(k * D_EF + j),
                        value: l.evals[k][j].into(),
                        is_sample: AB::Expr::ZERO,
                    },
                    l.is_valid,
                );
            }
        }
        for j in 0..D_EF {
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(S_DEG * D_EF + j),
                    value: l.r_pows[0][j].into(),
                    is_sample: AB::Expr::ONE,
                },
                l.is_valid,
            );
        }

        builder
            .when(AB::Expr::ONE - l.is_valid)
            .assert_zero(l.r_num_lookups);

        // Serve sampled challenge r_j on ChallengeVecLookupBus
        let mut rcm = Vec::with_capacity(3 + D_EF);
        rcm.push(l.proof_idx.into());
        rcm.push(AB::Expr::from_usize(VEC_R));
        rcm.push(l.round_idx.into());
        rcm.extend(l.r_pows[0].map(Into::into));
        self.challenge_bus
            .0
            .add_key_with_lookups(builder, rcm, l.r_num_lookups);

        // Emit verified `(proof_idx, tidx_start, num_rounds, lambda_g, libra_g, f_at_r, g_r_target)` on final round
        let mut msg = Vec::with_capacity(3 + 4 * D_EF);
        msg.push(l.proof_idx.into());
        msg.push(l.tidx_start.into());
        msg.push(l.round_idx + AB::Expr::ONE);
        msg.extend(l.lambda_g.map(Into::into));
        msg.extend(l.libra_g.map(Into::into));
        msg.extend(l.f_at_r.map(Into::into));
        msg.extend(l.g_r_target.map(Into::into));
        self.end_bus.0.send(builder, msg, l.is_last);
    }
}

/// Convert evaluations `y[0..=7]` at `{0, 1, ..., 7}` into exact monomial coefficients `c[0..=7]`
/// via Newton divided differences -> power basis.
pub fn evals_0_to_7_to_monomials(y: &[EF; NUM_COEFFS]) -> [EF; NUM_COEFFS] {
    let inv_fact = precompute_inv_fact(S_DEG);
    // Forward differences: dd[k] = Delta^k y(0) / k!
    let mut diff = *y;
    let mut dd = [EF::ZERO; NUM_COEFFS];
    dd[0] = diff[0];
    for k in 1..NUM_COEFFS {
        for i in (k..NUM_COEFFS).rev() {
            diff[i] -= diff[i - 1];
        }
        dd[k] = diff[k] * inv_fact[k];
    }
    // Expand sum_k dd[k] * prod_{j=0}^{k-1} (X - j) into monomial basis.
    let mut coeffs = [EF::ZERO; NUM_COEFFS];
    let mut basis = [EF::ZERO; NUM_COEFFS];
    basis[0] = EF::ONE;
    for k in 0..NUM_COEFFS {
        for d in 0..=k {
            coeffs[d] += dd[k] * basis[d];
        }
        if k + 1 < NUM_COEFFS {
            let kf = F::from_usize(k);
            let mut next_b = [EF::ZERO; NUM_COEFFS];
            for d in 0..=k {
                next_b[d + 1] += basis[d];
                next_b[d] -= basis[d] * kf;
            }
            basis = next_b;
        }
    }
    coeffs
}

/// Witness for one proof's `n_max`-round Libra ZeroCheck.
#[derive(Clone, Debug)]
pub struct LibraZeroCheckWitness {
    pub proof_idx: usize,
    pub tidx_start: usize,
    pub lambda_g: EF,
    pub libra_g: EF,
    pub round_evals: Vec<[EF; S_DEG]>,
    pub rs: Vec<EF>,
    /// Multiplicity of each `r[round]` served on `ChallengeVecLookupBus` (`len == rs.len()`).
    pub r_lookups: Vec<usize>,
    pub f_at_r: EF,
}

pub fn generate_libra_zerocheck_trace(
    witnesses: &[LibraZeroCheckWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<EF>)> {
    let inv_fact = precompute_inv_fact(S_DEG);
    let mut rows: Vec<LibraZeroCheckCols<F>> = Vec::new();
    let mut g_targets = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        let n_max = w.rs.len();
        ensure!(
            n_max >= 1 && w.round_evals.len() == n_max && w.r_lookups.len() == n_max,
            "n_max mismatch"
        );
        ensure!(w.lambda_g != EF::ZERO, "degenerate lambda_g == 0");
        let mut cur_sum = w.lambda_g * w.libra_g;
        for round in 0..n_max {
            let evals = w.round_evals[round];
            let s0 = cur_sum - evals[0];
            let mut y = [EF::ZERO; NUM_COEFFS];
            y[0] = s0;
            y[1..].copy_from_slice(&evals);
            let coeffs = evals_0_to_7_to_monomials(&y);
            let r = w.rs[round];
            let mut r_pows = [EF::ZERO; S_DEG];
            r_pows[0] = r;
            for d in 1..S_DEG {
                r_pows[d] = r_pows[d - 1] * r;
            }
            let next_sum = interpolate_at_0_to_d(&y, r, &inv_fact);
            let is_last = round + 1 == n_max;
            let g_r_target = if is_last {
                (next_sum - w.f_at_r) * w.lambda_g.inverse()
            } else {
                EF::ZERO
            };
            if is_last {
                g_targets.push(g_r_target);
            }

            rows.push(LibraZeroCheckCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                round_idx: F::from_usize(round),
                is_first: F::from_bool(round == 0),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(round > 0),
                tidx: F::from_usize(w.tidx_start + round * (S_DEG + 1) * D_EF),
                tidx_start: F::from_usize(w.tidx_start),
                r_num_lookups: F::from_usize(w.r_lookups[round]),
                cur_sum: ef_to_array(cur_sum),
                next_sum: ef_to_array(next_sum),
                coeffs: coeffs.map(ef_to_array),
                evals: evals.map(ef_to_array),
                r_pows: r_pows.map(ef_to_array),
                lambda_g: ef_to_array(w.lambda_g),
                lambda_g_inv: ef_to_array(if round == 0 {
                    w.lambda_g.inverse()
                } else {
                    EF::ZERO
                }),
                libra_g: ef_to_array(w.libra_g),
                f_at_r: ef_to_array(if is_last { w.f_at_r } else { EF::ZERO }),
                g_r_target: ef_to_array(g_r_target),
            });
            cur_sum = next_sum;
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, LibraZeroCheckCols::default());
    let width = LibraZeroCheckCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.round_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.tidx,
            r.tidx_start,
            r.r_num_lookups,
        ]);
        flat.extend_from_slice(&r.cur_sum);
        flat.extend_from_slice(&r.next_sum);
        for c in r.coeffs {
            flat.extend_from_slice(&c);
        }
        for e in r.evals {
            flat.extend_from_slice(&e);
        }
        for rp in r.r_pows {
            flat.extend_from_slice(&rp);
        }
        flat.extend_from_slice(&r.lambda_g);
        flat.extend_from_slice(&r.lambda_g_inv);
        flat.extend_from_slice(&r.libra_g);
        flat.extend_from_slice(&r.f_at_r);
        flat.extend_from_slice(&r.g_r_target);
    }
    Ok((RowMajorMatrix::new(flat, width), g_targets))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef},
    };

    use super::*;

    #[test]
    fn test_libra_zerocheck_deg7_air_and_tamper() {
        let mut rng = os_rng().expect("os rng");
        let n_max = 16usize;
        let lambda_g = random_ef(&mut rng);
        let libra_g = random_ef(&mut rng);
        let round_evals: Vec<[EF; S_DEG]> = (0..n_max)
            .map(|_| core::array::from_fn(|_| random_ef(&mut rng)))
            .collect();
        let rs: Vec<EF> = (0..n_max).map(|_| random_ef(&mut rng)).collect();
        let f_at_r = random_ef(&mut rng);

        let (trace, targets) = generate_libra_zerocheck_trace(
            &[LibraZeroCheckWitness {
                proof_idx: 0,
                tidx_start: 64,
                lambda_g,
                libra_g,
                round_evals,
                rs,
                r_lookups: vec![1; n_max],
                f_at_r,
            }],
            32,
        )
        .expect("trace");
        assert_eq!(targets.len(), 1);

        let air = LibraZeroCheckAir {
            transcript_bus: TranscriptBus::new(0),
            challenge_bus: ChallengeVecLookupBus::new(1),
            end_bus: LibraZeroCheckEndBus::new(2),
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

        // Tamper with one observed evaluation s(5) on round 3 -> fails monomial consistency!
        let mut bad = trace.values.clone();
        let w = LibraZeroCheckCols::<u8>::width();
        let eval_off = 9 + (2 + NUM_COEFFS + 4) * D_EF;
        bad[3 * w + eval_off] += F::ONE;
        let vals = eval_row_base_raw(&air_vk, &[], &bad, &[], 3, 4, F::ZERO, F::ZERO, F::ONE);
        assert!(air_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));
    }
}
