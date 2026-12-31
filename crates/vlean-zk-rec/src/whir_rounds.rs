//! HVZK-WHIR round and masked sumcheck verifier AIRs (`ZkWhirSumcheckAir`, `ZkWhirRoundAir`).
//!
//! 100% parameter-independent of `(n_max, m_stack, log_final, num_whir_rounds, pow_bits)` so that
//! `Z1` and `Z` share an identical `AirVk` frame (`frame(Z1) == frame(Z)`).
//!
//! Directly consumes OpenVM's public `TranscriptBus`, `PowerCheckerBus`, `RightShiftBus`, and
//! serves `WhirAlphaBus` to OpenVM's public `WhirFoldingAir`. All constraints have degree <= 3.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::{
    bus::{TranscriptBus, TranscriptBusMessage},
    primitives::bus::{
        ExpBitsLenBus, ExpBitsLenMessage, PowerCheckerBus, PowerCheckerBusMessage, RightShiftBus,
        RightShiftMessage,
    },
};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::{
    params::interpolate_quadratic_at_012,
    transcript::{D_EF, EF, F},
};

use crate::{
    assert_ext_eq, ef_to_array,
    eq_eval::{ChallengeVecLookupBus, VEC_WHIR_ALPHA},
    ext_add, ext_mul, ext_scale, ext_sub,
};

/// Lookup bus serving WHIR folding challenges `(proof_idx, alpha_idx, alpha[4])` from
/// `ZkWhirSumcheckAir` to `ZkWhirFoldingAir`.
#[derive(Clone, Copy, Debug)]
pub struct ZkWhirAlphaBus(pub LookupBus);
impl ZkWhirAlphaBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Permutation bus carrying binary `k`-fold coset values inside `ZkWhirFoldingAir`:
/// `[proof_idx, whir_round, query_idx, height, coset_shift, coset_idx, coset_size, twiddle,
///   z_final, value[4], y_final[4]]`.
#[derive(Clone, Copy, Debug)]
pub struct ZkWhirFoldingBus(pub PermutationCheckBus);
impl ZkWhirFoldingBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Bus linking `ZkWhirSumcheckAir` -> `ZkWhirRoundAir` on the last step of each WHIR round.
///
/// Message: `[proof_idx, whir_round, tidx_start, tidx_end, pow_bits,
///            claim_in[4], mu_tilde_r[4], eps_r[4], eps_r_inv[4], claim_out[4]]`.
#[derive(Clone, Copy, Debug)]
pub struct WhirSumcheckEndBus(pub PermutationCheckBus);

impl WhirSumcheckEndBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Bus emitting every sampled folding challenge `(proof_idx, whir_round, step_idx, alpha[4])`
/// for downstream covector generation (`BaseCaseCovectorAir` / terminal source covector).
#[derive(Clone, Copy, Debug)]
pub struct WhirAlphaStreamBus(pub PermutationCheckBus);

impl WhirAlphaStreamBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZkWhirSumcheckCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub whir_round: T,
    pub step_idx: T,
    pub is_first: T,
    pub is_last: T,
    /// `is_valid * (1 - is_first)`
    pub is_cont: T,

    /// Transcript offset at start of this step, and carried start offset for the round.
    pub tidx: T,
    pub tidx_start: T,
    /// Folding PoW difficulty (`0` disables PoW, `> 0` checks low `pow_bits` of `pow_sample` == 0).
    pub pow_bits: T,
    /// Boolean `1` iff `pow_bits > 0`.
    pub has_pow: T,
    /// Witness observed on transcript when `has_pow == 1` (must be `0` when `has_pow == 0`).
    pub pow_witness: T,
    /// Sampled field element after observing `pow_witness` (when `has_pow == 1`).
    pub pow_sample: T,
    /// `pow_sample >> pow_bits` (checked via `RightShiftBus` -> `ExpBitsLenAir` canonicality).
    pub pow_hi: T,
    /// `2^{pow_bits}` (checked via `PowerCheckerBus`).
    pub pow2_bits: T,
    /// Number of `WhirAlphaBus` lookups served by this row (`WhirFoldingAir` rows for this step).
    pub alpha_lookups: T,
    /// Number of `ChallengeVecLookupBus` (`VEC_WHIR_ALPHA`) lookups served by this row (`EqPolyAir`).
    pub vec_alpha_lookups: T,

    pub cur_sum: [T; D_EF],
    pub next_sum: [T; D_EF],
    /// Monomial quadratic coeffs `c0, c1, c2` of `s(X) = c0 + c1*X + c2*X^2`.
    pub c0: [T; D_EF],
    pub c1: [T; D_EF],
    pub c2: [T; D_EF],
    pub s1: [T; D_EF],
    pub s2: [T; D_EF],
    pub alpha: [T; D_EF],
    pub alpha_sq: [T; D_EF],

    /// Masked round endpoints (`eps_r != 0`, `claim_out = eps_r_inv * next_sum` on `is_last`).
    pub claim_in: [T; D_EF],
    pub mu_tilde_r: [T; D_EF],
    pub eps_r: [T; D_EF],
    pub eps_r_inv: [T; D_EF],
    pub claim_out: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct ZkWhirSumcheckAir {
    pub transcript_bus: TranscriptBus,
    pub pow_bus: PowerCheckerBus,
    pub exp_bits_len_bus: ExpBitsLenBus,
    pub right_shift_bus: RightShiftBus,
    pub alpha_bus: ZkWhirAlphaBus,
    pub challenge_bus: ChallengeVecLookupBus,
    pub alpha_stream_bus: WhirAlphaStreamBus,
    pub end_bus: WhirSumcheckEndBus,
    pub k_whir: usize,
}

impl BaseAir<F> for ZkWhirSumcheckAir {
    fn width(&self) -> usize {
        ZkWhirSumcheckCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkWhirSumcheckAir {}
impl PartitionedBaseAir<F> for ZkWhirSumcheckAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkWhirSumcheckAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZkWhirSumcheckCols<AB::Var> = (*loc).borrow();
            let nr: &ZkWhirSumcheckCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont, l.has_pow] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.has_pow).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.step_idx);
        builder.when(l.is_first).assert_eq(l.tidx, l.tidx_start);
        builder
            .when(l.is_last)
            .assert_eq(l.step_idx, AB::Expr::from_usize(self.k_whir - 1));

        // PoW gating: if has_pow == 0, pow_bits == 0 and pow_witness == 0;
        // if has_pow == 1, pow_sample == pow_hi * pow2_bits (low pow_bits are 0).
        let no_pow = l.is_valid - l.has_pow;
        builder.when(no_pow.clone()).assert_zero(l.pow_bits);
        builder.when(no_pow).assert_zero(l.pow_witness);
        builder
            .when(l.has_pow)
            .assert_eq(l.pow_sample, l.pow_hi * l.pow2_bits);

        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        // Non-zero eps_r check + initial masked sum on step 0 (degree 3)
        let eps_prod = ext_mul(l.eps_r.map(Into::into), l.eps_r_inv.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_first), eps_prod, one_ef);
        let init_sum = ext_add(
            ext_mul(l.eps_r.map(Into::into), l.claim_in.map(Into::into)),
            l.mu_tilde_r.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.cur_sum.map(Into::into),
            init_sum,
        );

        // Quadratic sumcheck step (degree <= 3)
        let c0 = l.c0.map(Into::into);
        let c1 = l.c1.map(Into::into);
        let c2 = l.c2.map(Into::into);
        let s1_expr = ext_add(ext_add(c0.clone(), c1.clone()), c2.clone());
        let s0_plus_s1 = ext_add(c0.clone(), s1_expr.clone());
        let s2_expr = ext_add(
            c0.clone(),
            ext_add(
                ext_scale(c1.clone(), AB::Expr::TWO),
                ext_scale(c2.clone(), AB::Expr::from_u32(4)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            s0_plus_s1,
            l.cur_sum.map(Into::into),
        );
        assert_ext_eq(&mut builder.when(l.is_valid), s1_expr, l.s1.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_valid), s2_expr, l.s2.map(Into::into));

        let alpha_sq_expr = ext_mul(l.alpha.map(Into::into), l.alpha.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.alpha_sq.map(Into::into),
            alpha_sq_expr,
        );
        let next_expr = ext_add(
            c0,
            ext_add(
                ext_mul(c1, l.alpha.map(Into::into)),
                ext_mul(c2, l.alpha_sq.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.next_sum.map(Into::into),
            next_expr,
        );

        // Final step of WHIR round: claim_out == eps_r_inv * next_sum
        let claim_out_expr = ext_mul(l.eps_r_inv.map(Into::into), l.next_sum.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_last),
            l.claim_out.map(Into::into),
            claim_out_expr,
        );

        // Next tidx after this step: 8 observes (s1, s2) + 2*has_pow (PoW) + 4 samples (alpha)
        let tidx_after: AB::Expr =
            l.tidx + AB::Expr::from_u32(12) + AB::Expr::TWO * l.has_pow.into();

        // Transitions across the k_whir steps of one WHIR round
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
            .assert_eq(n.whir_round, l.whir_round);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.step_idx, l.step_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.tidx, tidx_after.clone());
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.tidx_start, l.tidx_start);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.pow_bits, l.pow_bits);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.has_pow, l.has_pow);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.cur_sum.map(Into::into),
            l.next_sum.map(Into::into),
        );
        for (na, la) in [
            (n.claim_in, l.claim_in),
            (n.mu_tilde_r, l.mu_tilde_r),
            (n.eps_r, l.eps_r),
            (n.eps_r_inv, l.eps_r_inv),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(n.is_cont),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // Transcript consumption: s1 (4 observes), s2 (4 observes), optional PoW (1 obs + 1 smp), alpha (4 samples)
        for i in 0..D_EF {
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(i),
                    value: l.s1[i].into(),
                    is_sample: AB::Expr::ZERO,
                },
                l.is_valid,
            );
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(4 + i),
                    value: l.s2[i].into(),
                    is_sample: AB::Expr::ZERO,
                },
                l.is_valid,
            );
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(8 + i) + AB::Expr::TWO * l.has_pow.into(),
                    value: l.alpha[i].into(),
                    is_sample: AB::Expr::ONE,
                },
                l.is_valid,
            );
        }
        self.transcript_bus.receive(
            builder,
            l.proof_idx,
            TranscriptBusMessage {
                tidx: l.tidx + AB::Expr::from_u32(8),
                value: l.pow_witness.into(),
                is_sample: AB::Expr::ZERO,
            },
            l.has_pow,
        );
        self.transcript_bus.receive(
            builder,
            l.proof_idx,
            TranscriptBusMessage {
                tidx: l.tidx + AB::Expr::from_u32(9),
                value: l.pow_sample.into(),
                is_sample: AB::Expr::ONE,
            },
            l.has_pow,
        );
        self.pow_bus.lookup_key(
            builder,
            PowerCheckerBusMessage {
                log: l.pow_bits.into(),
                exp: l.pow2_bits.into(),
            },
            l.has_pow,
        );
        self.right_shift_bus.lookup_key(
            builder,
            RightShiftMessage {
                input: l.pow_sample.into(),
                shift_bits: l.pow_bits.into(),
                result: l.pow_hi.into(),
            },
            l.has_pow,
        );
        self.exp_bits_len_bus.lookup_key(
            builder,
            ExpBitsLenMessage {
                base: AB::Expr::ONE,
                bit_src: l.pow_sample.into(),
                num_bits: AB::Expr::ZERO,
                result: AB::Expr::ONE,
            },
            l.has_pow,
        );

        builder
            .when(AB::Expr::ONE - l.is_valid)
            .assert_zero(l.vec_alpha_lookups);

        // Provide alpha to ZkWhirFoldingAir on ZkWhirAlphaBus
        let alpha_idx = l.whir_round * AB::Expr::from_usize(self.k_whir) + l.step_idx.into();
        let mut ab_msg = Vec::with_capacity(2 + D_EF);
        ab_msg.push(l.proof_idx.into());
        ab_msg.push(alpha_idx.clone());
        ab_msg.extend(l.alpha.map(Into::into));
        self.alpha_bus
            .0
            .add_key_with_lookups(builder, ab_msg, l.alpha_lookups);

        // Provide alpha on shared ChallengeVecLookupBus (`VEC_WHIR_ALPHA`)
        let mut cm = Vec::with_capacity(3 + D_EF);
        cm.push(l.proof_idx.into());
        cm.push(AB::Expr::from_usize(VEC_WHIR_ALPHA));
        cm.push(alpha_idx);
        cm.extend(l.alpha.map(Into::into));
        self.challenge_bus
            .0
            .add_key_with_lookups(builder, cm, l.vec_alpha_lookups);

        // Emit alpha stream record for covector generation
        let mut am = Vec::with_capacity(3 + D_EF);
        am.push(l.proof_idx.into());
        am.push(l.whir_round.into());
        am.push(l.step_idx.into());
        am.extend(l.alpha.map(Into::into));
        self.alpha_stream_bus.0.send(builder, am, l.is_valid);

        // Emit end-of-round record onto WhirSumcheckEndBus
        let mut em = Vec::with_capacity(5 + 5 * D_EF);
        em.push(l.proof_idx.into());
        em.push(l.whir_round.into());
        em.push(l.tidx_start.into());
        em.push(tidx_after);
        em.push(l.pow_bits.into());
        em.extend(l.claim_in.map(Into::into));
        em.extend(l.mu_tilde_r.map(Into::into));
        em.extend(l.eps_r.map(Into::into));
        em.extend(l.eps_r_inv.map(Into::into));
        em.extend(l.claim_out.map(Into::into));
        self.end_bus.0.send(builder, em, l.is_last);
    }
}

/// Witness for one WHIR round's `k_whir`-step masked sumcheck.
#[derive(Clone, Debug)]
pub struct WhirSumcheckRoundWitness {
    pub proof_idx: usize,
    pub whir_round: usize,
    pub tidx_start: usize,
    pub pow_bits: usize,
    pub claim_in: EF,
    pub mu_tilde_r: EF,
    pub eps_r: EF,
    /// Per step: `(s1, s2, pow_witness, pow_sample, alpha, alpha_lookups, vec_alpha_lookups)`.
    pub steps: Vec<(EF, EF, F, F, EF, usize, usize)>,
}

/// Generate padded power-of-two trace for `ZkWhirSumcheckAir`, returning `(matrix, claim_outs)`.
pub fn generate_whir_sumcheck_trace(
    witnesses: &[WhirSumcheckRoundWitness],
    k_whir: usize,
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<EF>)> {
    let two_inv = EF::from(F::TWO.inverse());
    let mut rows: Vec<ZkWhirSumcheckCols<F>> = Vec::new();
    let mut claim_outs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        ensure!(
            w.steps.len() == k_whir,
            "WHIR round {} step count {} != k_whir {k_whir}",
            w.whir_round,
            w.steps.len()
        );
        ensure!(w.eps_r != EF::ZERO, "degenerate WHIR eps_r == 0");
        let eps_inv = w.eps_r.inverse();
        let has_pow = w.pow_bits > 0;
        let pow2_bits = if has_pow {
            F::from_u64(1u64 << w.pow_bits)
        } else {
            F::ZERO
        };

        let mut cur_sum = w.eps_r * w.claim_in + w.mu_tilde_r;
        let mut tidx = w.tidx_start;

        for (si, &(s1, s2, pow_witness, pow_sample, alpha, alpha_lookups, vec_alpha_lookups)) in
            w.steps.iter().enumerate()
        {
            let is_first = si == 0;
            let is_last = si + 1 == k_whir;
            let s0 = cur_sum - s1;
            let c0 = s0;
            let c2 = (s2 - s1 - s1 + s0) * two_inv;
            let c1 = s1 - s0 - c2;
            let alpha_sq = alpha * alpha;
            let next_sum = c0 + c1 * alpha + c2 * alpha_sq;
            debug_assert_eq!(next_sum, interpolate_quadratic_at_012(&[s0, s1, s2], alpha));

            let pow_hi = if has_pow {
                let raw = pow_sample.as_canonical_u32();
                ensure!(
                    (raw & ((1u32 << w.pow_bits) - 1)) == 0,
                    "invalid WHIR folding PoW sample"
                );
                F::from_u32(raw >> w.pow_bits)
            } else {
                ensure!(pow_witness == F::ZERO, "non-zero PoW witness at pow_bits=0");
                F::ZERO
            };

            let claim_out = if is_last {
                eps_inv * next_sum
            } else {
                EF::ZERO
            };

            rows.push(ZkWhirSumcheckCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                whir_round: F::from_usize(w.whir_round),
                step_idx: F::from_usize(si),
                is_first: F::from_bool(is_first),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(!is_first),
                tidx: F::from_usize(tidx),
                tidx_start: F::from_usize(w.tidx_start),
                pow_bits: F::from_usize(w.pow_bits),
                has_pow: F::from_bool(has_pow),
                pow_witness,
                pow_sample: if has_pow { pow_sample } else { F::ZERO },
                pow_hi,
                pow2_bits,
                alpha_lookups: F::from_usize(alpha_lookups),
                vec_alpha_lookups: F::from_usize(vec_alpha_lookups),
                cur_sum: ef_to_array(cur_sum),
                next_sum: ef_to_array(next_sum),
                c0: ef_to_array(c0),
                c1: ef_to_array(c1),
                c2: ef_to_array(c2),
                s1: ef_to_array(s1),
                s2: ef_to_array(s2),
                alpha: ef_to_array(alpha),
                alpha_sq: ef_to_array(alpha_sq),
                claim_in: ef_to_array(w.claim_in),
                mu_tilde_r: ef_to_array(w.mu_tilde_r),
                eps_r: ef_to_array(w.eps_r),
                eps_r_inv: ef_to_array(eps_inv),
                claim_out: ef_to_array(claim_out),
            });

            cur_sum = next_sum;
            tidx += 12 + 2 * usize::from(has_pow);
            if is_last {
                claim_outs.push(claim_out);
            }
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, ZkWhirSumcheckCols::default());
    let width = ZkWhirSumcheckCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.whir_round,
            r.step_idx,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.tidx,
            r.tidx_start,
            r.pow_bits,
            r.has_pow,
            r.pow_witness,
            r.pow_sample,
            r.pow_hi,
            r.pow2_bits,
            r.alpha_lookups,
            r.vec_alpha_lookups,
        ]);
        for arr in [
            r.cur_sum,
            r.next_sum,
            r.c0,
            r.c1,
            r.c2,
            r.s1,
            r.s2,
            r.alpha,
            r.alpha_sq,
            r.claim_in,
            r.mu_tilde_r,
            r.eps_r,
            r.eps_r_inv,
            r.claim_out,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), claim_outs))
}

/// Clean standalone `binary_k_fold` AIR matching `vlean_zk_verify::params::binary_k_fold`
/// and OpenVM's `WhirFoldingCols` layout bit-for-bit, with degree <= 3.
#[derive(Clone, Debug)]
pub struct ZkWhirFoldingAir {
    pub alpha_bus: ZkWhirAlphaBus,
    pub folding_bus: ZkWhirFoldingBus,
    pub k: usize,
}

impl BaseAir<F> for ZkWhirFoldingAir {
    fn width(&self) -> usize {
        openvm_recursion_circuit::whir::folding::WhirFoldingCols::<F>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkWhirFoldingAir {}
impl PartitionedBaseAir<F> for ZkWhirFoldingAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkWhirFoldingAir {
    fn eval(&self, builder: &mut AB) {
        let l = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let lr: &openvm_recursion_circuit::whir::folding::WhirFoldingCols<AB::Var> =
                (*loc).borrow();
            openvm_recursion_circuit::whir::folding::WhirFoldingCols {
                is_valid: lr.is_valid,
                proof_idx: lr.proof_idx,
                whir_round: lr.whir_round,
                query_idx: lr.query_idx,
                is_root: lr.is_root,
                coset_shift: lr.coset_shift,
                coset_idx: lr.coset_idx,
                height: lr.height,
                twiddle: lr.twiddle,
                coset_size: lr.coset_size,
                z_final: lr.z_final,
                value: lr.value,
                left_value: lr.left_value,
                right_value: lr.right_value,
                y_final: lr.y_final,
                alpha: lr.alpha,
            }
        };

        builder.assert_bool(l.is_valid);
        builder.assert_bool(l.is_root);
        builder.when(l.is_root).assert_one(l.is_valid);
        builder.when(l.is_root).assert_one(l.twiddle);
        builder.when(l.is_root).assert_zero(l.coset_idx);
        builder
            .when(l.is_root)
            .assert_eq(l.height, AB::Expr::from_usize(self.k));
        builder
            .when(l.is_root)
            .assert_eq(l.z_final, l.coset_shift * l.coset_shift);
        assert_ext_eq(
            &mut builder.when(l.is_root),
            l.value.map(Into::into),
            l.y_final.map(Into::into),
        );

        // (value - left_value) * (2 * twiddle * coset_shift) == (alpha - twiddle * coset_shift) * (left_value - right_value)
        // Degree 3 unconditionally (vanishes on padding rows where value = left = right = twiddle = coset_shift = 0)!
        let x: AB::Expr = l.twiddle * l.coset_shift;
        let x_ef = [x.clone(), AB::Expr::ZERO, AB::Expr::ZERO, AB::Expr::ZERO];
        let lhs = ext_scale(
            ext_sub(l.value.map(Into::into), l.left_value.map(Into::into)),
            x * AB::Expr::TWO,
        );
        let rhs = ext_mul(
            ext_sub(l.alpha.map(Into::into), x_ef),
            ext_sub(l.left_value.map(Into::into), l.right_value.map(Into::into)),
        );
        assert_ext_eq(builder, lhs, rhs);

        let mut am = Vec::with_capacity(2 + D_EF);
        am.push(l.proof_idx.into());
        am.push(l.whir_round * AB::Expr::from_usize(self.k) + l.height - AB::Expr::ONE);
        am.extend(l.alpha.map(Into::into));
        self.alpha_bus.0.lookup_key(builder, am, l.is_valid);

        let make_msg = |height: AB::Expr,
                        shift: AB::Expr,
                        c_size: AB::Expr,
                        c_idx: AB::Expr,
                        tw: AB::Expr,
                        val: [AB::Expr; D_EF]| {
            let mut m = Vec::with_capacity(9 + 2 * D_EF);
            m.push(l.proof_idx.into());
            m.push(l.whir_round.into());
            m.push(l.query_idx.into());
            m.push(height);
            m.push(shift);
            m.push(c_idx);
            m.push(c_size);
            m.push(tw);
            m.push(l.z_final.into());
            m.extend(val);
            m.extend(l.y_final.map(Into::into));
            m
        };

        self.folding_bus.0.receive(
            builder,
            make_msg(
                l.height - AB::Expr::ONE,
                l.coset_shift.into(),
                AB::Expr::TWO * l.coset_size,
                l.coset_idx.into(),
                l.twiddle.into(),
                l.left_value.map(Into::into),
            ),
            l.is_valid,
        );
        self.folding_bus.0.receive(
            builder,
            make_msg(
                l.height - AB::Expr::ONE,
                l.coset_shift.into(),
                AB::Expr::TWO * l.coset_size,
                l.coset_idx + l.coset_size,
                -l.twiddle.into(),
                l.right_value.map(Into::into),
            ),
            l.is_valid,
        );
        self.folding_bus.0.send(
            builder,
            make_msg(
                l.height.into(),
                l.coset_shift * l.coset_shift,
                l.coset_size.into(),
                l.coset_idx.into(),
                l.twiddle * l.twiddle,
                l.value.map(Into::into),
            ),
            l.is_valid - l.is_root,
        );
    }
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

    use super::*;

    #[test]
    fn test_zk_whir_sumcheck_air_with_and_without_pow() {
        let mut rng = os_rng().expect("os rng");
        let k_whir = 4usize;

        let mut make_round = |proof_idx: usize, whir_round: usize, pow_bits: usize| {
            let claim_in = random_ef(&mut rng);
            let mu_tilde_r = random_ef(&mut rng);
            let eps_r = random_ef(&mut rng);
            let mut cur = eps_r * claim_in + mu_tilde_r;
            let mut steps = Vec::with_capacity(k_whir);
            for _ in 0..k_whir {
                let s1 = random_ef(&mut rng);
                let s2 = random_ef(&mut rng);
                let alpha = random_ef(&mut rng);
                let s0 = cur - s1;
                cur = interpolate_quadratic_at_012(&[s0, s1, s2], alpha);
                let (pw, ps) = if pow_bits > 0 {
                    let hi = random_f(&mut rng).as_canonical_u32() >> pow_bits;
                    (random_f(&mut rng), F::from_u32(hi << pow_bits))
                } else {
                    (F::ZERO, F::ZERO)
                };
                steps.push((s1, s2, pw, ps, alpha, 15, 1));
            }
            let expected_out = eps_r.inverse() * cur;
            (
                WhirSumcheckRoundWitness {
                    proof_idx,
                    whir_round,
                    tidx_start: 100,
                    pow_bits,
                    claim_in,
                    mu_tilde_r,
                    eps_r,
                    steps,
                },
                expected_out,
            )
        };

        let (w0, out0) = make_round(0, 0, 10);
        let (w1, out1) = make_round(1, 2, 0);
        let (trace, outs) = generate_whir_sumcheck_trace(&[w0, w1], k_whir, 16).expect("trace");
        assert_eq!(outs, vec![out0, out1]);

        let air = ZkWhirSumcheckAir {
            transcript_bus: TranscriptBus::new(0),
            pow_bus: PowerCheckerBus::new(1),
            exp_bits_len_bus: ExpBitsLenBus::new(7),
            right_shift_bus: RightShiftBus::new(2),
            alpha_bus: ZkWhirAlphaBus::new(3),
            challenge_bus: ChallengeVecLookupBus::new(6),
            alpha_stream_bus: WhirAlphaStreamBus::new(4),
            end_bus: WhirSumcheckEndBus::new(5),
            k_whir,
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

        // Negative test: bad PoW sample (non-zero low bit) on row 0 fails constraint!
        let mut bad = trace.values.clone();
        bad[12] += F::ONE; // pow_sample on row 0
        let vals = eval_row_base_raw(&air_vk, &[], &bad, &[], 0, 1, F::ONE, F::ZERO, F::ONE);
        assert!(air_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));
    }
}
