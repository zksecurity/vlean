//! Phase 3 ZK-SWIRL verifier AIR (`ZkStackingQAir`):
//!
//! Streams every stacked slice across `(main_layout, pre_layout, fr_layout)` in contiguous
//! `(commit_idx, slice_col)` order directly from AIR 3's cached `ScheduleSliceBus`, combines:
//! - `eq_hi = eq(u[n..m_stack], bits(slice_row >> n))` (`EqPolyAir`, or `1` when `n == m_stack`),
//! - `(eq_lo, rot_lo) = eval_eq_rot_cube(u[..n], rs[..n])` (`EqPolyAir`),
//! - `wrap_delta = eq_idx(u[..n], h_eff) - eq_idx(u[..n], 0)` (`EqWrapBaseAir`),
//!
//! accumulates `q_coeffs[commit_idx][slice_col]`, consumes each `stacking_openings[commit_idx][slice_col]`
//! directly from `TranscriptAir` (`TranscriptBus`), and outputs BOTH `qw_at_u` (for
//! `StackingMaskedSumcheckAir`) and `whir_claim = sum mu^k * opening_k` (for `ZkWhirRoundAir`).
//!
//! 100% parameter-independent of child VK dimensions (`frame(Z1) == frame(Z)`), degree <= 3.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::bus::{TranscriptBus, TranscriptBusMessage};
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
    assert_ext_eq, ef_to_array,
    eq_eval::{EqPolyLookupBus, VEC_R, VEC_U},
    ext_add, ext_mul,
    schedule_dag::ScheduleSliceBus,
    stacking_wrap::EqWrapDeltaBus,
};

pub const EQ_TAG_STACK_HI: usize = 1;
pub const EQ_TAG_STACK_LO_ROT: usize = 2;

/// Bus emitting completed `(proof_idx, tidx_open_start, total_slices, total_cols,
/// lambda_stack[4], gamma_wrap[4], lambda_wrap[4], mu[4], mu_pow_pre[4], mu_pow_fr[4],
/// qw_at_u[4], whir_claim[4])`.
#[derive(Clone, Copy, Debug)]
pub struct StackingQOutputBus(pub PermutationCheckBus);
impl StackingQOutputBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZkStackingQCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub commit_idx: T,
    pub global_t_idx: T,
    pub sidx: T,
    pub col_in_air: T,
    pub slice_col: T,
    pub slice_row: T,
    pub slice_log_h: T,
    pub need_rot: T,
    pub h_eff: T,
    pub wrap_idx: T,
    /// `1` iff `(commit_idx == 0 || commit_idx == 1) && need_rot == 1`
    pub use_rot: T,
    /// `1` iff `commit_idx == 0 && need_rot == 1`
    pub use_wrap: T,
    /// `1` iff `slice_log_h < m_stack` (needs `EqHiLookupBus`, else `eq_hi == 1`)
    pub has_hi_bits: T,
    pub m_stack: T,

    pub is_first_in_proof: T,
    pub is_last_in_proof: T,
    pub is_first_in_col: T,
    pub is_last_in_col: T,
    pub is_cont_proof: T,
    pub is_cont_col: T,
    /// `1` on the exact last row of `commit_idx == 0` (resp. `commit_idx == 1`), latching
    /// `mu_pow_pre = mu^{main_w}` and `mu_pow_fr = mu^{main_w + pre_w}` for round-0 WHIR batching.
    pub is_commit0_end: T,
    pub is_commit1_end: T,
    /// Sequential stacked-column index `0 .. total_cols - 1` and transcript offset for `stacking_openings`.
    pub global_col_idx: T,
    pub tidx_open_start: T,

    pub lambda_stack: [T; D_EF],
    pub lambda_sq: [T; D_EF],
    pub lam_sq_pow: [T; D_EF],
    pub next_lam_sq_pow: [T; D_EF],

    pub gamma_wrap: [T; D_EF],
    pub lambda_wrap: [T; D_EF],
    pub wrap_pow: [T; D_EF],
    pub next_wrap_pow: [T; D_EF],

    pub eq_hi: [T; D_EF],
    pub eq_hi_rot_unused: [T; D_EF],
    pub eq_lo: [T; D_EF],
    pub rot_lo: [T; D_EF],
    pub wrap_delta: [T; D_EF],

    /// Intermediate degree-2 terms:
    /// `rot_scaled = use_rot * (lambda_stack * rot_lo)` via `lam_rot = lambda_stack * rot_lo`
    pub lam_rot: [T; D_EF],
    /// `base_w = lam_sq_pow * (eq_lo + use_rot * lam_rot)`
    pub base_w: [T; D_EF],
    /// `wrap_w = wrap_pow * wrap_delta` (gated by `use_wrap`)
    pub wrap_w: [T; D_EF],
    /// `total_w = base_w + use_wrap * wrap_w`
    pub total_w: [T; D_EF],

    pub prev_q_col: [T; D_EF],
    pub q_col_acc: [T; D_EF],

    /// Opened stacked column value from `TranscriptBus` (on `is_last_in_col`).
    pub opening_val: [T; D_EF],
    pub mu: [T; D_EF],
    pub mu_pow: [T; D_EF],
    pub next_mu_pow: [T; D_EF],
    pub mu_pow_pre: [T; D_EF],
    pub mu_pow_fr: [T; D_EF],
    pub prev_qw_at_u: [T; D_EF],
    pub qw_at_u_acc: [T; D_EF],
    pub prev_whir_claim: [T; D_EF],
    pub whir_claim_acc: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct ZkStackingQAir {
    pub slice_sched_bus: ScheduleSliceBus,
    pub eq_lookup_bus: EqPolyLookupBus,
    pub wrap_delta_bus: EqWrapDeltaBus,
    pub transcript_bus: TranscriptBus,
    pub output_bus: StackingQOutputBus,
}

impl BaseAir<F> for ZkStackingQAir {
    fn width(&self) -> usize {
        ZkStackingQCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkStackingQAir {}
impl PartitionedBaseAir<F> for ZkStackingQAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkStackingQAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZkStackingQCols<AB::Var> = (*loc).borrow();
            let nr: &ZkStackingQCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.need_rot,
            l.use_rot,
            l.use_wrap,
            l.has_hi_bits,
            l.is_first_in_proof,
            l.is_last_in_proof,
            l.is_first_in_col,
            l.is_last_in_col,
            l.is_cont_proof,
            l.is_cont_col,
            l.is_commit0_end,
            l.is_commit1_end,
        ] {
            builder.assert_bool(bit);
        }
        builder.when(l.is_commit0_end).assert_one(l.is_last_in_col);
        builder.when(l.is_commit0_end).assert_zero(l.commit_idx);
        builder.when(l.is_commit1_end).assert_one(l.is_last_in_col);
        builder.when(l.is_commit1_end).assert_one(l.commit_idx);
        builder.when(l.is_first_in_proof).assert_zero(l.commit_idx);
        builder
            .when(l.is_last_in_proof)
            .assert_eq(l.commit_idx, AB::Expr::TWO);
        builder
            .when(l.is_last_in_proof)
            .assert_zero(l.is_commit0_end);
        builder
            .when(l.is_last_in_proof)
            .assert_zero(l.is_commit1_end);
        assert_ext_eq(
            &mut builder.when(l.is_commit0_end),
            l.mu_pow_pre.map(Into::into),
            l.next_mu_pow.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.is_commit1_end),
            l.mu_pow_fr.map(Into::into),
            l.next_mu_pow.map(Into::into),
        );
        builder.assert_eq(
            l.is_cont_proof,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_proof),
        );
        builder.assert_eq(
            l.is_cont_col,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_col),
        );
        builder.when_first_row().assert_zero(l.is_cont_proof);
        builder.when_first_row().assert_zero(l.is_cont_col);

        builder.when(l.is_first_in_proof).assert_one(l.is_valid);
        builder.when(l.is_last_in_proof).assert_one(l.is_valid);
        builder.when(l.is_first_in_col).assert_one(l.is_valid);
        builder.when(l.is_last_in_col).assert_one(l.is_valid);
        builder
            .when(l.is_first_in_proof)
            .assert_one(l.is_first_in_col);
        builder
            .when(l.is_last_in_proof)
            .assert_one(l.is_last_in_col);
        builder
            .when(l.is_first_in_proof)
            .assert_zero(l.global_t_idx);
        builder
            .when(l.is_first_in_proof)
            .assert_zero(l.global_col_idx);
        builder.when(l.is_first_in_proof).assert_zero(l.wrap_idx);

        // Enforce use_rot and use_wrap exact definitions against commit_idx in {0, 1, 2} (all <= degree 3!):
        // - need_rot, use_rot, use_wrap, has_hi_bits all require is_valid == 1 (so vanish on padding rows).
        // - commit_idx == 2 -> use_rot = 0, use_wrap = 0
        // - commit_idx == 1 -> use_rot = need_rot, use_wrap = 0
        // - commit_idx == 0 -> use_rot = need_rot, use_wrap = need_rot
        builder.when(l.need_rot).assert_one(l.is_valid);
        builder.when(l.use_rot).assert_one(l.is_valid);
        builder.when(l.use_wrap).assert_one(l.is_valid);
        builder.when(l.has_hi_bits).assert_one(l.is_valid);

        // Unconditional degree-3 / degree-2 checks (vanish automatically on padding rows since flags == 0):
        builder.assert_zero(l.commit_idx * (l.commit_idx - AB::Expr::ONE) * l.use_rot);
        builder
            .when(l.is_valid)
            .assert_zero((l.use_rot - l.need_rot) * (l.commit_idx - AB::Expr::TWO));
        builder.assert_zero(l.commit_idx * l.use_wrap);
        builder.assert_zero(
            (l.commit_idx - AB::Expr::ONE)
                * (l.commit_idx - AB::Expr::TWO)
                * (l.use_wrap - l.need_rot),
        );

        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        let zero_ef = [
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];

        // When has_hi_bits == 0, slice_log_h == m_stack and eq_hi == 1
        builder
            .when(l.is_valid - l.has_hi_bits)
            .assert_eq(l.slice_log_h, l.m_stack);
        assert_ext_eq(
            &mut builder.when(l.is_valid - l.has_hi_bits),
            l.eq_hi.map(Into::into),
            one_ef.clone(),
        );

        // Proof start inits
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.lam_sq_pow.map(Into::into),
            one_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.wrap_pow.map(Into::into),
            l.gamma_wrap.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.mu_pow.map(Into::into),
            one_ef,
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.prev_qw_at_u.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.prev_whir_claim.map(Into::into),
            zero_ef.clone(),
        );

        // Column start init: prev_q_col == 0
        assert_ext_eq(
            &mut builder.when(l.is_first_in_col),
            l.prev_q_col.map(Into::into),
            zero_ef,
        );

        // Powers & slice weight arithmetic (all <= degree 3!)
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.lambda_sq.map(Into::into),
            ext_mul(
                l.lambda_stack.map(Into::into),
                l.lambda_stack.map(Into::into),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.next_lam_sq_pow.map(Into::into),
            ext_mul(l.lam_sq_pow.map(Into::into), l.lambda_sq.map(Into::into)),
        );
        // next_wrap_pow = use_wrap ? wrap_pow * lambda_wrap : wrap_pow
        assert_ext_eq(
            &mut builder.when(l.use_wrap),
            l.next_wrap_pow.map(Into::into),
            ext_mul(l.wrap_pow.map(Into::into), l.lambda_wrap.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid - l.use_wrap),
            l.next_wrap_pow.map(Into::into),
            l.wrap_pow.map(Into::into),
        );

        // Slice weight:
        //   lam_rot = lambda_stack * rot_lo (deg 2)
        //   base_w = lam_sq_pow * (eq_lo + use_rot * lam_rot) -> wait: use_rot * lam_rot is deg 2, times lam_sq_pow is deg 3!
        //   Wait: gated by is_valid would be deg 4! So enforce `lam_rot == use_rot * (lambda_stack * rot_lo)`?
        //   Even cleaner: `when(use_rot): lam_rot == lambda_stack * rot_lo` (deg 3), `when(1 - use_rot): lam_rot == 0` (deg 2),
        //   then `base_w == lam_sq_pow * (eq_lo + lam_rot)` (deg 2, with `when(is_valid)` -> deg 3!!).
        assert_ext_eq(
            &mut builder.when(l.use_rot),
            l.lam_rot.map(Into::into),
            ext_mul(l.lambda_stack.map(Into::into), l.rot_lo.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(AB::Expr::ONE - l.use_rot),
            l.lam_rot.map(Into::into),
            [
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
            ],
        );
        let eq_plus_rot = ext_add(l.eq_lo.map(Into::into), l.lam_rot.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.base_w.map(Into::into),
            ext_mul(l.lam_sq_pow.map(Into::into), eq_plus_rot),
        );

        assert_ext_eq(
            &mut builder.when(l.use_wrap),
            l.wrap_w.map(Into::into),
            ext_mul(l.wrap_pow.map(Into::into), l.wrap_delta.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(AB::Expr::ONE - l.use_wrap),
            l.wrap_w.map(Into::into),
            [
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
            ],
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.total_w.map(Into::into),
            ext_add(l.base_w.map(Into::into), l.wrap_w.map(Into::into)),
        );

        // q_col_acc = prev_q_col + eq_hi * total_w (deg 3 with is_valid)
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.q_col_acc.map(Into::into),
            ext_add(
                l.prev_q_col.map(Into::into),
                ext_mul(l.eq_hi.map(Into::into), l.total_w.map(Into::into)),
            ),
        );

        // Column end: fold qw_at_u & whir_claim with transcript-observed opening_val
        assert_ext_eq(
            &mut builder.when(l.is_last_in_col),
            l.qw_at_u_acc.map(Into::into),
            ext_add(
                l.prev_qw_at_u.map(Into::into),
                ext_mul(l.q_col_acc.map(Into::into), l.opening_val.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_last_in_col),
            l.whir_claim_acc.map(Into::into),
            ext_add(
                l.prev_whir_claim.map(Into::into),
                ext_mul(l.mu_pow.map(Into::into), l.opening_val.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_last_in_col),
            l.next_mu_pow.map(Into::into),
            ext_mul(l.mu_pow.map(Into::into), l.mu.map(Into::into)),
        );

        let mid_col = l.is_valid - l.is_last_in_col;
        assert_ext_eq(
            &mut builder.when(mid_col.clone()),
            l.qw_at_u_acc.map(Into::into),
            l.prev_qw_at_u.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(mid_col.clone()),
            l.whir_claim_acc.map(Into::into),
            l.prev_whir_claim.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(mid_col),
            l.next_mu_pow.map(Into::into),
            l.mu_pow.map(Into::into),
        );

        // Transitions
        builder
            .when_transition()
            .when(n.is_cont_col)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_col)
            .assert_zero(l.is_last_in_col);
        builder
            .when_transition()
            .when(n.is_cont_col)
            .assert_eq(n.commit_idx, l.commit_idx);
        builder
            .when_transition()
            .when(n.is_cont_col)
            .assert_eq(n.slice_col, l.slice_col);
        builder
            .when_transition()
            .when(n.is_cont_col)
            .assert_eq(n.global_col_idx, l.global_col_idx);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_col),
            n.prev_q_col.map(Into::into),
            l.q_col_acc.map(Into::into),
        );

        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_zero(l.is_last_in_proof);
        for (nv, lv) in [
            (n.proof_idx, l.proof_idx),
            (n.m_stack, l.m_stack),
            (n.tidx_open_start, l.tidx_open_start),
        ] {
            builder
                .when_transition()
                .when(n.is_cont_proof)
                .assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.global_t_idx, l.global_t_idx + AB::Expr::ONE);
        for (na, la) in [
            (n.lambda_stack, l.lambda_stack),
            (n.gamma_wrap, l.gamma_wrap),
            (n.lambda_wrap, l.lambda_wrap),
            (n.mu, l.mu),
            (n.mu_pow_pre, l.mu_pow_pre),
            (n.mu_pow_fr, l.mu_pow_fr),
            (n.lam_sq_pow, l.next_lam_sq_pow),
            (n.wrap_pow, l.next_wrap_pow),
            (n.mu_pow, l.next_mu_pow),
            (n.prev_qw_at_u, l.qw_at_u_acc),
            (n.prev_whir_claim, l.whir_claim_acc),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(n.is_cont_proof),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        builder.when_transition().when(n.is_cont_proof).assert_eq(
            n.commit_idx,
            l.commit_idx + l.is_commit0_end + l.is_commit1_end,
        );
        let new_col_same_proof = n.is_cont_proof - n.is_cont_col;
        builder
            .when_transition()
            .when(new_col_same_proof.clone())
            .assert_one(l.is_last_in_col);
        builder
            .when_transition()
            .when(new_col_same_proof)
            .assert_eq(n.global_col_idx, l.global_col_idx + AB::Expr::ONE);

        builder
            .when_transition()
            .when(l.is_valid - n.is_cont_proof)
            .assert_one(l.is_last_in_proof);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last_in_proof);

        // Bus interactions:
        // 1. Lookup static slice metadata from AIR 3 cached schedule
        self.slice_sched_bus.0.lookup_key(
            builder,
            [
                l.commit_idx.into(),
                l.global_t_idx.into(),
                l.sidx.into(),
                l.col_in_air.into(),
                l.slice_col.into(),
                l.slice_row.into(),
                l.slice_log_h.into(),
                l.need_rot.into(),
                l.h_eff.into(),
                l.wrap_idx.into(),
            ],
            l.is_valid,
        );

        // 2. Lookup eq_hi (when has_hi_bits), (eq_lo, rot_lo), and wrap_delta (when use_wrap)
        let mut ehm = Vec::with_capacity(8 + 2 * D_EF);
        ehm.push(l.proof_idx.into());
        ehm.push(AB::Expr::from_usize(EQ_TAG_STACK_HI));
        ehm.push(l.slice_row.into());
        ehm.push(l.m_stack - l.slice_log_h);
        ehm.push(AB::Expr::from_usize(VEC_U));
        ehm.push(AB::Expr::ZERO);
        ehm.push(l.slice_log_h.into());
        ehm.push(AB::Expr::ONE);
        ehm.extend(l.eq_hi.map(Into::into));
        ehm.extend(l.eq_hi_rot_unused.map(Into::into));
        self.eq_lookup_bus.0.lookup_key(builder, ehm, l.has_hi_bits);

        let mut erm = Vec::with_capacity(8 + 2 * D_EF);
        erm.push(l.proof_idx.into());
        erm.push(AB::Expr::from_usize(EQ_TAG_STACK_LO_ROT));
        erm.push(l.slice_log_h.into());
        erm.push(l.slice_log_h.into());
        erm.push(AB::Expr::from_usize(VEC_U));
        erm.push(AB::Expr::from_usize(VEC_R));
        erm.push(AB::Expr::ZERO);
        erm.push(AB::Expr::ZERO);
        erm.extend(l.eq_lo.map(Into::into));
        erm.extend(l.rot_lo.map(Into::into));
        self.eq_lookup_bus.0.lookup_key(builder, erm, l.is_valid);

        let mut wdm = Vec::with_capacity(3 + D_EF);
        wdm.push(l.proof_idx.into());
        wdm.push(l.slice_log_h.into());
        wdm.push(l.h_eff.into());
        wdm.extend(l.wrap_delta.map(Into::into));
        self.wrap_delta_bus.0.lookup_key(builder, wdm, l.use_wrap);

        // 3. Consume stacking_openings directly from TranscriptBus on is_last_in_col
        for k in 0..D_EF {
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx_open_start
                        + l.global_col_idx * AB::Expr::from_usize(D_EF)
                        + AB::Expr::from_usize(k),
                    value: l.opening_val[k].into(),
                    is_sample: AB::Expr::ZERO,
                },
                l.is_last_in_col,
            );
        }

        // 4. Emit completed (qw_at_u, whir_claim, mu_pow_pre, mu_pow_fr) on is_last_in_proof
        let mut om = Vec::with_capacity(4 + 8 * D_EF);
        om.push(l.proof_idx.into());
        om.push(l.tidx_open_start.into());
        om.push(l.global_t_idx + AB::Expr::ONE);
        om.push(l.global_col_idx + AB::Expr::ONE);
        om.extend(l.lambda_stack.map(Into::into));
        om.extend(l.gamma_wrap.map(Into::into));
        om.extend(l.lambda_wrap.map(Into::into));
        om.extend(l.mu.map(Into::into));
        om.extend(l.mu_pow_pre.map(Into::into));
        om.extend(l.mu_pow_fr.map(Into::into));
        om.extend(l.qw_at_u_acc.map(Into::into));
        om.extend(l.whir_claim_acc.map(Into::into));
        self.output_bus.0.send(builder, om, l.is_last_in_proof);
    }
}

/// Witness slice entry for `ZkStackingQAir`.
#[derive(Clone, Debug)]
pub struct StackingSliceWitness {
    pub commit_idx: usize,
    pub global_t_idx: usize,
    pub sidx: usize,
    pub col_in_air: usize,
    pub slice_col: usize,
    pub slice_row: usize,
    pub slice_log_h: usize,
    pub need_rot: bool,
    pub h_eff: usize,
    pub wrap_idx: usize,
    pub eq_hi: EF,
    pub eq_hi_rot_unused: EF,
    pub eq_lo: EF,
    pub rot_lo: EF,
    pub wrap_delta: EF,
}

#[derive(Clone, Debug)]
pub struct ProofStackingQWitness {
    pub proof_idx: usize,
    pub m_stack: usize,
    pub tidx_open_start: usize,
    pub lambda_stack: EF,
    pub gamma_wrap: EF,
    pub lambda_wrap: EF,
    pub mu: EF,
    pub slices: Vec<StackingSliceWitness>,
    /// Flattened `stacking_openings` across `[main, pre, fr]` matching contiguous `(commit_idx, slice_col)` order.
    pub stacking_openings: Vec<EF>,
}

/// Generate padded power-of-two trace for `ZkStackingQAir`, returning `(matrix, Vec<(qw_at_u, whir_claim)>)`.
pub fn generate_stacking_q_trace(
    witnesses: &[ProofStackingQWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(EF, EF)>)> {
    let mut rows: Vec<ZkStackingQCols<F>> = Vec::new();
    let mut outputs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        ensure!(!w.slices.is_empty(), "empty stacking slices");
        let lam_sq = w.lambda_stack * w.lambda_stack;
        let mut lam_sq_pow = EF::ONE;
        let mut wrap_pow = w.gamma_wrap;
        let mut mu_pow = EF::ONE;
        let mut qw_at_u = EF::ZERO;
        let mut whir_claim = EF::ZERO;
        let mut q_col = EF::ZERO;
        let mut global_col_idx = 0usize;
        // Precompute exact mu_pow_pre = mu^{main_w} and mu_pow_fr = mu^{main_w + pre_w}
        let main_cols = w
            .slices
            .iter()
            .filter(|s| s.commit_idx == 0)
            .map(|s| s.slice_col)
            .max()
            .map(|m| m + 1)
            .unwrap_or(0);
        let pre_cols = w
            .slices
            .iter()
            .filter(|s| s.commit_idx == 1)
            .map(|s| s.slice_col)
            .max()
            .map(|m| m + 1)
            .unwrap_or(0);
        let mu_pow_pre = w.mu.exp_u64(main_cols as u64);
        let mu_pow_fr = w.mu.exp_u64((main_cols + pre_cols) as u64);

        for (i, s) in w.slices.iter().enumerate() {
            let is_first_in_proof = i == 0;
            let is_last_in_proof = i + 1 == w.slices.len();
            let is_first_in_col = i == 0
                || w.slices[i - 1].commit_idx != s.commit_idx
                || w.slices[i - 1].slice_col != s.slice_col;
            let is_last_in_col = is_last_in_proof
                || w.slices[i + 1].commit_idx != s.commit_idx
                || w.slices[i + 1].slice_col != s.slice_col;

            if is_first_in_col {
                q_col = EF::ZERO;
            }
            let use_rot = s.commit_idx < 2 && s.need_rot;
            let use_wrap = s.commit_idx == 0 && s.need_rot;
            let has_hi_bits = s.slice_log_h < w.m_stack;

            let next_lam_sq_pow = lam_sq_pow * lam_sq;
            let next_wrap_pow = if use_wrap {
                wrap_pow * w.lambda_wrap
            } else {
                wrap_pow
            };
            let lam_rot = if use_rot {
                w.lambda_stack * s.rot_lo
            } else {
                EF::ZERO
            };
            let base_w = lam_sq_pow * (s.eq_lo + lam_rot);
            let wrap_w = if use_wrap {
                wrap_pow * s.wrap_delta
            } else {
                EF::ZERO
            };
            let total_w = base_w + wrap_w;
            let prev_q_col = q_col;
            q_col = prev_q_col + s.eq_hi * total_w;

            let prev_qw = qw_at_u;
            let prev_wc = whir_claim;
            let (opening_val, next_mu_pow) = if is_last_in_col {
                let op = w.stacking_openings[global_col_idx];
                qw_at_u = prev_qw + q_col * op;
                whir_claim = prev_wc + mu_pow * op;
                (op, mu_pow * w.mu)
            } else {
                (EF::ZERO, mu_pow)
            };

            rows.push(ZkStackingQCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                commit_idx: F::from_usize(s.commit_idx),
                global_t_idx: F::from_usize(s.global_t_idx),
                sidx: F::from_usize(s.sidx),
                col_in_air: F::from_usize(s.col_in_air),
                slice_col: F::from_usize(s.slice_col),
                slice_row: F::from_usize(s.slice_row),
                slice_log_h: F::from_usize(s.slice_log_h),
                need_rot: F::from_bool(s.need_rot),
                h_eff: F::from_usize(s.h_eff),
                wrap_idx: F::from_usize(s.wrap_idx),
                use_rot: F::from_bool(use_rot),
                use_wrap: F::from_bool(use_wrap),
                has_hi_bits: F::from_bool(has_hi_bits),
                m_stack: F::from_usize(w.m_stack),
                is_first_in_proof: F::from_bool(is_first_in_proof),
                is_last_in_proof: F::from_bool(is_last_in_proof),
                is_first_in_col: F::from_bool(is_first_in_col),
                is_last_in_col: F::from_bool(is_last_in_col),
                is_cont_proof: F::from_bool(!is_first_in_proof),
                is_cont_col: F::from_bool(!is_first_in_col),
                is_commit0_end: F::from_bool(
                    !is_last_in_proof && s.commit_idx == 0 && w.slices[i + 1].commit_idx == 1,
                ),
                is_commit1_end: F::from_bool(
                    !is_last_in_proof && s.commit_idx == 1 && w.slices[i + 1].commit_idx == 2,
                ),
                global_col_idx: F::from_usize(global_col_idx),
                tidx_open_start: F::from_usize(w.tidx_open_start),
                lambda_stack: ef_to_array(w.lambda_stack),
                lambda_sq: ef_to_array(lam_sq),
                lam_sq_pow: ef_to_array(lam_sq_pow),
                next_lam_sq_pow: ef_to_array(next_lam_sq_pow),
                gamma_wrap: ef_to_array(w.gamma_wrap),
                lambda_wrap: ef_to_array(w.lambda_wrap),
                wrap_pow: ef_to_array(wrap_pow),
                next_wrap_pow: ef_to_array(next_wrap_pow),
                eq_hi: ef_to_array(s.eq_hi),
                eq_hi_rot_unused: ef_to_array(s.eq_hi_rot_unused),
                eq_lo: ef_to_array(s.eq_lo),
                rot_lo: ef_to_array(s.rot_lo),
                wrap_delta: ef_to_array(s.wrap_delta),
                lam_rot: ef_to_array(lam_rot),
                base_w: ef_to_array(base_w),
                wrap_w: ef_to_array(wrap_w),
                total_w: ef_to_array(total_w),
                prev_q_col: ef_to_array(prev_q_col),
                q_col_acc: ef_to_array(q_col),
                opening_val: ef_to_array(opening_val),
                mu: ef_to_array(w.mu),
                mu_pow: ef_to_array(mu_pow),
                next_mu_pow: ef_to_array(next_mu_pow),
                mu_pow_pre: ef_to_array(mu_pow_pre),
                mu_pow_fr: ef_to_array(mu_pow_fr),
                prev_qw_at_u: ef_to_array(prev_qw),
                qw_at_u_acc: ef_to_array(qw_at_u),
                prev_whir_claim: ef_to_array(prev_wc),
                whir_claim_acc: ef_to_array(whir_claim),
            });

            lam_sq_pow = next_lam_sq_pow;
            wrap_pow = next_wrap_pow;
            mu_pow = next_mu_pow;
            if is_last_in_col {
                global_col_idx += 1;
            }
        }
        ensure!(
            global_col_idx == w.stacking_openings.len(),
            "stacking_openings len {} != total cols {global_col_idx}",
            w.stacking_openings.len()
        );
        outputs.push((qw_at_u, whir_claim));
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, ZkStackingQCols::default());
    let width = ZkStackingQCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.commit_idx,
            r.global_t_idx,
            r.sidx,
            r.col_in_air,
            r.slice_col,
            r.slice_row,
            r.slice_log_h,
            r.need_rot,
            r.h_eff,
            r.wrap_idx,
            r.use_rot,
            r.use_wrap,
            r.has_hi_bits,
            r.m_stack,
            r.is_first_in_proof,
            r.is_last_in_proof,
            r.is_first_in_col,
            r.is_last_in_col,
            r.is_cont_proof,
            r.is_cont_col,
            r.is_commit0_end,
            r.is_commit1_end,
            r.global_col_idx,
            r.tidx_open_start,
        ]);
        for arr in [
            r.lambda_stack,
            r.lambda_sq,
            r.lam_sq_pow,
            r.next_lam_sq_pow,
            r.gamma_wrap,
            r.lambda_wrap,
            r.wrap_pow,
            r.next_wrap_pow,
            r.eq_hi,
            r.eq_hi_rot_unused,
            r.eq_lo,
            r.rot_lo,
            r.wrap_delta,
            r.lam_rot,
            r.base_w,
            r.wrap_w,
            r.total_w,
            r.prev_q_col,
            r.q_col_acc,
            r.opening_val,
            r.mu,
            r.mu_pow,
            r.next_mu_pow,
            r.mu_pow_pre,
            r.mu_pow_fr,
            r.prev_qw_at_u,
            r.qw_at_u_acc,
            r.prev_whir_claim,
            r.whir_claim_acc,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), outputs))
}
