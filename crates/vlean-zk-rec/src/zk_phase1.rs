//! Phase 1–2 ZK-SWIRL verifier AIRs:
//! - `ZkLogUpMsgEvalAir`: evaluates `(d, nu)` for every Committed LogUp interaction from AIR 3's
//!   cached schedule (`ScheduleLogUpItemBus` + `ScheduleLogUpMsgBus`) and evaluated DAG nodes
//!   (`DagNodeLookupBus`), feeding `CommittedLogUpGroupAir` directly on `LogUpInteractionInputBus`.
//! - `ZkAirClaimFoldAir`: folds raw `c_sum` from AIR 3's `DagCstrOutputBus`, combines `rg_sum` and
//!   `fr_sum` from `CommittedLogUpGroupAir` with `eq_r` (`EqPolyAir`), `sel_r` (`ColumnOpeningLookupBus`),
//!   and `two_inv^{n_max - n_a}` (`PowerCheckerBus`), outputting `f_at_r` for `LibraZeroCheckAir`.
//!
//! Both AIRs are 100% parameter-independent of child VK dimensions (`frame(Z1) == frame(Z)`) and
//! have maximum constraint degree <= 3.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit::primitives::bus::{PowerCheckerBus, PowerCheckerBusMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{D_EF, EF, F};

use crate::{
    assert_ext_eq, ef_to_array,
    eq_eval::{EqPolyResultBus, VEC_R, VEC_XI},
    ext_add, ext_mul, ext_scale, ext_sub,
    logup_group::{LogUpAirOutputBus, LogUpInteractionInputBus},
    schedule_dag::{
        ColumnOpeningLookupBus, DagCstrOutputBus, DagNodeLookupBus, ScheduleAirMetaBus,
        ScheduleLogUpItemBus, ScheduleLogUpMsgBus, OPEN_KIND_PRE,
    },
};

/// Tag on `EqPolyResultBus` identifying ZeroCheck `eq(xi[..n_a], rs[..n_a])` evaluations.
pub const EQ_TAG_ZEROCHECK: usize = 0;

/// Lookup bus providing per-proof LogUp challenges `(proof_idx, alpha[4], beta[4])`.
#[derive(Clone, Copy, Debug)]
pub struct LogUpChallengesBus(pub LookupBus);
impl LogUpChallengesBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Bus emitting completed per-proof `f_at_r` from `ZkAirClaimFoldAir`.
/// Message: `[proof_idx, num_airs, n_max, gamma_cstr[4], gamma_rg[4], lambda_logup[4], mu_air[4], f_at_r[4]]`.
#[derive(Clone, Copy, Debug)]
pub struct ZeroCheckFAtRBus(pub PermutationCheckBus);
impl ZeroCheckFAtRBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZkLogUpMsgEvalCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub sidx: T,
    pub air_idx: T,
    pub group_idx: T,
    pub pos_in_group: T,
    pub msg_pos: T,
    pub msg_node_idx: T,
    pub bus_id: T,
    pub count_node_idx: T,
    pub is_last_in_group_sched: T,

    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,

    pub alpha: [T; D_EF],
    pub beta: [T; D_EF],
    pub beta_pow: [T; D_EF],
    pub next_beta_pow: [T; D_EF],
    pub msg_val: [T; D_EF],
    pub prev_acc: [T; D_EF],
    pub acc_out: [T; D_EF],
    pub d_out: [T; D_EF],
    pub nu_out: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct ZkLogUpMsgEvalAir {
    pub challenges_bus: LogUpChallengesBus,
    pub item_sched_bus: ScheduleLogUpItemBus,
    pub msg_sched_bus: ScheduleLogUpMsgBus,
    pub node_lookup_bus: DagNodeLookupBus,
    pub logup_in_bus: LogUpInteractionInputBus,
}

impl BaseAir<F> for ZkLogUpMsgEvalAir {
    fn width(&self) -> usize {
        ZkLogUpMsgEvalCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkLogUpMsgEvalAir {}
impl PartitionedBaseAir<F> for ZkLogUpMsgEvalAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkLogUpMsgEvalAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZkLogUpMsgEvalCols<AB::Var> = (*loc).borrow();
            let nr: &ZkLogUpMsgEvalCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [l.is_valid, l.is_first, l.is_last, l.is_cont] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_first).assert_zero(l.msg_pos);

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
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.beta_pow.map(Into::into),
            one_ef,
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_acc.map(Into::into),
            zero_ef,
        );

        // Per-message-element step: acc_out = prev_acc + msg_val * beta_pow; next_beta_pow = beta_pow * beta
        let step_acc = ext_add(
            l.prev_acc.map(Into::into),
            ext_mul(l.msg_val.map(Into::into), l.beta_pow.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.acc_out.map(Into::into),
            step_acc,
        );
        let next_bp = ext_mul(l.beta_pow.map(Into::into), l.beta.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_valid),
            l.next_beta_pow.map(Into::into),
            next_bp,
        );

        // Terminal denominator: d_out = alpha - (acc_out + (bus_id + 1) * next_beta_pow) (degree 3)
        let bus_term = ext_scale(l.next_beta_pow.map(Into::into), l.bus_id + AB::Expr::ONE);
        let d_expr = ext_sub(
            l.alpha.map(Into::into),
            ext_add(l.acc_out.map(Into::into), bus_term),
        );
        assert_ext_eq(
            &mut builder.when(l.is_last),
            l.d_out.map(Into::into),
            d_expr,
        );

        // Transitions
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_zero(l.is_last);
        for (nv, lv) in [
            (n.proof_idx, l.proof_idx),
            (n.sidx, l.sidx),
            (n.group_idx, l.group_idx),
            (n.pos_in_group, l.pos_in_group),
        ] {
            builder.when_transition().when(n.is_cont).assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.msg_pos, l.msg_pos + AB::Expr::ONE);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.beta.map(Into::into),
            l.beta.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.beta_pow.map(Into::into),
            l.next_beta_pow.map(Into::into),
        );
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

        // Lookups:
        // 1. Challenges (alpha, beta) on is_last (alpha used on is_last, beta carried from is_first to is_last!)
        let mut cm = Vec::with_capacity(1 + 2 * D_EF);
        cm.push(l.proof_idx.into());
        cm.extend(l.alpha.map(Into::into));
        cm.extend(l.beta.map(Into::into));
        self.challenges_bus.0.lookup_key(builder, cm, l.is_last);

        // 2. Message node index from AIR 3 cached schedule & evaluated value from DagNodeLookupBus
        self.msg_sched_bus.0.lookup_key(
            builder,
            [
                l.sidx.into(),
                l.group_idx.into(),
                l.pos_in_group.into(),
                l.msg_pos.into(),
                l.msg_node_idx.into(),
            ],
            l.is_valid,
        );
        let mut nm = Vec::with_capacity(3 + D_EF);
        nm.push(l.proof_idx.into());
        nm.push(l.sidx.into());
        nm.push(l.msg_node_idx.into());
        nm.extend(l.msg_val.map(Into::into));
        self.node_lookup_bus.0.lookup_key(builder, nm, l.is_valid);

        // 3. Interaction metadata (bus_id, count_node_idx, msg_len) & count value nu on is_last
        self.item_sched_bus.0.lookup_key(
            builder,
            [
                l.sidx.into(),
                l.air_idx.into(),
                l.group_idx.into(),
                l.pos_in_group.into(),
                l.bus_id.into(),
                l.count_node_idx.into(),
                l.msg_pos + AB::Expr::ONE,
                l.is_last_in_group_sched.into(),
            ],
            l.is_last,
        );
        let mut cnt_m = Vec::with_capacity(3 + D_EF);
        cnt_m.push(l.proof_idx.into());
        cnt_m.push(l.sidx.into());
        cnt_m.push(l.count_node_idx.into());
        cnt_m.extend(l.nu_out.map(Into::into));
        self.node_lookup_bus.0.lookup_key(builder, cnt_m, l.is_last);

        // 4. Send (proof_idx, air_idx, group_idx, pos_in_group, d, nu) to CommittedLogUpGroupAir
        let mut out_m = Vec::with_capacity(4 + 2 * D_EF);
        out_m.push(l.proof_idx.into());
        out_m.push(l.air_idx.into());
        out_m.push(l.group_idx.into());
        out_m.push(l.pos_in_group.into());
        out_m.extend(l.d_out.map(Into::into));
        out_m.extend(l.nu_out.map(Into::into));
        self.logup_in_bus.0.send(builder, out_m, l.is_last);
    }
}

/// Witness for one interaction evaluated by `ZkLogUpMsgEvalAir`.
#[derive(Clone, Debug)]
pub struct LogUpMsgEvalWitness {
    pub proof_idx: usize,
    pub sidx: usize,
    pub air_idx: usize,
    pub group_idx: usize,
    pub pos_in_group: usize,
    pub bus_id: u16,
    pub count_node_idx: usize,
    pub is_last_in_group: bool,
    pub alpha: EF,
    pub beta: EF,
    pub msg_nodes: Vec<(usize, EF)>,
    pub nu: EF,
}

/// Generate padded power-of-two trace for `ZkLogUpMsgEvalAir`, returning `(matrix, Vec<(d, nu)>)`.
pub fn generate_logup_msg_eval_trace(
    witnesses: &[LogUpMsgEvalWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(EF, EF)>)> {
    let mut rows: Vec<ZkLogUpMsgEvalCols<F>> = Vec::new();
    let mut outputs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        ensure!(!w.msg_nodes.is_empty(), "empty LogUp interaction message");
        let len = w.msg_nodes.len();
        let mut bp = EF::ONE;
        let mut acc = EF::ZERO;

        for (mp, &(node_idx, mval)) in w.msg_nodes.iter().enumerate() {
            let is_first = mp == 0;
            let is_last = mp + 1 == len;
            let prev_acc = acc;
            acc = prev_acc + mval * bp;
            let next_bp = bp * w.beta;
            let d_out = if is_last {
                w.alpha - (acc + (EF::from_u16(w.bus_id) + EF::ONE) * next_bp)
            } else {
                EF::ZERO
            };

            rows.push(ZkLogUpMsgEvalCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                sidx: F::from_usize(w.sidx),
                air_idx: F::from_usize(w.air_idx),
                group_idx: F::from_usize(w.group_idx),
                pos_in_group: F::from_usize(w.pos_in_group),
                msg_pos: F::from_usize(mp),
                msg_node_idx: F::from_usize(node_idx),
                bus_id: F::from_u16(w.bus_id),
                count_node_idx: F::from_usize(w.count_node_idx),
                is_last_in_group_sched: F::from_bool(w.is_last_in_group),
                is_first: F::from_bool(is_first),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(!is_first),
                alpha: ef_to_array(w.alpha),
                beta: ef_to_array(w.beta),
                beta_pow: ef_to_array(bp),
                next_beta_pow: ef_to_array(next_bp),
                msg_val: ef_to_array(mval),
                prev_acc: ef_to_array(prev_acc),
                acc_out: ef_to_array(acc),
                d_out: ef_to_array(d_out),
                nu_out: ef_to_array(if is_last { w.nu } else { EF::ZERO }),
            });
            bp = next_bp;
            if is_last {
                outputs.push((d_out, w.nu));
            }
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, ZkLogUpMsgEvalCols::default());
    let width = ZkLogUpMsgEvalCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.sidx,
            r.air_idx,
            r.group_idx,
            r.pos_in_group,
            r.msg_pos,
            r.msg_node_idx,
            r.bus_id,
            r.count_node_idx,
            r.is_last_in_group_sched,
            r.is_first,
            r.is_last,
            r.is_cont,
        ]);
        for arr in [
            r.alpha,
            r.beta,
            r.beta_pow,
            r.next_beta_pow,
            r.msg_val,
            r.prev_acc,
            r.acc_out,
            r.d_out,
            r.nu_out,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), outputs))
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZkAirClaimFoldCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub sidx: T,
    pub air_idx: T,
    pub n_max: T,
    pub log_h: T,
    pub cached_w: T,
    pub num_groups: T,
    /// Metadata pass-through columns bound to `ScheduleAirMetaBus` on `is_last_in_air`.
    pub h_eff: T,
    pub need_rot: T,
    pub num_pvs: T,
    pub common_w: T,
    pub pre_w: T,
    pub num_nodes: T,
    pub num_interactions: T,

    pub is_empty_cstr: T,
    pub cstr_idx: T,
    pub is_first_in_proof: T,
    pub is_last_in_proof: T,
    pub is_first_in_air: T,
    pub is_last_in_air: T,
    pub is_cont_proof: T,
    pub is_cont_air: T,

    /// `2^{n_max - log_h}` (checked on `PowerCheckerBus`) and its inverse `scale = 2^{-(n_max - log_h)}`.
    pub pow2_diff: T,
    pub scale: T,

    pub gamma_cstr: [T; D_EF],
    pub gamma_rg: [T; D_EF],
    pub lambda_logup: [T; D_EF],
    pub mu_air: [T; D_EF],
    pub mu_pow: [T; D_EF],

    pub gamma_pow: [T; D_EF],
    pub next_gamma_pow: [T; D_EF],
    pub cstr_val: [T; D_EF],
    pub prev_c_sum: [T; D_EF],
    pub c_sum_acc: [T; D_EF],

    /// Per-AIR terminal combination (active on `is_last_in_air`).
    pub rg_sum: [T; D_EF],
    pub fr_sum: [T; D_EF],
    pub eq_r: [T; D_EF],
    pub rot_r_unused: [T; D_EF],
    pub sel_r: [T; D_EF],
    pub inner_sum: [T; D_EF],
    pub mu_eq: [T; D_EF],
    pub air_unscaled: [T; D_EF],
    pub prev_f_at_r: [T; D_EF],
    pub f_at_r_acc: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct ZkAirClaimFoldAir {
    pub air_meta_bus: ScheduleAirMetaBus,
    pub cstr_out_bus: DagCstrOutputBus,
    pub logup_out_bus: LogUpAirOutputBus,
    pub eq_bus: EqPolyResultBus,
    pub col_open_bus: ColumnOpeningLookupBus,
    pub pow_bus: PowerCheckerBus,
    pub f_at_r_bus: ZeroCheckFAtRBus,
}

impl BaseAir<F> for ZkAirClaimFoldAir {
    fn width(&self) -> usize {
        ZkAirClaimFoldCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkAirClaimFoldAir {}
impl PartitionedBaseAir<F> for ZkAirClaimFoldAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkAirClaimFoldAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZkAirClaimFoldCols<AB::Var> = (*loc).borrow();
            let nr: &ZkAirClaimFoldCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.is_empty_cstr,
            l.is_first_in_proof,
            l.is_last_in_proof,
            l.is_first_in_air,
            l.is_last_in_air,
            l.is_cont_proof,
            l.is_cont_air,
        ] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(
            l.is_cont_proof,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_proof),
        );
        builder.assert_eq(
            l.is_cont_air,
            l.is_valid * (AB::Expr::ONE - l.is_first_in_air),
        );
        builder.when_first_row().assert_zero(l.is_cont_proof);
        builder.when_first_row().assert_zero(l.is_cont_air);

        builder.when(l.is_first_in_proof).assert_one(l.is_valid);
        builder.when(l.is_last_in_proof).assert_one(l.is_valid);
        builder.when(l.is_first_in_air).assert_one(l.is_valid);
        builder.when(l.is_last_in_air).assert_one(l.is_valid);
        builder
            .when(l.is_first_in_proof)
            .assert_one(l.is_first_in_air);
        builder
            .when(l.is_last_in_proof)
            .assert_one(l.is_last_in_air);
        builder.when(l.is_empty_cstr).assert_one(l.is_first_in_air);
        builder.when(l.is_empty_cstr).assert_one(l.is_last_in_air);
        builder.when(l.is_first_in_proof).assert_zero(l.sidx);
        builder.when(l.is_first_in_air).assert_zero(l.cstr_idx);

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

        // Proof start: prev_f_at_r = 0, mu_pow = 1
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.prev_f_at_r.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_proof),
            l.mu_pow.map(Into::into),
            one_ef.clone(),
        );

        // AIR start: prev_c_sum = 0, gamma_pow = 1
        assert_ext_eq(
            &mut builder.when(l.is_first_in_air),
            l.prev_c_sum.map(Into::into),
            zero_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.is_first_in_air),
            l.gamma_pow.map(Into::into),
            one_ef.clone(),
        );

        // Non-empty constraint accumulation vs empty-constraint AIR
        let non_empty_cstr = l.is_valid - l.is_empty_cstr;
        assert_ext_eq(
            &mut builder.when(l.is_empty_cstr),
            l.c_sum_acc.map(Into::into),
            zero_ef,
        );
        assert_ext_eq(
            &mut builder.when(l.is_empty_cstr),
            l.next_gamma_pow.map(Into::into),
            one_ef,
        );
        let c_step = ext_add(
            l.prev_c_sum.map(Into::into),
            ext_mul(l.gamma_pow.map(Into::into), l.cstr_val.map(Into::into)),
        );
        let g_next = ext_mul(l.gamma_pow.map(Into::into), l.gamma_cstr.map(Into::into));
        assert_ext_eq(
            &mut builder.when(non_empty_cstr.clone()),
            l.c_sum_acc.map(Into::into),
            c_step,
        );
        assert_ext_eq(
            &mut builder.when(non_empty_cstr.clone()),
            l.next_gamma_pow.map(Into::into),
            g_next,
        );

        // Per-AIR end combination (all degree <= 3!):
        //   inner_sum = c_sum_acc + next_gamma_pow * rg_sum
        //   mu_eq = mu_pow * eq_r
        //   air_unscaled = mu_eq * inner_sum + lambda_logup * fr_sum
        //   f_at_r_acc = prev_f_at_r + (air_unscaled * sel_r) * scale   (wait: keep deg <= 3!)
        //   Use scale * pow2_diff == 1, and let sel_scaled = sel_r * scale? No:
        //   inner_sum * mu_eq is deg 2; adding lambda_logup * fr_sum is deg 2;
        //   Wait: `air_unscaled * sel_r` is deg 2, so multiply by `scale` AFTER?
        //   Even cleaner: `mu_eq = mu_pow * eq_r` (deg 2); `inner_sum = (c_sum_acc + next_gamma_pow * rg_sum)` (deg 2);
        //   `air_unscaled = (mu_eq * inner_sum + lambda_logup * fr_sum)` (deg 2);
        //   `f_at_r_acc - prev_f_at_r == air_unscaled * (sel_r * scale)` -> rewrite with `scale` on `sel_r`:
        //   `pow2_diff * (f_at_r_acc - prev_f_at_r) == air_unscaled * sel_r` (BOTH sides degree 2, with `when(is_last_in_air)` -> degree 3!!).
        builder
            .when(l.is_last_in_air)
            .assert_eq(l.pow2_diff * l.scale, AB::Expr::ONE);
        let inner_expr = ext_add(
            l.c_sum_acc.map(Into::into),
            ext_mul(l.next_gamma_pow.map(Into::into), l.rg_sum.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_last_in_air),
            l.inner_sum.map(Into::into),
            inner_expr,
        );
        let mu_eq_expr = ext_mul(l.mu_pow.map(Into::into), l.eq_r.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.is_last_in_air),
            l.mu_eq.map(Into::into),
            mu_eq_expr,
        );
        let air_unscaled_expr = ext_add(
            ext_mul(l.mu_eq.map(Into::into), l.inner_sum.map(Into::into)),
            ext_mul(l.lambda_logup.map(Into::into), l.fr_sum.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_last_in_air),
            l.air_unscaled.map(Into::into),
            air_unscaled_expr,
        );
        let delta_f = ext_sub(l.f_at_r_acc.map(Into::into), l.prev_f_at_r.map(Into::into));
        let lhs_scaled = ext_scale(delta_f, l.pow2_diff.into());
        let rhs_scaled = ext_mul(l.air_unscaled.map(Into::into), l.sel_r.map(Into::into));
        assert_ext_eq(&mut builder.when(l.is_last_in_air), lhs_scaled, rhs_scaled);

        // Mid-AIR: carry f_at_r unchanged
        let mid_air = l.is_valid - l.is_last_in_air;
        assert_ext_eq(
            &mut builder.when(mid_air),
            l.f_at_r_acc.map(Into::into),
            l.prev_f_at_r.map(Into::into),
        );

        // Transitions within same AIR
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_zero(l.is_last_in_air);
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_eq(n.sidx, l.sidx);
        builder
            .when_transition()
            .when(n.is_cont_air)
            .assert_eq(n.cstr_idx, l.cstr_idx + AB::Expr::ONE);
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_air),
            n.gamma_pow.map(Into::into),
            l.next_gamma_pow.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_air),
            n.prev_c_sum.map(Into::into),
            l.c_sum_acc.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont_air),
            n.mu_pow.map(Into::into),
            l.mu_pow.map(Into::into),
        );

        // Transitions within same proof (including new AIR)
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_zero(l.is_last_in_proof);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.proof_idx, l.proof_idx);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.n_max, l.n_max);
        for (na, la) in [
            (n.gamma_cstr, l.gamma_cstr),
            (n.gamma_rg, l.gamma_rg),
            (n.lambda_logup, l.lambda_logup),
            (n.mu_air, l.mu_air),
            (n.prev_f_at_r, l.f_at_r_acc),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(n.is_cont_proof),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        let new_air_same_proof = n.is_cont_proof - n.is_cont_air;
        builder
            .when_transition()
            .when(new_air_same_proof.clone())
            .assert_one(l.is_last_in_air);
        builder
            .when_transition()
            .when(new_air_same_proof.clone())
            .assert_eq(n.sidx, l.sidx + AB::Expr::ONE);
        let next_mu_pow = ext_mul(l.mu_pow.map(Into::into), l.mu_air.map(Into::into));
        assert_ext_eq(
            &mut builder.when_transition().when(new_air_same_proof),
            n.mu_pow.map(Into::into),
            next_mu_pow,
        );
        builder
            .when_transition()
            .when(l.is_valid - n.is_cont_proof)
            .assert_one(l.is_last_in_proof);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last_in_proof);

        // Bus connections:
        // 1. Receive each constraint output from AIR 3
        let mut cm = Vec::with_capacity(3 + D_EF);
        cm.push(l.proof_idx.into());
        cm.push(l.sidx.into());
        cm.push(l.cstr_idx.into());
        cm.extend(l.cstr_val.map(Into::into));
        self.cstr_out_bus.0.receive(builder, cm, non_empty_cstr);

        // 2. Lookup per-AIR metadata from AIR 3 on is_last_in_air
        let num_cstrs: AB::Expr = l.cstr_idx + AB::Expr::ONE - l.is_empty_cstr;
        self.air_meta_bus.0.lookup_key(
            builder,
            [
                l.sidx.into(),
                l.air_idx.into(),
                l.log_h.into(),
                l.h_eff.into(),
                l.need_rot.into(),
                l.num_pvs.into(),
                l.common_w.into(),
                l.cached_w.into(),
                l.pre_w.into(),
                num_cstrs,
                l.num_groups.into(),
                l.num_nodes.into(),
                l.num_interactions.into(),
            ],
            l.is_last_in_air,
        );

        // 3. Receive (rg_sum, fr_sum) from CommittedLogUpGroupAir on is_last_in_air
        let mut lm = Vec::with_capacity(3 + 3 * D_EF);
        lm.push(l.proof_idx.into());
        lm.push(l.air_idx.into());
        lm.push(l.num_groups.into());
        lm.extend(l.gamma_rg.map(Into::into));
        lm.extend(l.rg_sum.map(Into::into));
        lm.extend(l.fr_sum.map(Into::into));
        self.logup_out_bus.0.receive(builder, lm, l.is_last_in_air);

        // 4. Receive eq_r from EqPolyAir on is_last_in_air
        let mut eqm = Vec::with_capacity(9 + 2 * D_EF);
        eqm.push(l.proof_idx.into());
        eqm.push(AB::Expr::from_usize(EQ_TAG_ZEROCHECK));
        eqm.push(l.sidx.into());
        eqm.push(l.log_h.into());
        eqm.push(AB::Expr::ZERO);
        eqm.push(AB::Expr::from_usize(VEC_XI));
        eqm.push(AB::Expr::from_usize(VEC_R));
        eqm.push(AB::Expr::ZERO);
        eqm.push(AB::Expr::ZERO);
        eqm.extend(l.eq_r.map(Into::into));
        eqm.extend(l.rot_r_unused.map(Into::into));
        self.eq_bus.0.receive(builder, eqm, l.is_last_in_air);

        // 5. Lookup sel_r = PRE[cached_w] on ColumnOpeningLookupBus
        let mut sm = Vec::with_capacity(5 + D_EF);
        sm.push(l.proof_idx.into());
        sm.push(l.sidx.into());
        sm.push(AB::Expr::from_usize(OPEN_KIND_PRE));
        sm.push(l.cached_w.into());
        sm.push(AB::Expr::ZERO);
        sm.extend(l.sel_r.map(Into::into));
        self.col_open_bus
            .0
            .lookup_key(builder, sm, l.is_last_in_air);

        // 6. Lookup 2^{n_max - log_h} on PowerCheckerBus
        self.pow_bus.lookup_key(
            builder,
            PowerCheckerBusMessage {
                log: l.n_max - l.log_h,
                exp: l.pow2_diff.into(),
            },
            l.is_last_in_air,
        );

        // 7. Emit completed f_at_r on is_last_in_proof
        let mut fm = Vec::with_capacity(3 + 5 * D_EF);
        fm.push(l.proof_idx.into());
        fm.push(l.sidx + AB::Expr::ONE);
        fm.push(l.n_max.into());
        fm.extend(l.gamma_cstr.map(Into::into));
        fm.extend(l.gamma_rg.map(Into::into));
        fm.extend(l.lambda_logup.map(Into::into));
        fm.extend(l.mu_air.map(Into::into));
        fm.extend(l.f_at_r_acc.map(Into::into));
        self.f_at_r_bus.0.send(builder, fm, l.is_last_in_proof);
    }
}

/// Witness for one AIR in `ZkAirClaimFoldAir`.
#[derive(Clone, Debug)]
pub struct AirClaimFoldEntry {
    pub sidx: usize,
    pub air_idx: usize,
    pub log_h: usize,
    pub h_eff: usize,
    pub need_rot: bool,
    pub num_pvs: usize,
    pub common_w: usize,
    pub cached_w: usize,
    pub pre_w: usize,
    pub num_groups: usize,
    pub num_nodes: usize,
    pub num_interactions: usize,
    pub cstr_vals: Vec<EF>,
    pub rg_sum: EF,
    pub fr_sum: EF,
    pub eq_r: EF,
    pub rot_r_unused: EF,
    pub sel_r: EF,
}

#[derive(Clone, Debug)]
pub struct ProofClaimFoldWitness {
    pub proof_idx: usize,
    pub n_max: usize,
    pub gamma_cstr: EF,
    pub gamma_rg: EF,
    pub lambda_logup: EF,
    pub mu_air: EF,
    pub airs: Vec<AirClaimFoldEntry>,
}

/// Generate padded power-of-two trace for `ZkAirClaimFoldAir`, returning `(matrix, Vec<f_at_r>)`.
pub fn generate_air_claim_fold_trace(
    witnesses: &[ProofClaimFoldWitness],
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<EF>)> {
    let mut rows: Vec<ZkAirClaimFoldCols<F>> = Vec::new();
    let mut outputs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        ensure!(!w.airs.is_empty(), "proof {} has no AIRs", w.proof_idx);
        let mut f_at_r = EF::ZERO;
        let mut mu_pow = EF::ONE;
        let mut first_in_proof = true;
        let num_airs = w.airs.len();

        for (ai, a) in w.airs.iter().enumerate() {
            let is_last_air_in_proof = ai + 1 == num_airs;
            let pow2_diff = F::from_u64(1u64 << (w.n_max - a.log_h));
            let scale = pow2_diff.inverse();

            if a.cstr_vals.is_empty() {
                let inner_sum = a.rg_sum;
                let mu_eq = mu_pow * a.eq_r;
                let air_unscaled = mu_eq * inner_sum + w.lambda_logup * a.fr_sum;
                let prev_f = f_at_r;
                f_at_r = prev_f + air_unscaled * a.sel_r * scale;

                rows.push(ZkAirClaimFoldCols {
                    is_valid: F::ONE,
                    proof_idx: F::from_usize(w.proof_idx),
                    sidx: F::from_usize(a.sidx),
                    air_idx: F::from_usize(a.air_idx),
                    n_max: F::from_usize(w.n_max),
                    log_h: F::from_usize(a.log_h),
                    cached_w: F::from_usize(a.cached_w),
                    num_groups: F::from_usize(a.num_groups),
                    h_eff: F::from_usize(a.h_eff),
                    need_rot: F::from_bool(a.need_rot),
                    num_pvs: F::from_usize(a.num_pvs),
                    common_w: F::from_usize(a.common_w),
                    pre_w: F::from_usize(a.pre_w),
                    num_nodes: F::from_usize(a.num_nodes),
                    num_interactions: F::from_usize(a.num_interactions),
                    is_empty_cstr: F::ONE,
                    cstr_idx: F::ZERO,
                    is_first_in_proof: F::from_bool(first_in_proof),
                    is_last_in_proof: F::from_bool(is_last_air_in_proof),
                    is_first_in_air: F::ONE,
                    is_last_in_air: F::ONE,
                    is_cont_proof: F::from_bool(!first_in_proof),
                    is_cont_air: F::ZERO,
                    pow2_diff,
                    scale,
                    gamma_cstr: ef_to_array(w.gamma_cstr),
                    gamma_rg: ef_to_array(w.gamma_rg),
                    lambda_logup: ef_to_array(w.lambda_logup),
                    mu_air: ef_to_array(w.mu_air),
                    mu_pow: ef_to_array(mu_pow),
                    gamma_pow: ef_to_array(EF::ONE),
                    next_gamma_pow: ef_to_array(EF::ONE),
                    cstr_val: ef_to_array(EF::ZERO),
                    prev_c_sum: ef_to_array(EF::ZERO),
                    c_sum_acc: ef_to_array(EF::ZERO),
                    rg_sum: ef_to_array(a.rg_sum),
                    fr_sum: ef_to_array(a.fr_sum),
                    eq_r: ef_to_array(a.eq_r),
                    rot_r_unused: ef_to_array(a.rot_r_unused),
                    sel_r: ef_to_array(a.sel_r),
                    inner_sum: ef_to_array(inner_sum),
                    mu_eq: ef_to_array(mu_eq),
                    air_unscaled: ef_to_array(air_unscaled),
                    prev_f_at_r: ef_to_array(prev_f),
                    f_at_r_acc: ef_to_array(f_at_r),
                });
                first_in_proof = false;
                mu_pow *= w.mu_air;
                continue;
            }

            let mut c_sum = EF::ZERO;
            let mut gpow = EF::ONE;
            let nc = a.cstr_vals.len();
            for (ci, &cv) in a.cstr_vals.iter().enumerate() {
                let first_in_air = ci == 0;
                let last_in_air = ci + 1 == nc;
                let last_in_proof = is_last_air_in_proof && last_in_air;
                let prev_c = c_sum;
                c_sum = prev_c + gpow * cv;
                let next_gp = gpow * w.gamma_cstr;

                let prev_f = f_at_r;
                let (inner_sum, mu_eq, air_unscaled) = if last_in_air {
                    let inn = c_sum + next_gp * a.rg_sum;
                    let me = mu_pow * a.eq_r;
                    let au = me * inn + w.lambda_logup * a.fr_sum;
                    f_at_r = prev_f + au * a.sel_r * scale;
                    (inn, me, au)
                } else {
                    (EF::ZERO, EF::ZERO, EF::ZERO)
                };

                rows.push(ZkAirClaimFoldCols {
                    is_valid: F::ONE,
                    proof_idx: F::from_usize(w.proof_idx),
                    sidx: F::from_usize(a.sidx),
                    air_idx: F::from_usize(a.air_idx),
                    n_max: F::from_usize(w.n_max),
                    log_h: F::from_usize(a.log_h),
                    cached_w: F::from_usize(a.cached_w),
                    num_groups: F::from_usize(a.num_groups),
                    h_eff: F::from_usize(a.h_eff),
                    need_rot: F::from_bool(a.need_rot),
                    num_pvs: F::from_usize(a.num_pvs),
                    common_w: F::from_usize(a.common_w),
                    pre_w: F::from_usize(a.pre_w),
                    num_nodes: F::from_usize(a.num_nodes),
                    num_interactions: F::from_usize(a.num_interactions),
                    is_empty_cstr: F::ZERO,
                    cstr_idx: F::from_usize(ci),
                    is_first_in_proof: F::from_bool(first_in_proof),
                    is_last_in_proof: F::from_bool(last_in_proof),
                    is_first_in_air: F::from_bool(first_in_air),
                    is_last_in_air: F::from_bool(last_in_air),
                    is_cont_proof: F::from_bool(!first_in_proof),
                    is_cont_air: F::from_bool(!first_in_air),
                    pow2_diff: if last_in_air { pow2_diff } else { F::ZERO },
                    scale: if last_in_air { scale } else { F::ZERO },
                    gamma_cstr: ef_to_array(w.gamma_cstr),
                    gamma_rg: ef_to_array(w.gamma_rg),
                    lambda_logup: ef_to_array(w.lambda_logup),
                    mu_air: ef_to_array(w.mu_air),
                    mu_pow: ef_to_array(mu_pow),
                    gamma_pow: ef_to_array(gpow),
                    next_gamma_pow: ef_to_array(next_gp),
                    cstr_val: ef_to_array(cv),
                    prev_c_sum: ef_to_array(prev_c),
                    c_sum_acc: ef_to_array(c_sum),
                    rg_sum: ef_to_array(if last_in_air { a.rg_sum } else { EF::ZERO }),
                    fr_sum: ef_to_array(if last_in_air { a.fr_sum } else { EF::ZERO }),
                    eq_r: ef_to_array(if last_in_air { a.eq_r } else { EF::ZERO }),
                    rot_r_unused: ef_to_array(if last_in_air {
                        a.rot_r_unused
                    } else {
                        EF::ZERO
                    }),
                    sel_r: ef_to_array(if last_in_air { a.sel_r } else { EF::ZERO }),
                    inner_sum: ef_to_array(inner_sum),
                    mu_eq: ef_to_array(mu_eq),
                    air_unscaled: ef_to_array(air_unscaled),
                    prev_f_at_r: ef_to_array(prev_f),
                    f_at_r_acc: ef_to_array(f_at_r),
                });
                gpow = next_gp;
                first_in_proof = false;
            }
            mu_pow *= w.mu_air;
        }
        outputs.push(f_at_r);
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, ZkAirClaimFoldCols::default());
    let width = ZkAirClaimFoldCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.sidx,
            r.air_idx,
            r.n_max,
            r.log_h,
            r.cached_w,
            r.num_groups,
            r.h_eff,
            r.need_rot,
            r.num_pvs,
            r.common_w,
            r.pre_w,
            r.num_nodes,
            r.num_interactions,
            r.is_empty_cstr,
            r.cstr_idx,
            r.is_first_in_proof,
            r.is_last_in_proof,
            r.is_first_in_air,
            r.is_last_in_air,
            r.is_cont_proof,
            r.is_cont_air,
            r.pow2_diff,
            r.scale,
        ]);
        for arr in [
            r.gamma_cstr,
            r.gamma_rg,
            r.lambda_logup,
            r.mu_air,
            r.mu_pow,
            r.gamma_pow,
            r.next_gamma_pow,
            r.cstr_val,
            r.prev_c_sum,
            r.c_sum_acc,
            r.rg_sum,
            r.fr_sum,
            r.eq_r,
            r.rot_r_unused,
            r.sel_r,
            r.inner_sum,
            r.mu_eq,
            r.air_unscaled,
            r.prev_f_at_r,
            r.f_at_r_acc,
        ] {
            flat.extend_from_slice(&arr);
        }
    }
    Ok((RowMajorMatrix::new(flat, width), outputs))
}
