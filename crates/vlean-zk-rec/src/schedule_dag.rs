//! AIR 3 (`CachedScheduleDagAir`): canonical cached child schedule & 2-slot symbolic DAG evaluator.
//!
//! Commits the entire static child schedule `E(child_frame, layer_is_z1)` in `cached_main`
//! (excluding `pre_commit` and anything derived from it, including `vk_digest`):
//! - Row 0 (`is_header`): `layer_is_z1` and all child `ZkSwirlParams` / layout widths / query counts.
//! - `is_air_meta`: per-AIR metadata in `sorted_order` (`air_idx`, `log_height`, `h_eff`, `need_rot`, ...).
//! - `is_dag_node`: every `DagNode` of every child AIR, evaluated in parallel for 2 child slots
//!   (`proof_idx = 0` always active; `proof_idx = 1` active iff `slot1_en == 1`), serving
//!   `DagNodeLookupBus` and emitting constraint outputs on `DagCstrOutputBus`.
//! - `is_slice`: every stacked slice across `main_layout`, `pre_layout`, `fr_layout` with `W_wrap` index.
//! - `is_commit_desc`: every authenticated `CommitmentDescriptor` (`commit_major`, `commit_minor`,
//!   `tree_k`, `has_salt`, `leaf_width`, `path_depth`).
//! - `is_logup_item` / `is_logup_msg`: every Committed LogUp interaction & message node index.
//!
//! Because `CachedScheduleDagAir` has ZERO child-specific struct constants, `Z1` (verifying `Z0`)
//! and `Z` (verifying `Z1`/`Z`) share a byte-for-byte identical `AirVk` (`frame(Z1) == frame(Z)`).

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    air_builders::PartitionedAirBuilder,
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::{
    air::{eval_dag_ef, DagNode},
    transcript::{public_stmt_trailer_pad, D_EF, EF, F},
    vk::ZkVerifyingKey,
};

use crate::{assert_ext_eq, ef_to_array, ext_add, ext_mul, ext_sub};

pub const OPEN_KIND_MAIN: usize = 0;
pub const OPEN_KIND_PRE: usize = 1;
pub const MAX_WHIR_ROUNDS_ENCODED: usize = 4;

/// Normalize a `ZkVerifyingKey` into its `frame(V)` by zeroing ONLY `pre_commit`.
///
/// For the recursive fixed point, `frame(Z1) == frame(Z)` holds identically while `pre_commit`
/// (and thus `vk_digest`) differs between `Z1` and `Z`.
pub fn frame_without_pre_commit(vk: &ZkVerifyingKey) -> ZkVerifyingKey {
    let mut f = vk.clone();
    f.pre_commit = [0u32; 8];
    f
}

/// Bus emitting `(layer_is_z1)` from row 0 of `CachedScheduleDagAir` to `ZKeyAir` & `ZStatementAir`.
#[derive(Clone, Copy, Debug)]
pub struct LayerFlagBus(pub LookupBus);
impl LayerFlagBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Bus carrying `slot1_en` (`0` = unary, `1` = binary) from `ZStatementAir`/`ZKeyAir` to AIR 3.
#[derive(Clone, Copy, Debug)]
pub struct ChildEnableBus(pub LookupBus);
impl ChildEnableBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving the header tuple of `child_frame` from row 0 of `CachedScheduleDagAir`.
#[derive(Clone, Copy, Debug)]
pub struct ScheduleHeaderBus(pub LookupBus);
impl ScheduleHeaderBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving per-AIR metadata `(sidx, air_idx, log_h, h_eff, need_rot, num_pvs,
/// common_w, cached_w, pre_w, num_cstrs, num_groups, num_nodes)`.
#[derive(Clone, Copy, Debug)]
pub struct ScheduleAirMetaBus(pub LookupBus);
impl ScheduleAirMetaBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving stacked layout slices `(commit_idx, global_t_idx, sidx, col_in_air,
/// slice_col, slice_row, slice_log_h, need_rot, h_eff, wrap_idx)`.
#[derive(Clone, Copy, Debug)]
pub struct ScheduleSliceBus(pub LookupBus);
impl ScheduleSliceBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving static `CommitmentDescriptor` rows `(commit_major, commit_minor, tree_k,
/// has_salt, leaf_width, path_depth)`.
#[derive(Clone, Copy, Debug)]
pub struct ScheduleCommitDescBus(pub LookupBus);
impl ScheduleCommitDescBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving LogUp interaction schedule rows `(sidx, air_idx, group_idx, pos_in_group,
/// bus_id, count_node_idx, msg_len, is_last_in_group)`.
#[derive(Clone, Copy, Debug)]
pub struct ScheduleLogUpItemBus(pub LookupBus);
impl ScheduleLogUpItemBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving LogUp message node indices `(sidx, group_idx, pos_in_group, msg_pos, node_idx)`.
#[derive(Clone, Copy, Debug)]
pub struct ScheduleLogUpMsgBus(pub LookupBus);
impl ScheduleLogUpMsgBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus serving evaluated DAG node values `(proof_idx, sidx, node_idx, val[4])`.
#[derive(Clone, Copy, Debug)]
pub struct DagNodeLookupBus(pub LookupBus);
impl DagNodeLookupBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus reading child column openings `(proof_idx, sidx, open_kind, col_idx, is_next, val[4])`.
#[derive(Clone, Copy, Debug)]
pub struct ColumnOpeningLookupBus(pub LookupBus);
impl ColumnOpeningLookupBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Lookup bus reading child public values `(proof_idx, air_idx, pv_idx, val)`.
#[derive(Clone, Copy, Debug)]
pub struct ChildPvLookupBus(pub LookupBus);
impl ChildPvLookupBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }
}

/// Permutation bus emitting evaluated constraint values `(proof_idx, sidx, cstr_idx, val[4])`.
#[derive(Clone, Copy, Debug)]
pub struct DagCstrOutputBus(pub PermutationCheckBus);
impl DagCstrOutputBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Fixed cached columns committed in `pre_commit` at AIR 3 (`E(child_frame, layer_is_z1)`).
///
/// Row tags `is_header`, `is_air_meta`, `is_dag_node`, `is_slice`, `is_commit_desc`,
/// `is_logup_item`, `is_logup_msg` are mutually exclusive booleans.
#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ScheduleCachedCols<T> {
    pub is_header: T,
    pub is_air_meta: T,
    pub is_dag_node: T,
    pub is_slice: T,
    pub is_commit_desc: T,
    pub is_logup_item: T,
    pub is_logup_msg: T,

    /// Dedicated non-aliased DAG operation booleans (strictly `0` on all non-DAG rows!).
    pub op_open: T,
    pub op_trans: T,
    pub op_pv: T,
    pub op_const: T,
    pub op_add: T,
    pub op_sub: T,
    pub op_neg: T,
    pub op_mul: T,
    pub op_copy: T,
    pub is_cstr: T,

    /// Payload fields interpreted according to the active row tag (`25` base-field columns total).
    /// - Header: `[layer_is_z1, n_max, m_stack, log_final, k_whir, log_blowup, num_whir_rounds,
    ///             num_airs, mask_queries, log_mask_domain, logup_pow, mu_pow, fold_pow, query_pow,
    ///             base_pow, main_w, pre_w, fr_w, q0, q1, q2, q3, total_masks, pub_pv_limbs,
    ///             pub_pad_len]`
    /// - AirMeta: `[sidx, air_idx, log_h, h_eff, need_rot, num_pvs, common_w, cached_w, pre_w,
    ///              num_cstrs, num_groups, num_nodes, num_interactions, 0..]`
    /// - DagNode: `[sidx, air_idx, node_idx, arg0, arg1, arg2, cstr_idx, 0..]`
    /// - Slice: `[commit_idx, global_t_idx, sidx, col_in_air, slice_col, slice_row, slice_log_h,
    ///            need_rot, h_eff, wrap_idx, 0..]`
    /// - CommitDesc: `[commit_major, commit_minor, tree_k, has_salt, leaf_width, path_depth, 0..]`
    /// - LogUpItem: `[sidx, air_idx, group_idx, pos_in_group, bus_id, count_node, msg_len, is_last, 0..]`
    /// - LogUpMsg: `[sidx, group_idx, pos_in_group, msg_pos, node_idx, 0..]`
    pub p: [T; SCHEDULE_HEADER_LEN],
}

pub const SCHEDULE_HEADER_LEN: usize = 25;
pub const SCHEDULE_CACHED_WIDTH: usize = 42;

/// Common witness columns for `CachedScheduleDagAir` (evaluates BOTH child slots `0` and `1`).
#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ScheduleDagCommonCols<T> {
    /// Constant boolean across all rows: `0` = unary (slot 0 only), `1` = binary (slots 0 and 1).
    pub slot1_en: T,
    /// Multiplicities served for schedule metadata lookup buses.
    pub meta_mult: T,
    pub layer_mult: T,

    /// Per-slot DAG evaluation witness (`slot 0` and `slot 1`).
    pub lhs: [[T; D_EF]; 2],
    pub rhs: [[T; D_EF]; 2],
    pub mul_val: [[T; D_EF]; 2],
    pub out: [[T; D_EF]; 2],
    /// Number of downstream `DagNodeLookupBus` reads of `(slot, sidx, node_idx)`.
    pub node_lookups: [T; 2],
    /// Precomputed degree-1 flags for slot 1 (`slot1_en * cached_flag`) so interaction counts stay degree 1!
    pub s1_is_dag: T,
    pub s1_open_lhs: T,
    pub s1_trans_rhs: T,
    pub s1_pv: T,
    pub s1_node_lhs: T,
    pub s1_node_rhs: T,
    pub s1_cstr: T,
}

#[derive(Clone, Debug)]
pub struct CachedScheduleDagAir {
    pub layer_flag_bus: LayerFlagBus,
    pub child_enable_bus: ChildEnableBus,
    pub header_bus: ScheduleHeaderBus,
    pub air_meta_bus: ScheduleAirMetaBus,
    pub slice_bus: ScheduleSliceBus,
    pub commit_desc_bus: ScheduleCommitDescBus,
    pub logup_item_bus: ScheduleLogUpItemBus,
    pub logup_msg_bus: ScheduleLogUpMsgBus,
    pub node_lookup_bus: DagNodeLookupBus,
    pub col_open_bus: ColumnOpeningLookupBus,
    pub child_pv_bus: ChildPvLookupBus,
    pub cstr_out_bus: DagCstrOutputBus,
}

impl BaseAir<F> for CachedScheduleDagAir {
    fn width(&self) -> usize {
        SCHEDULE_CACHED_WIDTH + ScheduleDagCommonCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for CachedScheduleDagAir {}
impl PartitionedBaseAir<F> for CachedScheduleDagAir {
    fn cached_main_widths(&self) -> Vec<usize> {
        vec![SCHEDULE_CACHED_WIDTH]
    }
    fn common_main_width(&self) -> usize {
        ScheduleDagCommonCols::<u8>::width()
    }
}

impl<AB: AirBuilder<F = F> + PartitionedAirBuilder + InteractionBuilder> Air<AB>
    for CachedScheduleDagAir
{
    fn eval(&self, builder: &mut AB) {
        let (c, l, n) = {
            let cached = &builder.cached_mains()[0];
            let c_row = cached.row_slice(0).expect("cached row");
            let cr: &ScheduleCachedCols<AB::Var> = (*c_row).borrow();
            let common = builder.common_main();
            let loc = common.row_slice(0).expect("local row");
            let nxt = common.row_slice(1).expect("next row");
            let lr: &ScheduleDagCommonCols<AB::Var> = (*loc).borrow();
            let nr: &ScheduleDagCommonCols<AB::Var> = (*nxt).borrow();
            (*cr, *lr, *nr)
        };

        // Constant slot1_en boolean across the entire table, bound on row 0 via ChildEnableBus
        builder.assert_bool(l.slot1_en);
        builder.when_transition().assert_eq(n.slot1_en, l.slot1_en);
        self.child_enable_bus
            .0
            .lookup_key(builder, [l.slot1_en.into()], c.is_header);

        // Serve layer_is_z1 on row 0 (is_header == 1)
        self.layer_flag_bus
            .0
            .add_key_with_lookups(builder, [c.p[0].into()], l.layer_mult);
        builder
            .when(AB::Expr::ONE - c.is_header)
            .assert_zero(l.layer_mult);

        // Serve static schedule lookup tables (each row tag enables only its own table)
        let header_msg: Vec<AB::Expr> = c.p.iter().map(|&x| x.into()).collect();
        self.header_bus
            .0
            .add_key_with_lookups(builder, header_msg, l.meta_mult * c.is_header);

        let air_meta_msg: Vec<AB::Expr> = c.p[0..13].iter().map(|&x| x.into()).collect();
        self.air_meta_bus.0.add_key_with_lookups(
            builder,
            air_meta_msg,
            l.meta_mult * c.is_air_meta,
        );

        let slice_msg: Vec<AB::Expr> = c.p[0..10].iter().map(|&x| x.into()).collect();
        self.slice_bus
            .0
            .add_key_with_lookups(builder, slice_msg, l.meta_mult * c.is_slice);

        let desc_msg: Vec<AB::Expr> = c.p[0..6].iter().map(|&x| x.into()).collect();
        self.commit_desc_bus.0.add_key_with_lookups(
            builder,
            desc_msg,
            l.meta_mult * c.is_commit_desc,
        );

        let lg_item_msg: Vec<AB::Expr> = c.p[0..8].iter().map(|&x| x.into()).collect();
        self.logup_item_bus.0.add_key_with_lookups(
            builder,
            lg_item_msg,
            l.meta_mult * c.is_logup_item,
        );

        let lg_msg_msg: Vec<AB::Expr> = c.p[0..5].iter().map(|&x| x.into()).collect();
        self.logup_msg_bus.0.add_key_with_lookups(
            builder,
            lg_msg_msg,
            l.meta_mult * c.is_logup_msg,
        );

        // Unpack DAG node cached fields (dedicated op booleans are strictly 0 on all non-DAG rows!)
        let sidx: AB::Expr = c.p[0].into();
        let air_idx: AB::Expr = c.p[1].into();
        let node_idx: AB::Expr = c.p[2].into();
        let op_open: AB::Expr = c.op_open.into();
        let op_trans: AB::Expr = c.op_trans.into();
        let op_pv: AB::Expr = c.op_pv.into();
        let op_const: AB::Expr = c.op_const.into();
        let op_add: AB::Expr = c.op_add.into();
        let op_sub: AB::Expr = c.op_sub.into();
        let op_neg: AB::Expr = c.op_neg.into();
        let op_mul: AB::Expr = c.op_mul.into();
        let op_copy: AB::Expr = c.op_copy.into();
        let is_cstr: AB::Expr = c.is_cstr.into();
        let arg0: AB::Expr = c.p[3].into();
        let arg1: AB::Expr = c.p[4].into();
        let arg2: AB::Expr = c.p[5].into();
        let cstr_idx: AB::Expr = c.p[6].into();

        // Linear cached selectors for slot 0
        let s0_open_lhs: AB::Expr = op_open.clone() + op_trans.clone();
        let s0_trans_rhs: AB::Expr = op_trans.clone();
        let s0_node_lhs: AB::Expr =
            op_add.clone() + op_sub.clone() + op_neg.clone() + op_mul.clone() + op_copy.clone();
        let s0_node_rhs: AB::Expr = op_add.clone() + op_sub.clone() + op_mul.clone();

        // Precomputed degree-1 flags for slot 1 (all degree-2 equality constraints)
        builder.assert_eq(l.s1_is_dag, l.slot1_en * c.is_dag_node);
        builder.assert_eq(l.s1_open_lhs, l.slot1_en * s0_open_lhs.clone());
        builder.assert_eq(l.s1_trans_rhs, l.slot1_en * s0_trans_rhs.clone());
        builder.assert_eq(l.s1_pv, l.slot1_en * op_pv.clone());
        builder.assert_eq(l.s1_node_lhs, l.slot1_en * s0_node_lhs.clone());
        builder.assert_eq(l.s1_node_rhs, l.slot1_en * s0_node_rhs.clone());
        builder.assert_eq(l.s1_cstr, l.slot1_en * is_cstr.clone());

        // Evaluate DAG node identically for slot 0 and slot 1 (ALL constraints degree <= 2!)
        for slot in 0..2 {
            let lhs = l.lhs[slot].map(Into::into);
            let rhs = l.rhs[slot].map(Into::into);
            let mul_v = l.mul_val[slot].map(Into::into);
            let out = l.out[slot].map(Into::into);

            // mul_val == lhs * rhs (unconditional degree 2)
            assert_ext_eq(builder, mul_v.clone(), ext_mul(lhs.clone(), rhs.clone()));

            // For op_pv, upper 3 EF limbs of lhs must be 0
            for k in 1..D_EF {
                builder.when(op_pv.clone()).assert_zero(lhs[k].clone());
            }

            // Combined degree-2 node output equation:
            //   out == (op_open + op_pv)*lhs + op_trans*(lhs - rhs) + op_const*[arg0,0,0,0]
            //        + op_add*(lhs + rhs) + op_sub*(lhs - rhs) + op_neg*(-lhs) + op_mul*mul_val
            let add_v = ext_add(lhs.clone(), rhs.clone());
            let sub_v = ext_sub(lhs.clone(), rhs.clone());
            let zero_ef = [
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
            ];
            let neg_v = ext_sub(zero_ef, lhs.clone());
            let const_v = [arg0.clone(), AB::Expr::ZERO, AB::Expr::ZERO, AB::Expr::ZERO];
            let open_or_pv: AB::Expr = op_open.clone() + op_pv.clone() + op_copy.clone();
            let sub_or_trans: AB::Expr = op_sub.clone() + op_trans.clone();
            let mut rhs_out = [
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
                AB::Expr::ZERO,
            ];
            for k in 0..D_EF {
                rhs_out[k] = open_or_pv.clone() * lhs[k].clone()
                    + sub_or_trans.clone() * sub_v[k].clone()
                    + op_const.clone() * const_v[k].clone()
                    + op_add.clone() * add_v[k].clone()
                    + op_neg.clone() * neg_v[k].clone()
                    + op_mul.clone() * mul_v[k].clone();
            }
            let active_slot: AB::Expr = if slot == 0 {
                c.is_dag_node.into()
            } else {
                l.s1_is_dag.into()
            };
            assert_ext_eq(&mut builder.when(active_slot.clone()), out.clone(), rhs_out);

            // Suppress node_lookups when this slot is inactive on this row
            builder
                .when(AB::Expr::ONE - active_slot)
                .assert_zero(l.node_lookups[slot]);

            let pid = AB::Expr::from_usize(slot);
            let (en_open_lhs, en_trans_rhs, en_pv, en_node_lhs, en_node_rhs, en_cstr) = if slot == 0
            {
                (
                    s0_open_lhs.clone(),
                    s0_trans_rhs.clone(),
                    op_pv.clone(),
                    s0_node_lhs.clone(),
                    s0_node_rhs.clone(),
                    is_cstr.clone(),
                )
            } else {
                (
                    l.s1_open_lhs.into(),
                    l.s1_trans_rhs.into(),
                    l.s1_pv.into(),
                    l.s1_node_lhs.into(),
                    l.s1_node_rhs.into(),
                    l.s1_cstr.into(),
                )
            };

            // 1. Column opening reads (op_open reads (arg0=kind, arg1=col, arg2=is_next);
            //    op_trans reads lhs=(PRE, arg1=sel_col, 0) and rhs=(PRE, arg2=last_col, 0))
            let mut open_l = Vec::with_capacity(5 + D_EF);
            open_l.push(pid.clone());
            open_l.push(sidx.clone());
            open_l.push(arg0.clone());
            open_l.push(arg1.clone());
            open_l.push(op_open.clone() * arg2.clone());
            open_l.extend(lhs.clone());
            self.col_open_bus.0.lookup_key(builder, open_l, en_open_lhs);

            let mut open_r = Vec::with_capacity(5 + D_EF);
            open_r.push(pid.clone());
            open_r.push(sidx.clone());
            open_r.push(AB::Expr::from_usize(OPEN_KIND_PRE));
            open_r.push(arg2.clone());
            open_r.push(AB::Expr::ZERO);
            open_r.extend(rhs.clone());
            self.col_open_bus
                .0
                .lookup_key(builder, open_r, en_trans_rhs);

            // 2. Public value reads (op_pv reads (air_idx, pv_idx=arg0, val=lhs[0]))
            self.child_pv_bus.0.lookup_key(
                builder,
                [pid.clone(), air_idx.clone(), arg0.clone(), lhs[0].clone()],
                en_pv,
            );

            // 3. Internal DAG operand lookups on DagNodeLookupBus
            let mut nl_l = Vec::with_capacity(3 + D_EF);
            nl_l.push(pid.clone());
            nl_l.push(sidx.clone());
            nl_l.push(arg0.clone());
            nl_l.extend(lhs);
            self.node_lookup_bus
                .0
                .lookup_key(builder, nl_l, en_node_lhs);

            let mut nl_r = Vec::with_capacity(3 + D_EF);
            nl_r.push(pid.clone());
            nl_r.push(sidx.clone());
            nl_r.push(arg1.clone());
            nl_r.extend(rhs);
            self.node_lookup_bus
                .0
                .lookup_key(builder, nl_r, en_node_rhs);

            // 4. Serve this DAG node's output value on DagNodeLookupBus
            let mut nl_out = Vec::with_capacity(3 + D_EF);
            nl_out.push(pid.clone());
            nl_out.push(sidx.clone());
            nl_out.push(node_idx.clone());
            nl_out.extend(out.clone());
            self.node_lookup_bus
                .0
                .add_key_with_lookups(builder, nl_out, l.node_lookups[slot]);

            // 5. Emit constraint value on DagCstrOutputBus when is_cstr == 1
            let mut cm = Vec::with_capacity(3 + D_EF);
            cm.push(pid);
            cm.push(sidx.clone());
            cm.push(cstr_idx.clone());
            cm.extend(out);
            self.cstr_out_bus.0.send(builder, cm, en_cstr);
        }
    }
}

/// Pure deterministic encoder `E(child_frame, layer_is_z1) -> RowMajorMatrix<F>`.
///
/// Explicitly normalizes `pre_commit` to zero before encoding so the output depends ONLY on
/// `frame(child)` and `layer_is_z1`, never on `pre_commit` or `vk_digest`.
pub fn encode_schedule(
    child_vk: &ZkVerifyingKey,
    layer_is_z1: bool,
    log_height: usize,
) -> Result<RowMajorMatrix<F>> {
    ensure!(
        (1..=26).contains(&log_height),
        "schedule log_height {log_height} out of range 1..=26"
    );
    let frame = frame_without_pre_commit(child_vk);
    frame.validate()?;
    let p = &frame.params;
    let num_whir_rounds = p.num_whir_rounds();
    ensure!(
        num_whir_rounds <= MAX_WHIR_ROUNDS_ENCODED,
        "num_whir_rounds {num_whir_rounds} exceeds MAX_WHIR_ROUNDS_ENCODED"
    );

    let mut rows: Vec<ScheduleCachedCols<F>> = Vec::new();

    // 1. Header row (row 0)
    let mut hdr = ScheduleCachedCols {
        is_header: F::ONE,
        ..Default::default()
    };
    hdr.p[0] = F::from_bool(layer_is_z1);
    hdr.p[1] = F::from_usize(p.n_max);
    hdr.p[2] = F::from_usize(p.m_stack);
    hdr.p[3] = F::from_usize(p.log_final);
    hdr.p[4] = F::from_usize(p.k_whir);
    hdr.p[5] = F::from_usize(p.log_blowup);
    hdr.p[6] = F::from_usize(num_whir_rounds);
    hdr.p[7] = F::from_usize(frame.airs.len());
    hdr.p[8] = F::from_usize(p.mask_queries);
    hdr.p[9] = F::from_usize(p.log_mask_domain);
    hdr.p[10] = F::from_usize(p.logup_pow_bits);
    hdr.p[11] = F::from_usize(p.mu_pow_bits);
    hdr.p[12] = F::from_usize(p.folding_pow_bits);
    hdr.p[13] = F::from_usize(p.query_pow_bits);
    hdr.p[14] = F::from_usize(p.base_pow_bits);
    hdr.p[15] = F::from_usize(frame.main_layout.width);
    hdr.p[16] = F::from_usize(frame.pre_layout.width);
    hdr.p[17] = F::from_usize(frame.fr_layout.width);
    for r in 0..num_whir_rounds {
        hdr.p[18 + r] = F::from_usize(p.round_queries[r]);
    }
    let total_masks = p.sumcheck_mask_lens().len() + (num_whir_rounds - 1);
    hdr.p[22] = F::from_usize(total_masks);
    let pub_pv_limbs = frame.public_pv_limb_count();
    hdr.p[23] = F::from_usize(pub_pv_limbs);
    hdr.p[24] = F::from_usize(public_stmt_trailer_pad(pub_pv_limbs));
    rows.push(hdr);

    // 2. Per-AIR metadata rows in sorted_order
    for (sidx, &air_idx) in frame.sorted_order.iter().enumerate() {
        let a = &frame.airs[air_idx];
        let mut r = ScheduleCachedCols {
            is_air_meta: F::ONE,
            ..Default::default()
        };
        r.p[0] = F::from_usize(sidx);
        r.p[1] = F::from_usize(air_idx);
        r.p[2] = F::from_usize(a.log_height);
        r.p[3] = F::from_usize(a.effective_live_height);
        r.p[4] = F::from_bool(a.need_rot);
        r.p[5] = F::from_usize(a.num_public_values);
        r.p[6] = F::from_usize(a.common_width);
        r.p[7] = F::from_usize(a.total_cached_width());
        r.p[8] = F::from_usize(a.pre_width());
        r.p[9] = F::from_usize(a.constraints.len());
        r.p[10] = F::from_usize(a.logup_groups.len());
        r.p[11] = F::from_usize(a.nodes.len());
        r.p[12] = F::from_usize(a.interactions.len());
        rows.push(r);
    }

    // 3. Per-DAG-node rows in sorted_order
    for (sidx, &air_idx) in frame.sorted_order.iter().enumerate() {
        let a = &frame.airs[air_idx];
        let cached_len = a.total_cached_width();
        let num_cached_parts = a.cached_widths.len();
        // Map node_idx -> primary constraint index; any duplicate references to the same node_idx
        // emit an explicit `op_copy` alias row so every constraint index `0..a.constraints.len()`
        // is emitted exactly once on `DagCstrOutputBus`.
        let mut cstr_for_node: Vec<Option<usize>> = vec![None; a.nodes.len()];
        let mut dup_cstrs: Vec<(usize, usize)> = Vec::new();
        for (ci, &cid) in a.constraints.iter().enumerate() {
            if cstr_for_node[cid].is_none() {
                cstr_for_node[cid] = Some(ci);
            } else {
                dup_cstrs.push((ci, cid));
            }
        }

        for (nidx, &node) in a.nodes.iter().enumerate() {
            let mut r = ScheduleCachedCols {
                is_dag_node: F::ONE,
                ..Default::default()
            };
            r.p[0] = F::from_usize(sidx);
            r.p[1] = F::from_usize(air_idx);
            r.p[2] = F::from_usize(nidx);
            match node {
                DagNode::Main { part, is_next, col } => {
                    r.op_open = F::ONE;
                    let kind = if part < num_cached_parts {
                        OPEN_KIND_PRE
                    } else {
                        OPEN_KIND_MAIN
                    };
                    r.p[3] = F::from_usize(kind);
                    r.p[4] = F::from_usize(col);
                    r.p[5] = F::from_bool(is_next);
                }
                DagNode::First => {
                    r.op_open = F::ONE;
                    r.p[3] = F::from_usize(OPEN_KIND_PRE);
                    r.p[4] = F::from_usize(cached_len + 1);
                    r.p[5] = F::ZERO;
                }
                DagNode::Last => {
                    r.op_open = F::ONE;
                    r.p[3] = F::from_usize(OPEN_KIND_PRE);
                    r.p[4] = F::from_usize(cached_len + 2);
                    r.p[5] = F::ZERO;
                }
                DagNode::Trans => {
                    r.op_trans = F::ONE; // PRE[cached_len] - PRE[cached_len + 2]
                    r.p[3] = F::from_usize(OPEN_KIND_PRE);
                    r.p[4] = F::from_usize(cached_len);
                    r.p[5] = F::from_usize(cached_len + 2);
                }
                DagNode::Public(pv_idx) => {
                    r.op_pv = F::ONE;
                    r.p[3] = F::from_usize(pv_idx);
                }
                DagNode::Const(val) => {
                    r.op_const = F::ONE;
                    r.p[3] = F::from_u32(val);
                }
                DagNode::Add(x, y) => {
                    r.op_add = F::ONE;
                    r.p[3] = F::from_usize(x);
                    r.p[4] = F::from_usize(y);
                }
                DagNode::Sub(x, y) => {
                    r.op_sub = F::ONE;
                    r.p[3] = F::from_usize(x);
                    r.p[4] = F::from_usize(y);
                }
                DagNode::Neg(x) => {
                    r.op_neg = F::ONE;
                    r.p[3] = F::from_usize(x);
                }
                DagNode::Mul(x, y) => {
                    r.op_mul = F::ONE;
                    r.p[3] = F::from_usize(x);
                    r.p[4] = F::from_usize(y);
                }
            }
            if let Some(ci) = cstr_for_node[nidx] {
                r.is_cstr = F::ONE;
                r.p[6] = F::from_usize(ci);
            }
            rows.push(r);
        }
        for (di, (ci, cid)) in dup_cstrs.into_iter().enumerate() {
            let mut r = ScheduleCachedCols {
                is_dag_node: F::ONE,
                op_copy: F::ONE,
                is_cstr: F::ONE,
                ..Default::default()
            };
            r.p[0] = F::from_usize(sidx);
            r.p[1] = F::from_usize(air_idx);
            r.p[2] = F::from_usize(a.nodes.len() + di);
            r.p[3] = F::from_usize(cid);
            r.p[6] = F::from_usize(ci);
            rows.push(r);
        }
    }

    // 4. Stacked slice rows across [main, pre, fr]
    let layouts = [&frame.main_layout, &frame.pre_layout, &frame.fr_layout];
    let mut global_t_idx = 0usize;
    let mut wrap_idx = 0usize;
    for (c_idx, layout) in layouts.iter().enumerate() {
        for &(sidx, col_in_air, slice) in &layout.sorted_cols {
            let a = &frame.airs[frame.sorted_order[sidx]];
            let mut r = ScheduleCachedCols {
                is_slice: F::ONE,
                ..Default::default()
            };
            r.p[0] = F::from_usize(c_idx);
            r.p[1] = F::from_usize(global_t_idx);
            r.p[2] = F::from_usize(sidx);
            r.p[3] = F::from_usize(col_in_air);
            r.p[4] = F::from_usize(slice.col_idx);
            r.p[5] = F::from_usize(slice.row_idx);
            r.p[6] = F::from_usize(slice.log_height);
            r.p[7] = F::from_bool(a.need_rot);
            r.p[8] = F::from_usize(a.effective_live_height);
            if c_idx == 0 && a.need_rot {
                r.p[9] = F::from_usize(wrap_idx);
                wrap_idx += 1;
            }
            rows.push(r);
            global_t_idx += 1;
        }
    }

    // 5. CommitmentDescriptor rows
    let initial_depth = p.m_stack + p.log_blowup - p.k_whir;
    let mut descs = vec![
        (
            0usize,
            0usize,
            p.k_whir,
            true,
            frame.main_layout.width,
            initial_depth,
        ),
        (0, 1, p.k_whir, false, frame.pre_layout.width, initial_depth),
        (0, 2, p.k_whir, true, frame.fr_layout.width, initial_depth),
    ];
    let mut log_rs = p.m_stack + p.log_blowup;
    for r in 0..(num_whir_rounds - 1) {
        log_rs -= 1;
        descs.push((1, r, p.k_whir, true, D_EF, log_rs - p.k_whir));
        descs.push((2, r, 0, true, D_EF, p.log_mask_domain));
    }
    descs.push((3, 0, 0, true, D_EF, log_rs - p.k_whir)); // fresh_main
    descs.push((
        4,
        0,
        0,
        true,
        D_EF * p.sumcheck_mask_lens().len(),
        p.log_mask_domain,
    )); // sumcheck_masks
    descs.push((4, 1, 0, true, D_EF * total_masks, p.log_mask_domain)); // fresh_masks
    for (major, minor, tree_k, has_salt, lw, depth) in descs {
        let mut r = ScheduleCachedCols {
            is_commit_desc: F::ONE,
            ..Default::default()
        };
        r.p[0] = F::from_usize(major);
        r.p[1] = F::from_usize(minor);
        r.p[2] = F::from_usize(tree_k);
        r.p[3] = F::from_bool(has_salt);
        r.p[4] = F::from_usize(lw);
        r.p[5] = F::from_usize(depth);
        rows.push(r);
    }

    // 6. LogUp interaction schedule rows
    for (sidx, &air_idx) in frame.sorted_order.iter().enumerate() {
        let a = &frame.airs[air_idx];
        for (gi, grp) in a.logup_groups.iter().enumerate() {
            let gl = grp.interaction_indices.len();
            for (pos, &ii) in grp.interaction_indices.iter().enumerate() {
                let it = &a.interactions[ii];
                let mut r = ScheduleCachedCols {
                    is_logup_item: F::ONE,
                    ..Default::default()
                };
                r.p[0] = F::from_usize(sidx);
                r.p[1] = F::from_usize(air_idx);
                r.p[2] = F::from_usize(gi);
                r.p[3] = F::from_usize(pos);
                r.p[4] = F::from_u16(it.bus);
                r.p[5] = F::from_usize(it.count);
                r.p[6] = F::from_usize(it.message.len());
                r.p[7] = F::from_bool(pos + 1 == gl);
                rows.push(r);
                for (mpos, &mnode) in it.message.iter().enumerate() {
                    let mut mr = ScheduleCachedCols {
                        is_logup_msg: F::ONE,
                        ..Default::default()
                    };
                    mr.p[0] = F::from_usize(sidx);
                    mr.p[1] = F::from_usize(gi);
                    mr.p[2] = F::from_usize(pos);
                    mr.p[3] = F::from_usize(mpos);
                    mr.p[4] = F::from_usize(mnode);
                    rows.push(mr);
                }
            }
        }
    }

    let target_h = 1usize << log_height;
    ensure!(
        rows.len() <= target_h,
        "encoded schedule has {} rows, exceeding fixed height 2^{log_height} = {target_h}",
        rows.len()
    );
    rows.resize(target_h, ScheduleCachedCols::default());

    let mut flat = Vec::with_capacity(target_h * SCHEDULE_CACHED_WIDTH);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_header,
            r.is_air_meta,
            r.is_dag_node,
            r.is_slice,
            r.is_commit_desc,
            r.is_logup_item,
            r.is_logup_msg,
            r.op_open,
            r.op_trans,
            r.op_pv,
            r.op_const,
            r.op_add,
            r.op_sub,
            r.op_neg,
            r.op_mul,
            r.op_copy,
            r.is_cstr,
        ]);
        flat.extend_from_slice(&r.p);
    }
    Ok(RowMajorMatrix::new(flat, SCHEDULE_CACHED_WIDTH))
}

/// Witness input for one child slot's DAG evaluation in `CachedScheduleDagAir`.
#[derive(Clone, Debug)]
pub struct ChildDagEvalWitness<'a> {
    pub public_values: &'a [Vec<F>],
    /// `(main_openings, pre_openings)` in `child_vk.sorted_order` (matching `ZkProof::column_openings`).
    pub column_openings: &'a [(Vec<EF>, Vec<EF>, Vec<EF>)],
    /// Extra external lookups on `(sidx, node_idx)` (e.g. from LogUp message/count reads).
    pub extra_node_lookups: &'a [Vec<usize>],
}

/// Generate the `common_main` trace for `CachedScheduleDagAir` matching `encode_schedule`.
pub fn generate_schedule_dag_trace(
    child_vk: &ZkVerifyingKey,
    cached_matrix: &RowMajorMatrix<F>,
    slot0: &ChildDagEvalWitness<'_>,
    slot1: Option<&ChildDagEvalWitness<'_>>,
    layer_mult: usize,
    meta_mults: &[usize],
) -> Result<(RowMajorMatrix<F>, [Vec<Vec<EF>>; 2])> {
    let h = cached_matrix.height();
    ensure!(
        cached_matrix.width() == SCHEDULE_CACHED_WIDTH,
        "unexpected cached width"
    );
    let slot1_en = slot1.is_some();

    // Evaluate all child AIR DAGs for each active slot using native `eval_dag_ef`
    let mut slot_vals: [Vec<Vec<EF>>; 2] = [Vec::new(), Vec::new()];
    let mut slot_lookups: [Vec<Vec<usize>>; 2] = [Vec::new(), Vec::new()];

    for (slot_idx, opt_w) in [Some(slot0), slot1].into_iter().enumerate() {
        let Some(w) = opt_w else { continue };
        ensure!(
            w.column_openings.len() == child_vk.sorted_order.len(),
            "slot {slot_idx}: column_openings len mismatch"
        );
        for (sidx, &air_idx) in child_vk.sorted_order.iter().enumerate() {
            let a = &child_vk.airs[air_idx];
            let cached_len = a.total_cached_width();
            let num_cached_parts = a.cached_widths.len();
            let (ref mo, ref po, _) = w.column_openings[sidx];
            let (mc, mn): (Vec<EF>, Vec<EF>) = if a.need_rot {
                mo.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])).unzip()
            } else {
                (mo.clone(), Vec::new())
            };
            let (pc, pn): (Vec<EF>, Vec<EF>) = if a.need_rot {
                po.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])).unzip()
            } else {
                (po.clone(), Vec::new())
            };
            let mut nvals = Vec::with_capacity(a.nodes.len());
            eval_dag_ef(
                &a.nodes,
                &w.public_values[air_idx],
                cached_len,
                num_cached_parts,
                &pc,
                &pn,
                &mc,
                &mn,
                &mut nvals,
            );
            // Count internal DAG node references + external lookups
            let mut counts = if sidx < w.extra_node_lookups.len() {
                w.extra_node_lookups[sidx].clone()
            } else {
                vec![0usize; a.nodes.len()]
            };
            ensure!(
                counts.len() == a.nodes.len(),
                "extra_node_lookups len mismatch"
            );
            for &node in &a.nodes {
                match node {
                    DagNode::Add(x, y) | DagNode::Sub(x, y) | DagNode::Mul(x, y) => {
                        counts[x] += 1;
                        counts[y] += 1;
                    }
                    DagNode::Neg(x) => {
                        counts[x] += 1;
                    }
                    _ => {}
                }
            }
            // Account for any duplicate constraint `op_copy` alias rows referencing original nodes
            let mut seen_cstr = vec![false; a.nodes.len()];
            for &cid in &a.constraints {
                if seen_cstr[cid] {
                    counts[cid] += 1;
                } else {
                    seen_cstr[cid] = true;
                }
            }
            slot_vals[slot_idx].push(nvals);
            slot_lookups[slot_idx].push(counts);
        }
    }

    let common_w = ScheduleDagCommonCols::<u8>::width();
    let mut flat = Vec::with_capacity(h * common_w);

    for r in 0..h {
        let crow =
            &cached_matrix.values[r * SCHEDULE_CACHED_WIDTH..(r + 1) * SCHEDULE_CACHED_WIDTH];
        let c: &ScheduleCachedCols<F> = crow.borrow();
        let mut row = ScheduleDagCommonCols::<F> {
            slot1_en: F::from_bool(slot1_en),
            meta_mult: F::from_usize(meta_mults.get(r).copied().unwrap_or(0)),
            ..Default::default()
        };
        if r == 0 {
            row.layer_mult = F::from_usize(layer_mult);
        }

        if c.is_dag_node == F::ONE {
            let sidx = c.p[0].as_canonical_u32() as usize;
            let air_idx = c.p[1].as_canonical_u32() as usize;
            let nidx = c.p[2].as_canonical_u32() as usize;
            let a = &child_vk.airs[air_idx];
            let is_copy = c.op_copy == F::ONE;

            let s0_open_lhs = c.op_open + c.op_trans;
            let s0_trans_rhs = c.op_trans;
            let s0_pv = c.op_pv;
            let s0_node_lhs = c.op_add + c.op_sub + c.op_neg + c.op_mul + c.op_copy;
            let s0_node_rhs = c.op_add + c.op_sub + c.op_mul;
            let is_cstr = c.is_cstr;

            if slot1_en {
                row.s1_is_dag = F::ONE;
                row.s1_open_lhs = s0_open_lhs;
                row.s1_trans_rhs = s0_trans_rhs;
                row.s1_pv = s0_pv;
                row.s1_node_lhs = s0_node_lhs;
                row.s1_node_rhs = s0_node_rhs;
                row.s1_cstr = is_cstr;
            }

            for (slot_idx, opt_w) in [Some(slot0), slot1].into_iter().enumerate() {
                let Some(w) = opt_w else { continue };
                let (ref mo, ref po, _) = w.column_openings[sidx];
                let cached_len = a.total_cached_width();
                let num_cached_parts = a.cached_widths.len();
                let read_open = |kind: usize, col: usize, is_next: bool| -> EF {
                    let slice = if kind == OPEN_KIND_PRE { po } else { mo };
                    if a.need_rot {
                        slice[2 * col + usize::from(is_next)]
                    } else {
                        slice[col]
                    }
                };
                let nvals = &slot_vals[slot_idx][sidx];
                let (lhs, rhs, out, lookups) = if is_copy {
                    let src = c.p[3].as_canonical_u32() as usize;
                    (nvals[src], EF::ZERO, nvals[src], 0usize)
                } else {
                    let node = a.nodes[nidx];
                    let (l, r) = match node {
                        DagNode::Main { part, is_next, col } => {
                            let kind = if part < num_cached_parts {
                                OPEN_KIND_PRE
                            } else {
                                OPEN_KIND_MAIN
                            };
                            (read_open(kind, col, is_next), EF::ZERO)
                        }
                        DagNode::First => {
                            (read_open(OPEN_KIND_PRE, cached_len + 1, false), EF::ZERO)
                        }
                        DagNode::Last => {
                            (read_open(OPEN_KIND_PRE, cached_len + 2, false), EF::ZERO)
                        }
                        DagNode::Trans => (
                            read_open(OPEN_KIND_PRE, cached_len, false),
                            read_open(OPEN_KIND_PRE, cached_len + 2, false),
                        ),
                        DagNode::Public(pv_idx) => {
                            (EF::from(w.public_values[air_idx][pv_idx]), EF::ZERO)
                        }
                        DagNode::Const(_) => (EF::ZERO, EF::ZERO),
                        DagNode::Add(x, y) | DagNode::Sub(x, y) | DagNode::Mul(x, y) => {
                            (nvals[x], nvals[y])
                        }
                        DagNode::Neg(x) => (nvals[x], EF::ZERO),
                    };
                    (l, r, nvals[nidx], slot_lookups[slot_idx][sidx][nidx])
                };
                row.lhs[slot_idx] = ef_to_array(lhs);
                row.rhs[slot_idx] = ef_to_array(rhs);
                row.mul_val[slot_idx] = ef_to_array(lhs * rhs);
                row.out[slot_idx] = ef_to_array(out);
                row.node_lookups[slot_idx] = F::from_usize(lookups);
            }
        }

        flat.extend_from_slice(&[row.slot1_en, row.meta_mult, row.layer_mult]);
        for s in 0..2 {
            flat.extend_from_slice(&row.lhs[s]);
        }
        for s in 0..2 {
            flat.extend_from_slice(&row.rhs[s]);
        }
        for s in 0..2 {
            flat.extend_from_slice(&row.mul_val[s]);
        }
        for s in 0..2 {
            flat.extend_from_slice(&row.out[s]);
        }
        flat.extend_from_slice(&row.node_lookups);
        flat.extend_from_slice(&[
            row.s1_is_dag,
            row.s1_open_lhs,
            row.s1_trans_rhs,
            row.s1_pv,
            row.s1_node_lhs,
            row.s1_node_rhs,
            row.s1_cstr,
        ]);
    }
    Ok((RowMajorMatrix::new(flat, common_w), slot_vals))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::{
        air_builders::PartitionedAirBuilder,
        interaction::{BusIndex, InteractionBuilder},
        AirRef, BaseAirWithPublicValues, PartitionedBaseAir,
    };
    use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_ef, random_f},
        Circuit, Engine, ZkSwirlEngine,
    };

    use super::*;

    struct SampleChildAir;
    impl BaseAir<F> for SampleChildAir {
        fn width(&self) -> usize {
            2
        }
    }
    impl BaseAirWithPublicValues<F> for SampleChildAir {
        fn num_public_values(&self) -> usize {
            1
        }
    }
    impl PartitionedBaseAir<F> for SampleChildAir {}
    impl<AB: InteractionBuilder<F = F> + PartitionedAirBuilder + AirBuilderWithPublicValues> Air<AB>
        for SampleChildAir
    {
        fn eval(&self, b: &mut AB) {
            let (c0, c1, n0) = {
                let main = b.common_main();
                let cur = main.row_slice(0).unwrap();
                let nxt = main.row_slice(1).unwrap();
                (cur[0], cur[1], nxt[0])
            };
            let pv0: AB::Expr = b.public_values()[0].into();
            b.assert_zero(c0.into() * c1.into() - pv0);
            b.when_first_row().assert_zero(c0 - AB::Expr::ONE);
            b.when_transition().assert_zero(n0 - c0);
            b.when_last_row().assert_zero(n0 - c0);
            b.push_interaction(0 as BusIndex, [c0.into()], AB::Expr::ONE, 1);
            b.push_interaction(0 as BusIndex, [c0.into()], -AB::Expr::ONE, 1);
        }
    }

    #[test]
    fn test_encode_schedule_ignores_pre_commit_and_eval_matches_native_two_slots() {
        let circuit = Circuit {
            airs: vec![Arc::new(SampleChildAir)],
            log_heights: vec![2],
            cached: vec![],
        };
        let (_, vk1) = ZkSwirlEngine::keygen(&circuit).expect("keygen");
        let mut vk2 = vk1.clone();
        vk2.pre_commit = [42u32; 8];

        // Pure frame invariance: changing pre_commit does NOT change E(frame, bit)!
        let e1 = encode_schedule(&vk1, false, 8).expect("encode 1");
        let e2 = encode_schedule(&vk2, false, 8).expect("encode 2");
        assert_eq!(e1.values, e2.values);
        let e_z1 = encode_schedule(&vk1, true, 8).expect("encode z1");
        assert_ne!(e1.values, e_z1.values);

        // Evaluate 2 distinct child slots simultaneously and verify EVERY AIR 3 constraint!
        let mut rng = os_rng().expect("os rng");
        let make_openings = |rng: &mut _| {
            let a = &vk1.airs[0];
            let m_len = if a.need_rot {
                2 * a.common_width
            } else {
                a.common_width
            };
            let p_len = if a.need_rot {
                2 * a.pre_width()
            } else {
                a.pre_width()
            };
            let f_len = a.fr_base_width();
            let mo: Vec<EF> = (0..m_len).map(|_| random_ef(rng)).collect();
            let po: Vec<EF> = (0..p_len).map(|_| random_ef(rng)).collect();
            let fro: Vec<EF> = (0..f_len).map(|_| random_ef(rng)).collect();
            (vec![vec![random_f(rng)]], vec![(mo, po, fro)])
        };
        let (pv0, op0) = make_openings(&mut rng);
        let (pv1, op1) = make_openings(&mut rng);

        let air = CachedScheduleDagAir {
            layer_flag_bus: LayerFlagBus::new(0),
            child_enable_bus: ChildEnableBus::new(1),
            header_bus: ScheduleHeaderBus::new(2),
            air_meta_bus: ScheduleAirMetaBus::new(3),
            slice_bus: ScheduleSliceBus::new(4),
            commit_desc_bus: ScheduleCommitDescBus::new(5),
            logup_item_bus: ScheduleLogUpItemBus::new(6),
            logup_msg_bus: ScheduleLogUpMsgBus::new(7),
            node_lookup_bus: DagNodeLookupBus::new(8),
            col_open_bus: ColumnOpeningLookupBus::new(9),
            child_pv_bus: ChildPvLookupBus::new(10),
            cstr_out_bus: DagCstrOutputBus::new(11),
        };
        let air_ref: AirRef<vlean_zk_prove::SC> = Arc::new(air);
        let h = e1.height();
        let air_vk =
            extract_air_vk(3, &air_ref, h, h, (2 * h).max(128), Some(&e1)).expect("extract");

        for binary in [true, false] {
            let w0 = ChildDagEvalWitness {
                public_values: &pv0,
                column_openings: &op0,
                extra_node_lookups: &[],
            };
            let w1 = ChildDagEvalWitness {
                public_values: &pv1,
                column_openings: &op1,
                extra_node_lookups: &[],
            };
            let (common, _) = generate_schedule_dag_trace(
                &vk1,
                &e1,
                &w0,
                if binary { Some(&w1) } else { None },
                2,
                &[],
            )
            .expect("trace");

            for r in 0..h {
                let vals = eval_row_base_raw(
                    &air_vk,
                    &e1.values,
                    &common.values,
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
                        "binary={binary}: constraint {ci} failed at row {r}"
                    );
                }
            }
        }
    }
}
