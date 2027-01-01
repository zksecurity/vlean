//! Phase 0–3 ZK-SWIRL verifier conductor AIR (`ZkHeaderAndOpeningsAir`, AIR 25).
//!
//! Authenticates all child-proof transcript events from `tidx = 0` through WHIR `mu` using only
//! 4 `TranscriptBus` slots per row:
//! - Mode 0 (`m_init`, steps `0..=5`): binds `ChildKeyBus` (`vk_digest`, `pre_commit`),
//!   `ScheduleHeaderBus`, and `common_main_commit`.
//! - Mode 1 (`m_pv`): observes per-AIR `log_height` and `public_values` in `sorted_order`, serves
//!   `ChildPvLookupBus`, and sums `total_slices`.
//! - Mode 2 (`m_p12`, steps `0..=7`): checks LogUp PoW (`PowerCheckerBus` + `RightShiftBus`),
//!   draws `(alpha, beta)` and serves `LogUpChallengesBus`, observes `fraction_commit` and
//!   `sumcheck_masks_commit`.
//! - Mode 3 (`m_xi`): draws `xi[0..n_max]` and serves `ChallengeVecLookupBus(VEC_XI)`.
//! - Mode 4 (`m_zc_hdr`, steps `0..=5`): draws `(gamma_cstr, gamma_rg, lambda_logup, mu_air)`,
//!   receives `ZeroCheckFAtRBus`, observes `libra_g`, draws `lambda_g`, receives
//!   `LibraZeroCheckEndBus`, and jumps `tidx` past the `n_max` Libra sumcheck rounds.
//! - Mode 5 (`m_open`): streams all `column_openings` in wire order `(mo, po, fro)`, serves
//!   `ColumnOpeningLookupBus`, reconstructs `fr_r` onto `LogUpFractionInputBus`, and computes
//!   `raw_stack_target` via the 3-accumulator streaming identity with zero reordering table.
//! - Mode 6 (`m_p3`, steps `0..=7`): authenticates `lambda_stack`, combines the 3 accumulators
//!   into `raw_stack_target`, draws `(gamma_wrap, lambda_wrap)`, observes `stacking_mu_tilde`,
//!   draws `eps_stack` (`StackingEndBus`), checks `mu` PoW, draws `mu` (`StackingQOutputBus`),
//!   and hands Phase 4 state + all 4 authenticated commits to `ZkWhirDriverAir` on `Phase3To4Bus`.
//!
//! 100% parameter-independent of child VK dimensions (`frame(Z1) == frame(Z)`), max degree <= 3.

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
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{Digest, DIGEST_SIZE, DOM_STMT, D_EF, EF, F};

use crate::{
    assert_ext_eq, ef_to_array,
    eq_eval::{ChallengeVecLookupBus, VEC_XI},
    ext_add, ext_mul,
    libra_zerocheck::LibraZeroCheckEndBus,
    logup_group::LogUpFractionInputBus,
    schedule_dag::{
        ChildEnableBus, ChildPvLookupBus, ColumnOpeningLookupBus, ScheduleAirMetaBus,
        ScheduleHeaderBus, OPEN_KIND_MAIN, OPEN_KIND_PRE, SCHEDULE_HEADER_LEN,
    },
    stacking_wrap::StackingEndBus,
    z_frame::ChildKeyBus,
    zk_phase1::{LogUpChallengesBus, ZeroCheckFAtRBus},
    zk_stacking_q::StackingQOutputBus,
    BABYBEAR_EXT_W,
};

/// Bus handing Phase 4 state and all four Phase 0–1 authenticated commitments from
/// `ZkHeaderAndOpeningsAir` to `ZkWhirDriverAir`:
/// `(proof_idx, tidx_whir_start, common_main_commit[8], pre_commit[8], fraction_commit[8],
/// sumcheck_masks_commit[8], whir_claim[4], mu[4], mu_pow_pre[4], mu_pow_fr[4], libra_g[4],
/// g_r_target[4], stacking_mu_tilde[4], h_u_target[4])`.
#[derive(Clone, Copy, Debug)]
pub struct Phase3To4Bus(pub PermutationCheckBus);
impl Phase3To4Bus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZkHeaderAndOpeningsCols<T> {
    pub is_valid: T,
    /// Constant across the entire table, bound on row 0 via `ChildEnableBus`.
    pub slot1_en: T,
    pub proof_idx: T,
    pub tidx: T,

    /// Mutually exclusive mode booleans (sum == `is_valid`):
    pub m_init: T,
    pub m_pv: T,
    pub m_pub_pad: T,
    pub m_salt_main: T,
    pub m_p12: T,
    pub m_xi: T,
    pub m_zc_hdr: T,
    pub m_open: T,
    pub m_p3: T,

    /// Intra-mode step index and one-hot selector `step_oh[0..8]` for fixed-step modes
    /// (`m_init`, `m_pub_pad`, `m_salt_main`, `m_p12`, `m_zc_hdr`, `m_p3`).
    pub step: T,
    pub step_oh: [T; 8],
    /// Constant one-hot selector for keyed `pub_pad_len = hdr_p[24] in 0..=7`.
    pub pad_oh: [T; 8],
    pub is_mode_last: T,
    pub is_proof_last: T,
    pub is_cont_proof: T,
    /// Cached degree-2 helper indicators keeping every arithmetic gate strictly <= degree 3.
    pub is_init_0: T,
    pub is_pow_obs: T,
    pub is_pow_smp: T,
    pub pow_check_en: T,
    pub is_p12_3: T,
    pub is_p3_0: T,
    pub is_p3_1: T,

    /// 4-slot transcript consumer on every row
    pub tx_en: [T; D_EF],
    pub tx_sample: T,
    pub tx_val: [T; D_EF],
    /// Multiplicity for `ChildPvLookupBus`, `LogUpChallengesBus`, `ChallengeVecLookupBus`, or `ColumnOpeningLookupBus`.
    pub lookup_mult: T,

    /// Cached header scalars carried across the proof (authenticated on `is_init_0` via `ScheduleHeaderBus`)
    pub hdr_p: [T; SCHEDULE_HEADER_LEN],
    pub total_cols: T,
    pub total_slices: T,
    pub tidx_stack_open: T,

    /// PoW check helpers (active on `is_pow_obs` / `is_pow_smp`)
    pub pow_active: T,
    pub pow_bits: T,
    pub pow_hi: T,
    pub pow2_bits: T,

    /// Per-AIR iteration state shared by `m_pv` and `m_open`
    pub sidx: T,
    pub air_idx: T,
    pub log_h: T,
    pub h_eff: T,
    pub need_rot: T,
    pub num_pvs: T,
    pub common_w: T,
    pub cached_w: T,
    pub pre_w: T,
    pub num_cstrs: T,
    pub num_groups: T,
    pub num_nodes: T,
    pub num_interactions: T,

    /// `m_pv` sub-state
    pub is_logh_row: T,
    pub is_pv_row: T,
    pub pv_idx: T,
    pub is_air_pv_last: T,

    /// `m_open` sub-state: one-hot `open_is_main`, `open_is_pre`, `open_is_fr` (sum == `m_open`)
    pub open_is_main: T,
    pub open_is_pre: T,
    pub open_is_fr: T,
    pub open_kind: T,
    pub col_idx: T,
    pub is_next: T,
    pub is_air_open_first: T,
    pub is_air_open_last: T,
    pub is_kind_last: T,
    /// `1` iff this opening row advances `pow_m`/`pow_p` (`is_next == need_rot` on main/pre)
    pub adv_col_pow: T,
    /// One-hot `fr_sub[0..4]` for `col_idx % 4` when `open_is_fr == 1`, plus group index `fr_gi`
    pub fr_sub: [T; D_EF],
    pub fr_gi: T,
    pub prev_fr_r: [T; D_EF],
    pub fr_r_acc: [T; D_EF],

    /// Authenticated commits carried constant across the proof
    pub vk_digest: [T; DIGEST_SIZE],
    pub pre_commit: [T; DIGEST_SIZE],
    pub common_main_commit: [T; DIGEST_SIZE],
    pub fraction_commit: [T; DIGEST_SIZE],
    pub sumcheck_masks_commit: [T; DIGEST_SIZE],

    /// Phase 1–3 scalar EF values carried constant across the proof
    pub alpha: [T; D_EF],
    pub gamma_cstr: [T; D_EF],
    pub gamma_rg: [T; D_EF],
    pub lambda_logup: [T; D_EF],
    pub mu_air: [T; D_EF],
    pub f_at_r: [T; D_EF],
    pub libra_g: [T; D_EF],
    pub g_r_target: [T; D_EF],

    /// 3-accumulator streaming state for `raw_stack_target`
    pub lambda_stack: [T; D_EF],
    pub lambda_sq: [T; D_EF],
    pub cur_pow: [T; D_EF],
    pub eff_pow: [T; D_EF],
    pub prev_acc_m: [T; D_EF],
    pub acc_m: [T; D_EF],
    pub prev_pow_m: [T; D_EF],
    pub pow_m: [T; D_EF],
    pub prev_acc_p: [T; D_EF],
    pub acc_p: [T; D_EF],
    pub prev_pow_p: [T; D_EF],
    pub pow_p: [T; D_EF],
    pub prev_acc_f: [T; D_EF],
    pub acc_f: [T; D_EF],
    pub prev_pow_f: [T; D_EF],
    pub pow_f: [T; D_EF],
    pub pf_comb: [T; D_EF],
    pub raw_stack_target: [T; D_EF],

    /// Phase 3 end values carried constant across the proof
    pub gamma_wrap: [T; D_EF],
    pub lambda_wrap: [T; D_EF],
    pub stacking_mu_tilde: [T; D_EF],
    pub qw_at_u: [T; D_EF],
    pub h_u_target: [T; D_EF],
    pub mu_pow_pre: [T; D_EF],
    pub mu_pow_fr: [T; D_EF],
    pub whir_claim: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct ZkHeaderAndOpeningsAir {
    pub child_enable_bus: ChildEnableBus,
    pub header_bus: ScheduleHeaderBus,
    pub air_meta_bus: ScheduleAirMetaBus,
    pub child_key_bus: ChildKeyBus,
    pub transcript_bus: TranscriptBus,
    pub pow_bus: PowerCheckerBus,
    pub exp_bits_len_bus: ExpBitsLenBus,
    pub right_shift_bus: RightShiftBus,
    pub child_pv_bus: ChildPvLookupBus,
    pub logup_challenges_bus: LogUpChallengesBus,
    pub challenge_vec_bus: ChallengeVecLookupBus,
    pub col_open_bus: ColumnOpeningLookupBus,
    pub logup_fr_bus: LogUpFractionInputBus,
    pub zc_f_at_r_bus: ZeroCheckFAtRBus,
    pub libra_end_bus: LibraZeroCheckEndBus,
    pub stacking_end_bus: StackingEndBus,
    pub stacking_q_out_bus: StackingQOutputBus,
    pub phase3_to_4_bus: Phase3To4Bus,
}

impl BaseAir<F> for ZkHeaderAndOpeningsAir {
    fn width(&self) -> usize {
        ZkHeaderAndOpeningsCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkHeaderAndOpeningsAir {}
impl PartitionedBaseAir<F> for ZkHeaderAndOpeningsAir {}

/// Degree-1 multiplication of `v: [E; 4]` by basis element `X^k` in `F[X]/(X^4 - 11)`.
fn mul_by_basis<E: PrimeCharacteristicRing>(v: [E; D_EF], k: usize) -> [E; D_EF] {
    let w = E::from_u32(BABYBEAR_EXT_W);
    let [v0, v1, v2, v3] = v;
    match k {
        0 => [v0, v1, v2, v3],
        1 => [w * v3, v0, v1, v2],
        2 => [w.clone() * v2, w * v3, v0, v1],
        3 => [w.clone() * v1, w.clone() * v2, w * v3, v0],
        _ => unreachable!(),
    }
}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkHeaderAndOpeningsAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZkHeaderAndOpeningsCols<AB::Var> = (*loc).borrow();
            let nr: &ZkHeaderAndOpeningsCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.slot1_en,
            l.proof_idx,
            l.m_init,
            l.m_pv,
            l.m_pub_pad,
            l.m_salt_main,
            l.m_p12,
            l.m_xi,
            l.m_zc_hdr,
            l.m_open,
            l.m_p3,
            l.is_mode_last,
            l.is_proof_last,
            l.is_cont_proof,
            l.is_init_0,
            l.is_pow_obs,
            l.is_pow_smp,
            l.pow_check_en,
            l.is_p12_3,
            l.is_p3_0,
            l.is_p3_1,
            l.tx_sample,
            l.pow_active,
            l.need_rot,
            l.is_logh_row,
            l.is_pv_row,
            l.is_air_pv_last,
            l.open_is_main,
            l.open_is_pre,
            l.open_is_fr,
            l.is_next,
            l.is_air_open_first,
            l.is_air_open_last,
            l.is_kind_last,
            l.adv_col_pow,
        ] {
            builder.assert_bool(bit);
        }
        for k in 0..8 {
            builder.assert_bool(l.step_oh[k]);
            builder.assert_bool(l.pad_oh[k]);
        }
        for k in 0..D_EF {
            builder.assert_bool(l.tx_en[k]);
            builder.assert_bool(l.fr_sub[k]);
        }

        // Constant slot1_en bound on row 0 via ChildEnableBus
        builder.when_transition().assert_eq(n.slot1_en, l.slot1_en);
        self.child_enable_bus.0.lookup_key(
            builder,
            [l.slot1_en.into()],
            l.is_init_0 * (AB::Expr::ONE - l.proof_idx),
        );

        // Modes partition is_valid; one-hot step_oh partitions fixed-step modes
        let mode_sum: AB::Expr = l.m_init
            + l.m_pv
            + l.m_pub_pad
            + l.m_salt_main
            + l.m_p12
            + l.m_xi
            + l.m_zc_hdr
            + l.m_open
            + l.m_p3;
        builder.assert_eq(mode_sum, l.is_valid);
        let m_fixed: AB::Expr =
            l.m_init + l.m_pub_pad + l.m_salt_main + l.m_p12 + l.m_zc_hdr + l.m_p3;
        let mut oh_sum = AB::Expr::ZERO;
        let mut oh_val = AB::Expr::ZERO;
        for k in 0..8 {
            oh_sum += l.step_oh[k].into();
            oh_val += l.step_oh[k] * AB::Expr::from_usize(k);
        }
        builder.assert_eq(oh_sum, m_fixed.clone());
        builder.assert_eq(oh_val, m_fixed * l.step);

        // Degree-2 helper indicators
        builder.assert_eq(l.is_init_0, l.m_init * l.step_oh[0]);
        builder.assert_eq(l.is_pow_obs, l.m_p12 * l.step_oh[0] + l.m_p3 * l.step_oh[5]);
        builder.assert_eq(l.is_pow_smp, l.m_p12 * l.step_oh[1] + l.m_p3 * l.step_oh[6]);
        builder.assert_eq(l.pow_check_en, l.is_pow_smp * l.pow_active);
        builder.assert_eq(l.is_p12_3, l.m_p12 * l.step_oh[3]);
        builder.assert_eq(l.is_p3_0, l.m_p3 * l.step_oh[0]);
        builder.assert_eq(l.is_p3_1, l.m_p3 * l.step_oh[1]);
        builder.assert_eq(l.is_proof_last, l.m_p3 * l.step_oh[7]);
        builder.when(l.is_mode_last).assert_one(l.is_valid);
        builder.assert_eq(l.is_cont_proof, l.is_valid * (AB::Expr::ONE - l.is_init_0));

        // Proof 0 starts at row 0; proof boundary state machine enforces exact slot1_en count
        builder.when_first_row().assert_one(l.is_init_0);
        builder.when_first_row().assert_zero(l.proof_idx);
        builder.when_first_row().assert_zero(l.is_cont_proof);

        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_one(l.is_valid);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_zero(l.is_proof_last);
        builder
            .when_transition()
            .when(n.is_cont_proof)
            .assert_eq(n.proof_idx, l.proof_idx);

        let end_p0 = l.is_proof_last * (AB::Expr::ONE - l.proof_idx);
        builder
            .when_transition()
            .when(end_p0.clone())
            .assert_eq(n.is_init_0, l.slot1_en);
        builder
            .when_transition()
            .when(end_p0.clone())
            .assert_eq(n.is_valid, l.slot1_en);
        builder
            .when_transition()
            .when(end_p0)
            .assert_eq(n.proof_idx, l.slot1_en);

        let end_p1 = l.is_proof_last * l.proof_idx;
        builder
            .when_transition()
            .when(end_p1)
            .assert_zero(n.is_valid);
        builder
            .when_transition()
            .when(AB::Expr::ONE - l.is_valid)
            .assert_zero(n.is_valid);
        builder
            .when_transition()
            .when(l.is_valid - l.is_proof_last)
            .assert_one(n.is_cont_proof);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_proof_last);
        builder
            .when_last_row()
            .when(l.slot1_en)
            .assert_zero(l.is_valid * (AB::Expr::ONE - l.proof_idx));

        // Carry all proof-level constants across n.is_cont_proof
        for k in 0..SCHEDULE_HEADER_LEN {
            builder
                .when_transition()
                .when(n.is_cont_proof)
                .assert_eq(n.hdr_p[k], l.hdr_p[k]);
        }
        for k in 0..8 {
            builder
                .when_transition()
                .when(n.is_cont_proof)
                .assert_eq(n.pad_oh[k], l.pad_oh[k]);
        }
        for (nv, lv) in [
            (n.total_cols, l.total_cols),
            (n.tidx_stack_open, l.tidx_stack_open),
        ] {
            builder
                .when_transition()
                .when(n.is_cont_proof)
                .assert_eq(nv, lv);
        }
        for k in 0..DIGEST_SIZE {
            for (nv, lv) in [
                (n.vk_digest[k], l.vk_digest[k]),
                (n.pre_commit[k], l.pre_commit[k]),
                (n.common_main_commit[k], l.common_main_commit[k]),
                (n.fraction_commit[k], l.fraction_commit[k]),
                (n.sumcheck_masks_commit[k], l.sumcheck_masks_commit[k]),
            ] {
                builder
                    .when_transition()
                    .when(n.is_cont_proof)
                    .assert_eq(nv, lv);
            }
        }
        for (na, la) in [
            (n.alpha, l.alpha),
            (n.gamma_cstr, l.gamma_cstr),
            (n.gamma_rg, l.gamma_rg),
            (n.lambda_logup, l.lambda_logup),
            (n.mu_air, l.mu_air),
            (n.f_at_r, l.f_at_r),
            (n.libra_g, l.libra_g),
            (n.g_r_target, l.g_r_target),
            (n.lambda_stack, l.lambda_stack),
            (n.lambda_sq, l.lambda_sq),
            (n.pf_comb, l.pf_comb),
            (n.raw_stack_target, l.raw_stack_target),
            (n.gamma_wrap, l.gamma_wrap),
            (n.lambda_wrap, l.lambda_wrap),
            (n.stacking_mu_tilde, l.stacking_mu_tilde),
            (n.qw_at_u, l.qw_at_u),
            (n.h_u_target, l.h_u_target),
            (n.mu_pow_pre, l.mu_pow_pre),
            (n.mu_pow_fr, l.mu_pow_fr),
            (n.whir_claim, l.whir_claim),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(n.is_cont_proof),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        let n_max: AB::Expr = l.hdr_p[1].into();
        let m_stack: AB::Expr = l.hdr_p[2].into();
        let num_airs: AB::Expr = l.hdr_p[7].into();
        let logup_pow_bits: AB::Expr = l.hdr_p[10].into();
        let mu_pow_bits: AB::Expr = l.hdr_p[11].into();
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
        let row_tx_cnt: AB::Expr = l.tx_en[0] + l.tx_en[1] + l.tx_en[2] + l.tx_en[3];

        // =========================================================================
        // Mode 0 (`m_init`, steps 0..=3): vk_digest, pre_commit + bind keyed pad_oh
        // =========================================================================
        builder.when(l.is_init_0).assert_zero(l.tidx);
        builder.when(l.is_init_0).assert_zero(l.total_slices);
        builder
            .when(l.is_init_0)
            .assert_eq(l.total_cols, l.hdr_p[15] + l.hdr_p[16] + l.hdr_p[17]);
        let mut pad_oh_sum = AB::Expr::ZERO;
        let mut pad_oh_val = AB::Expr::ZERO;
        for k in 0..8 {
            pad_oh_sum += l.pad_oh[k].into();
            pad_oh_val += l.pad_oh[k] * AB::Expr::from_usize(k);
        }
        builder.when(l.is_init_0).assert_one(pad_oh_sum);
        builder.when(l.is_init_0).assert_eq(pad_oh_val, l.hdr_p[24]);
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.lambda_sq.map(Into::into),
            ext_mul(
                l.lambda_stack.map(Into::into),
                l.lambda_stack.map(Into::into),
            ),
        );
        for k in 0..D_EF {
            builder.when(l.m_init).assert_one(l.tx_en[k]);
        }
        builder.when(l.m_init).assert_zero(l.tx_sample);
        builder
            .when(l.m_init)
            .assert_eq(l.tidx, l.step * AB::Expr::from_u32(4));
        builder
            .when(l.m_init)
            .assert_eq(l.is_mode_last, l.step_oh[3]);
        builder
            .when(l.m_init)
            .assert_zero(l.step_oh[4] + l.step_oh[5] + l.step_oh[6] + l.step_oh[7]);
        for k in 0..D_EF {
            builder
                .when(l.m_init * l.step_oh[0])
                .assert_eq(l.tx_val[k], l.vk_digest[k]);
            builder
                .when(l.m_init * l.step_oh[1])
                .assert_eq(l.tx_val[k], l.vk_digest[4 + k]);
            builder
                .when(l.m_init * l.step_oh[2])
                .assert_eq(l.tx_val[k], l.pre_commit[k]);
            builder
                .when(l.m_init * l.step_oh[3])
                .assert_eq(l.tx_val[k], l.pre_commit[4 + k]);
        }
        let cont_init = l.m_init * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_init.clone())
            .assert_one(n.m_init);
        builder
            .when_transition()
            .when(cont_init)
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        let exit_init = l.m_init * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_one(n.m_pv);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_one(n.is_logh_row);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_zero(n.sidx);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_eq(n.tidx, AB::Expr::from_u32(16));
        builder
            .when_transition()
            .when(exit_init)
            .assert_zero(n.total_slices);

        // =========================================================================
        // Mode 1 (`m_pv`): sorted per-AIR log_height & public_values + total_slices
        // =========================================================================
        builder.assert_eq(l.is_logh_row + l.is_pv_row, l.m_pv);
        builder.when(l.m_pv).assert_one(l.tx_en[0]);
        for k in 1..D_EF {
            builder.when(l.m_pv).assert_zero(l.tx_en[k]);
        }
        builder.when(l.m_pv).assert_zero(l.tx_sample);
        builder.when(l.is_logh_row).assert_eq(l.tx_val[0], l.log_h);
        builder.when(l.is_logh_row).assert_zero(l.pv_idx);
        builder.when(l.is_air_pv_last).assert_one(l.m_pv);
        builder
            .when(l.is_logh_row * l.is_air_pv_last)
            .assert_zero(l.num_pvs);
        builder
            .when(l.is_pv_row * l.is_air_pv_last)
            .assert_eq(l.pv_idx + AB::Expr::ONE, l.num_pvs);
        builder
            .when(l.m_pv * l.is_mode_last)
            .assert_one(l.is_air_pv_last);
        builder
            .when(l.m_pv * l.is_mode_last)
            .assert_eq(l.sidx + AB::Expr::ONE, num_airs.clone());

        let slices_inc: AB::Expr = l.common_w + l.pre_w + AB::Expr::from_u32(4) * l.num_groups;
        let cont_air_pv = l.m_pv - l.is_air_pv_last;
        builder
            .when_transition()
            .when(cont_air_pv.clone())
            .assert_one(n.is_pv_row);
        for (nv, lv) in [
            (n.sidx, l.sidx),
            (n.air_idx, l.air_idx),
            (n.num_pvs, l.num_pvs),
        ] {
            builder
                .when_transition()
                .when(cont_air_pv.clone())
                .assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(cont_air_pv.clone())
            .assert_eq(n.tidx, l.tidx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_air_pv.clone())
            .assert_eq(n.pv_idx, l.pv_idx + l.is_pv_row);
        builder.when_transition().when(cont_air_pv).assert_eq(
            n.total_slices,
            l.total_slices + l.is_logh_row * slices_inc.clone(),
        );

        let next_air_pv = l.is_air_pv_last - l.m_pv * l.is_mode_last;
        builder
            .when_transition()
            .when(next_air_pv.clone())
            .assert_one(n.is_logh_row);
        builder
            .when_transition()
            .when(next_air_pv.clone())
            .assert_eq(n.sidx, l.sidx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(next_air_pv.clone())
            .assert_eq(n.tidx, l.tidx + AB::Expr::ONE);
        builder.when_transition().when(next_air_pv).assert_eq(
            n.total_slices,
            l.total_slices + l.is_logh_row * slices_inc.clone(),
        );

        let exit_pv = l.m_pv * l.is_mode_last;
        // Exact integer PV limb count check against keyed hdr_p[23] = L_pv
        builder
            .when(exit_pv.clone())
            .assert_eq(l.tidx + AB::Expr::ONE, AB::Expr::from_u32(16) + l.hdr_p[23]);
        builder
            .when_transition()
            .when(exit_pv.clone())
            .assert_one(n.m_pub_pad);
        builder
            .when_transition()
            .when(exit_pv.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_pv.clone())
            .assert_eq(n.tidx, l.tidx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(exit_pv.clone())
            .assert_eq(n.total_slices, l.total_slices + l.is_logh_row * slices_inc);
        // Carry total_slices unchanged outside m_pv
        builder
            .when_transition()
            .when(n.is_cont_proof - n.m_pv - exit_pv)
            .assert_eq(n.total_slices, l.total_slices);

        // =========================================================================
        // Mode 1b (`m_pub_pad`, 1..=3 rows): injective [DOM_STMT, L_pv, 0..0] trailer
        // =========================================================================
        let pad_1row: AB::Expr = l.pad_oh[0] + l.pad_oh[1] + l.pad_oh[2];
        let pad_2row: AB::Expr = l.pad_oh[3] + l.pad_oh[4] + l.pad_oh[5] + l.pad_oh[6];
        let pad_3row: AB::Expr = l.pad_oh[7].into();
        builder.when(l.m_pub_pad).assert_zero(l.tx_sample);
        builder
            .when(l.m_pub_pad)
            .assert_zero(l.step_oh[3] + l.step_oh[4] + l.step_oh[5] + l.step_oh[6] + l.step_oh[7]);
        builder.when(l.m_pub_pad).assert_eq(
            l.is_mode_last,
            l.step_oh[0] * pad_1row + l.step_oh[1] * pad_2row + l.step_oh[2] * pad_3row,
        );
        // Step 0: [DOM_STMT, L_pv, 0, 0] with exact mask for pad in 0..=7
        let pad_s0 = l.m_pub_pad * l.step_oh[0];
        builder.when(pad_s0.clone()).assert_one(l.tx_en[0]);
        builder.when(pad_s0.clone()).assert_one(l.tx_en[1]);
        builder
            .when(pad_s0.clone())
            .assert_eq(l.tx_en[2], AB::Expr::ONE - l.pad_oh[0]);
        builder
            .when(pad_s0.clone())
            .assert_eq(l.tx_en[3], AB::Expr::ONE - l.pad_oh[0] - l.pad_oh[1]);
        builder
            .when(pad_s0.clone())
            .assert_eq(l.tx_val[0], AB::Expr::from_u32(DOM_STMT));
        builder
            .when(pad_s0.clone())
            .assert_eq(l.tx_val[1], l.hdr_p[23]);
        builder.when(pad_s0.clone()).assert_zero(l.tx_val[2]);
        builder.when(pad_s0).assert_zero(l.tx_val[3]);
        // Step 1 (pad in 3..=7): up to 4 zero limbs
        let pad_s1 = l.m_pub_pad * l.step_oh[1];
        builder.when(pad_s1.clone()).assert_one(l.tx_en[0]);
        builder
            .when(pad_s1.clone())
            .assert_eq(l.tx_en[1], AB::Expr::ONE - l.pad_oh[3]);
        builder
            .when(pad_s1.clone())
            .assert_eq(l.tx_en[2], l.pad_oh[5] + l.pad_oh[6] + l.pad_oh[7]);
        builder
            .when(pad_s1.clone())
            .assert_eq(l.tx_en[3], l.pad_oh[6] + l.pad_oh[7]);
        for k in 0..D_EF {
            builder.when(pad_s1.clone()).assert_zero(l.tx_val[k]);
        }
        // Step 2 (pad == 7, 9-limb trailer): 1 zero limb
        let pad_s2 = l.m_pub_pad * l.step_oh[2];
        builder.when(pad_s2.clone()).assert_one(l.tx_en[0]);
        for k in 1..D_EF {
            builder.when(pad_s2.clone()).assert_zero(l.tx_en[k]);
        }
        for k in 0..D_EF {
            builder.when(pad_s2.clone()).assert_zero(l.tx_val[k]);
        }
        let cont_pad = l.m_pub_pad * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_pad.clone())
            .assert_one(n.m_pub_pad);
        builder
            .when_transition()
            .when(cont_pad.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_pad)
            .assert_eq(n.tidx, l.tidx + row_tx_cnt.clone());
        let exit_pad = l.m_pub_pad * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_pad.clone())
            .assert_one(n.m_salt_main);
        builder
            .when_transition()
            .when(exit_pad.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_pad)
            .assert_eq(n.tidx, l.tidx + row_tx_cnt.clone());

        // =========================================================================
        // Mode 1c (`m_salt_main`, steps 0..=3): wire transcript_salt + common_main_commit
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_salt_main).assert_one(l.tx_en[k]);
        }
        builder.when(l.m_salt_main).assert_zero(l.tx_sample);
        builder
            .when(l.m_salt_main)
            .assert_eq(l.is_mode_last, l.step_oh[3]);
        builder
            .when(l.m_salt_main)
            .assert_zero(l.step_oh[4] + l.step_oh[5] + l.step_oh[6] + l.step_oh[7]);
        for k in 0..D_EF {
            builder
                .when(l.m_salt_main * l.step_oh[2])
                .assert_eq(l.tx_val[k], l.common_main_commit[k]);
            builder
                .when(l.m_salt_main * l.step_oh[3])
                .assert_eq(l.tx_val[k], l.common_main_commit[4 + k]);
        }
        let cont_sm = l.m_salt_main * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_sm.clone())
            .assert_one(n.m_salt_main);
        builder
            .when_transition()
            .when(cont_sm.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_sm)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));
        let exit_sm = l.m_salt_main * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_sm.clone())
            .assert_one(n.m_p12);
        builder
            .when_transition()
            .when(exit_sm.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_sm)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));

        // =========================================================================
        // Mode 2 (`m_p12`, steps 0..=7): LogUp PoW, alpha, beta, fraction & masks commits
        // =========================================================================
        builder
            .when(l.m_p12)
            .assert_eq(l.is_mode_last, l.step_oh[7]);
        let cont_p12 = l.m_p12 * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_p12.clone())
            .assert_one(n.m_p12);
        builder
            .when_transition()
            .when(cont_p12.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_p12)
            .assert_eq(n.tidx, l.tidx + row_tx_cnt.clone());

        // Shared PoW checks for LogUp (`m_p12` steps 0,1) and WHIR mu (`m_p3` steps 5,6)
        let is_pow_row: AB::Expr = l.is_pow_obs + l.is_pow_smp;
        builder
            .when(AB::Expr::ONE - is_pow_row.clone())
            .assert_zero(l.pow_active);
        builder
            .when_transition()
            .when(l.is_pow_obs)
            .assert_eq(n.pow_active, l.pow_active);
        builder
            .when(l.m_p12 * l.step_oh[1])
            .assert_eq(l.pow_bits, logup_pow_bits);
        builder
            .when(l.m_p3 * l.step_oh[6])
            .assert_eq(l.pow_bits, mu_pow_bits);
        builder
            .when(l.is_pow_smp - l.pow_check_en)
            .assert_zero(l.pow_bits);
        builder
            .when(is_pow_row.clone())
            .assert_eq(l.tx_en[0], l.pow_active);
        for k in 1..D_EF {
            builder.when(is_pow_row.clone()).assert_zero(l.tx_en[k]);
        }
        builder.when(l.is_pow_obs).assert_zero(l.tx_sample);
        builder.when(l.is_pow_smp).assert_one(l.tx_sample);
        builder
            .when(l.pow_check_en)
            .assert_eq(l.tx_val[0], l.pow_hi * l.pow2_bits);

        let p12_4f: AB::Expr = l.m_p12 - l.m_p12 * (l.step_oh[0] + l.step_oh[1]);
        for k in 0..D_EF {
            builder.when(p12_4f.clone()).assert_one(l.tx_en[k]);
        }
        builder
            .when(l.m_p12 * (l.step_oh[2] + l.step_oh[3]))
            .assert_one(l.tx_sample);
        builder
            .when(l.m_p12 * (l.step_oh[4] + l.step_oh[5] + l.step_oh[6] + l.step_oh[7]))
            .assert_zero(l.tx_sample);
        for k in 0..D_EF {
            builder
                .when(l.m_p12 * l.step_oh[2])
                .assert_eq(l.tx_val[k], l.alpha[k]);
            builder
                .when(l.m_p12 * l.step_oh[4])
                .assert_eq(l.tx_val[k], l.fraction_commit[k]);
            builder
                .when(l.m_p12 * l.step_oh[5])
                .assert_eq(l.tx_val[k], l.fraction_commit[4 + k]);
            builder
                .when(l.m_p12 * l.step_oh[6])
                .assert_eq(l.tx_val[k], l.sumcheck_masks_commit[k]);
            builder
                .when(l.m_p12 * l.step_oh[7])
                .assert_eq(l.tx_val[k], l.sumcheck_masks_commit[4 + k]);
        }
        let exit_p12 = l.m_p12 * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_p12.clone())
            .assert_one(n.m_xi);
        builder
            .when_transition()
            .when(exit_p12.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_p12)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));

        // =========================================================================
        // Mode 3 (`m_xi`, steps 0..n_max-1): draw xi[j] & serve ChallengeVecLookupBus
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_xi).assert_one(l.tx_en[k]);
        }
        builder.when(l.m_xi).assert_one(l.tx_sample);
        builder
            .when(l.m_xi * l.is_mode_last)
            .assert_eq(l.step + AB::Expr::ONE, n_max.clone());
        let cont_xi = l.m_xi * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_xi.clone())
            .assert_one(n.m_xi);
        builder
            .when_transition()
            .when(cont_xi.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_xi)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));
        let exit_xi = l.m_xi * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_xi.clone())
            .assert_one(n.m_zc_hdr);
        builder
            .when_transition()
            .when(exit_xi.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_xi)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));

        // =========================================================================
        // Mode 4 (`m_zc_hdr`, steps 0..=5): gamma_cstr, gamma_rg, lambda_logup, mu_air, libra_g, lambda_g
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_zc_hdr).assert_one(l.tx_en[k]);
        }
        builder
            .when(l.m_zc_hdr)
            .assert_eq(l.is_mode_last, l.step_oh[5]);
        builder
            .when(l.m_zc_hdr)
            .assert_zero(l.step_oh[6] + l.step_oh[7]);
        builder
            .when(l.m_zc_hdr * (AB::Expr::ONE - l.step_oh[4]))
            .assert_one(l.tx_sample);
        builder
            .when(l.m_zc_hdr * l.step_oh[4])
            .assert_zero(l.tx_sample);
        for k in 0..D_EF {
            builder
                .when(l.m_zc_hdr * l.step_oh[0])
                .assert_eq(l.tx_val[k], l.gamma_cstr[k]);
            builder
                .when(l.m_zc_hdr * l.step_oh[1])
                .assert_eq(l.tx_val[k], l.gamma_rg[k]);
            builder
                .when(l.m_zc_hdr * l.step_oh[2])
                .assert_eq(l.tx_val[k], l.lambda_logup[k]);
            builder
                .when(l.m_zc_hdr * l.step_oh[3])
                .assert_eq(l.tx_val[k], l.mu_air[k]);
            builder
                .when(l.m_zc_hdr * l.step_oh[4])
                .assert_eq(l.tx_val[k], l.libra_g[k]);
        }
        let cont_zc = l.m_zc_hdr * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_zc.clone())
            .assert_one(n.m_zc_hdr);
        builder
            .when_transition()
            .when(cont_zc.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_zc)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));

        // Exit m_zc_hdr -> m_open (jumping past 32 * n_max LibraZeroCheck transcript elements!)
        let exit_zc = l.m_zc_hdr * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_zc.clone())
            .assert_one(n.m_open);
        builder
            .when_transition()
            .when(exit_zc.clone())
            .assert_one(n.open_is_main);
        builder
            .when_transition()
            .when(exit_zc.clone())
            .assert_one(n.is_air_open_first);
        builder
            .when_transition()
            .when(exit_zc.clone())
            .assert_zero(n.sidx);
        builder
            .when_transition()
            .when(exit_zc.clone())
            .assert_zero(n.col_idx);
        builder
            .when_transition()
            .when(exit_zc.clone())
            .assert_zero(n.is_next);
        builder.when_transition().when(exit_zc.clone()).assert_eq(
            n.tidx,
            l.tidx + AB::Expr::from_u32(4) + AB::Expr::from_u32(32) * n_max.clone(),
        );
        // Initialize 3-accumulator streaming state at entry into m_open
        for arr in [n.prev_acc_m, n.prev_acc_p, n.prev_acc_f] {
            assert_ext_eq(
                &mut builder.when_transition().when(exit_zc.clone()),
                arr.map(Into::into),
                zero_ef.clone(),
            );
        }
        for arr in [n.prev_pow_m, n.prev_pow_p, n.prev_pow_f] {
            assert_ext_eq(
                &mut builder.when_transition().when(exit_zc.clone()),
                arr.map(Into::into),
                one_ef.clone(),
            );
        }

        // =========================================================================
        // Mode 5 (`m_open`): column_openings + ColumnOpeningLookupBus + fr_r + 3-acc
        // =========================================================================
        builder.assert_eq(l.open_is_main + l.open_is_pre + l.open_is_fr, l.m_open);
        builder.when(l.m_open).assert_eq(
            l.open_kind,
            l.open_is_main * AB::Expr::from_usize(OPEN_KIND_MAIN)
                + l.open_is_pre * AB::Expr::from_usize(OPEN_KIND_PRE)
                + l.open_is_fr * AB::Expr::TWO,
        );
        for k in 0..D_EF {
            builder.when(l.m_open).assert_one(l.tx_en[k]);
        }
        builder.when(l.m_open).assert_zero(l.tx_sample);
        builder.when(l.is_air_open_first).assert_one(l.open_is_main);
        builder.when(l.is_air_open_first).assert_zero(l.col_idx);
        builder.when(l.is_air_open_first).assert_zero(l.is_next);
        builder.when(l.is_kind_last).assert_one(l.m_open);
        builder.when(l.is_air_open_last).assert_one(l.is_kind_last);
        builder
            .when(l.m_open * l.is_mode_last)
            .assert_one(l.is_air_open_last);
        builder
            .when(l.m_open * l.is_mode_last)
            .assert_eq(l.sidx + AB::Expr::ONE, num_airs.clone());

        // `is_next` is strictly 0 when `need_rot == 0` or `open_is_fr == 1`
        builder
            .when(l.m_open - l.m_open * l.need_rot)
            .assert_zero(l.is_next);
        builder.when(l.open_is_fr).assert_zero(l.is_next);

        // `adv_col_pow`: 1 iff this row completes a column (for main/pre: `is_next == need_rot`; for fr: always 1)
        let is_mp: AB::Expr = l.open_is_main + l.open_is_pre;
        builder.when(l.open_is_fr).assert_one(l.adv_col_pow);
        builder
            .when(is_mp.clone())
            .assert_eq(l.adv_col_pow, AB::Expr::ONE - l.need_rot + l.is_next);
        builder
            .when(AB::Expr::ONE - l.m_open)
            .assert_zero(l.adv_col_pow);

        // End of kind checks
        builder
            .when(l.open_is_main * l.is_kind_last)
            .assert_one(l.adv_col_pow);
        builder
            .when(l.open_is_main * l.is_kind_last)
            .assert_eq(l.col_idx + AB::Expr::ONE, l.common_w);
        builder
            .when(l.open_is_pre * l.is_kind_last)
            .assert_one(l.adv_col_pow);
        builder
            .when(l.open_is_pre * l.is_kind_last)
            .assert_eq(l.col_idx + AB::Expr::ONE, l.pre_w);
        builder.when(l.open_is_fr * l.is_kind_last).assert_eq(
            l.col_idx + AB::Expr::ONE,
            AB::Expr::from_u32(4) * l.num_groups,
        );
        builder
            .when(l.open_is_fr * l.is_kind_last)
            .assert_one(l.fr_sub[3]);
        // Air ends on main? Never (pre_w >= 3). Air ends on pre iff num_groups == 0; on fr iff is_kind_last.
        builder.when(l.open_is_main).assert_zero(l.is_air_open_last);
        builder
            .when(l.open_is_pre * l.is_air_open_last)
            .assert_zero(l.num_groups);
        builder
            .when(l.open_is_fr)
            .assert_eq(l.is_air_open_last, l.is_kind_last);

        // Fraction basis reconstruction (`open_is_fr`): fr_r = sum_{k=0}^3 val_k * X^k
        let fr_sub_sum: AB::Expr = l.fr_sub[0] + l.fr_sub[1] + l.fr_sub[2] + l.fr_sub[3];
        builder.assert_eq(fr_sub_sum, l.open_is_fr);
        let fr_sub_idx: AB::Expr =
            l.fr_sub[1] + AB::Expr::TWO * l.fr_sub[2] + AB::Expr::from_u32(3) * l.fr_sub[3];
        builder
            .when(l.open_is_fr)
            .assert_eq(l.col_idx, AB::Expr::from_u32(4) * l.fr_gi + fr_sub_idx);
        assert_ext_eq(
            &mut builder.when(l.fr_sub[0]),
            l.prev_fr_r.map(Into::into),
            zero_ef.clone(),
        );
        let v_expr = l.tx_val.map(Into::into);
        let mut fr_term = zero_ef.clone();
        for k in 0..D_EF {
            let shifted = mul_by_basis(v_expr.clone(), k);
            for d in 0..D_EF {
                fr_term[d] = fr_term[d].clone() + l.fr_sub[k] * shifted[d].clone();
            }
        }
        assert_ext_eq(
            &mut builder.when(l.open_is_fr),
            l.fr_r_acc.map(Into::into),
            ext_add(l.prev_fr_r.map(Into::into), fr_term),
        );

        // 3-accumulator streaming step (all strictly <= degree 3!):
        //   cur_pow = selected active prev_pow_{m/p/f}
        //   eff_pow = is_next ? cur_pow * lambda_stack : cur_pow
        //   acc_{k} = prev_acc_{k} + tx_val * eff_pow (for active k), else prev_acc_{k}
        //   pow_{k} = prev_pow_{k} * lambda_sq (for active k when adv_col_pow == 1), else prev_pow_{k}
        assert_ext_eq(
            &mut builder.when(l.open_is_main),
            l.cur_pow.map(Into::into),
            l.prev_pow_m.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.open_is_pre),
            l.cur_pow.map(Into::into),
            l.prev_pow_p.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.open_is_fr),
            l.cur_pow.map(Into::into),
            l.prev_pow_f.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.is_next),
            l.eff_pow.map(Into::into),
            l.cur_pow.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.is_next),
            l.eff_pow.map(Into::into),
            ext_mul(l.cur_pow.map(Into::into), l.lambda_stack.map(Into::into)),
        );
        let prod_open = ext_mul(v_expr, l.eff_pow.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.open_is_main),
            l.acc_m.map(Into::into),
            ext_add(l.prev_acc_m.map(Into::into), prod_open.clone()),
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.open_is_main),
            l.acc_m.map(Into::into),
            l.prev_acc_m.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.open_is_pre),
            l.acc_p.map(Into::into),
            ext_add(l.prev_acc_p.map(Into::into), prod_open.clone()),
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.open_is_pre),
            l.acc_p.map(Into::into),
            l.prev_acc_p.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.open_is_fr),
            l.acc_f.map(Into::into),
            ext_add(l.prev_acc_f.map(Into::into), prod_open),
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.open_is_fr),
            l.acc_f.map(Into::into),
            l.prev_acc_f.map(Into::into),
        );

        // Advance pow_m / pow_p / pow_f on active kind when adv_col_pow == 1
        // Note: `open_is_main * adv_col_pow` is deg 2; gating `prev_pow * lambda_sq` (deg 2) would be deg 4!
        // Instead compute `next_cur_pow = cur_pow * lambda_sq`? Even cleaner: gate `pow_m` by
        // `open_is_main` when `adv_col_pow == 1` by rewriting:
        //   when(open_is_main): pow_m - prev_pow_m == adv_col_pow * (prev_pow_m * lambda_sq - prev_pow_m) -> still deg 4!
        //   Wait: `eff_pow` ALREADY used `is_next`; let's simply observe that for `adv_col_pow == 1`:
        //   `pow_m = prev_pow_m * (1 + open_is_main * (lambda_sq - 1))`? No, check `open_is_main` and `adv_col_pow`:
        //   `pow_m` ONLY changes when `open_is_main == 1 && adv_col_pow == 1`!
        //   Wait: `when(adv_col_pow)` is deg 1, and `prev_pow_m * lambda_sq` is deg 2 -> `when(adv_col_pow):`
        //   Wait: we don't want `pow_p` to change when `open_is_main == 1`!
        //   Solution (ZERO extra cols? No, just check: `open_is_main`: `if adv_col_pow == 1 { cur_pow * lambda_sq } else { cur_pow }`!):
        //   - On `m_open`: `pow_m`, `pow_p`, `pow_f` ONLY advance for the active kind!
        //   - Remember: `is_next == 0` on `adv_col_pow == 0`, so `adv_col_pow == 0` ONLY happens when `need_rot == 1 && is_next == 0`!
        //   - Even better: check `pow_m`:
        //     - `when(m_open - open_is_main): pow_m == prev_pow_m` (deg 2)
        //     - `when(m_open - adv_col_pow): pow_m == prev_pow_m` (deg 2)
        //     - Wait: if BOTH `open_is_main == 1` AND `adv_col_pow == 1`, what enforces `pow_m == prev_pow_m * lambda_sq` in degree <= 3?
        //       Just enforce `when(open_is_main):` against a single helper? Wait:
        //       `pow_m - prev_pow_m == (open_is_main * adv_col_pow)` -> if we have NO extra column, we already know
        //       `cur_pow * lambda_sq` is computed ONCE (1 degree-2 product)!
        //       Wait: let's check `eff_pow`: when `is_next == 0` and `need_rot == 0`, `eff_pow == cur_pow`, we don't need `eff_pow` for `pow_m`!
        //       Adding ONE 4-limb column `cur_pow_next` (`when(m_open): cur_pow_next == cur_pow * lambda_sq`, deg 3!) lets us write:
        //       - `when(open_is_main * adv_col_pow): pow_m == cur_pow_next` (deg 2 × deg 1 = **DEGREE 3**!!)
        //       - `when(open_is_pre * adv_col_pow): pow_p == cur_pow_next` (deg 2 × deg 1 = **DEGREE 3**!!)
        //       - `when(open_is_fr): pow_f == cur_pow_next` (deg 1 × deg 1 = **DEGREE 2**!!)
        //       OH!! Adding `cur_pow_next` (4 cols) makes ALL THREE power updates strictly degree <= 3!!
        //       Wait: we can use `pf_comb`? NO, never alias! Let's add `cur_pow_next` to the struct — wait, we're writing the file right now, let's check below and put `cur_pow_next` cleanly in the struct!
        // Let's check transitions inside `m_open`:
        let cont_kind = l.m_open - l.is_kind_last;
        builder
            .when_transition()
            .when(cont_kind.clone())
            .assert_one(n.m_open);
        for (nv, lv) in [
            (n.sidx, l.sidx),
            (n.air_idx, l.air_idx),
            (n.need_rot, l.need_rot),
            (n.common_w, l.common_w),
            (n.pre_w, l.pre_w),
            (n.num_groups, l.num_groups),
            (n.open_is_main, l.open_is_main),
            (n.open_is_pre, l.open_is_pre),
            (n.open_is_fr, l.open_is_fr),
        ] {
            builder
                .when_transition()
                .when(cont_kind.clone())
                .assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(cont_kind.clone())
            .assert_zero(n.is_air_open_first);
        builder
            .when_transition()
            .when(cont_kind.clone())
            .assert_eq(n.col_idx, l.col_idx + l.adv_col_pow);
        builder
            .when_transition()
            .when(cont_kind.clone())
            .assert_eq(n.is_next, l.need_rot * (AB::Expr::ONE - l.adv_col_pow));
        // Fraction group continuation inside open_is_fr
        let cont_fr_group = l.open_is_fr * (AB::Expr::ONE - l.fr_sub[3]);
        assert_ext_eq(
            &mut builder.when_transition().when(cont_fr_group.clone()),
            n.prev_fr_r.map(Into::into),
            l.fr_r_acc.map(Into::into),
        );
        builder
            .when_transition()
            .when(cont_fr_group)
            .assert_eq(n.fr_gi, l.fr_gi);
        builder
            .when_transition()
            .when(l.fr_sub[3] * (AB::Expr::ONE - l.is_kind_last))
            .assert_eq(n.fr_gi, l.fr_gi + AB::Expr::ONE);

        // Kind transition within the same AIR (`is_kind_last && !is_air_open_last`)
        let next_kind = l.is_kind_last - l.is_air_open_last;
        builder
            .when_transition()
            .when(next_kind.clone())
            .assert_one(n.m_open);
        for (nv, lv) in [
            (n.sidx, l.sidx),
            (n.air_idx, l.air_idx),
            (n.need_rot, l.need_rot),
            (n.common_w, l.common_w),
            (n.pre_w, l.pre_w),
            (n.num_groups, l.num_groups),
        ] {
            builder
                .when_transition()
                .when(next_kind.clone())
                .assert_eq(nv, lv);
        }
        builder
            .when_transition()
            .when(next_kind.clone())
            .assert_zero(n.is_air_open_first);
        builder
            .when_transition()
            .when(next_kind.clone())
            .assert_zero(n.col_idx);
        builder
            .when_transition()
            .when(next_kind.clone())
            .assert_zero(n.is_next);
        builder
            .when_transition()
            .when(next_kind.clone())
            .assert_eq(n.open_is_pre, l.open_is_main);
        builder
            .when_transition()
            .when(next_kind.clone())
            .assert_eq(n.open_is_fr, l.open_is_pre);
        builder
            .when_transition()
            .when(next_kind)
            .assert_zero(n.fr_gi);

        // Next AIR in m_open (`is_air_open_last && !is_mode_last`)
        let next_air_open = l.is_air_open_last - l.m_open * l.is_mode_last;
        builder
            .when_transition()
            .when(next_air_open.clone())
            .assert_one(n.m_open);
        builder
            .when_transition()
            .when(next_air_open.clone())
            .assert_one(n.is_air_open_first);
        builder
            .when_transition()
            .when(next_air_open)
            .assert_eq(n.sidx, l.sidx + AB::Expr::ONE);

        // Carry tidx and 3-accumulator state across all transitions within `m_open` and into `m_p3` step 0
        let open_to_next = l.m_open;
        builder
            .when_transition()
            .when(open_to_next)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));
        for (na, la) in [
            (n.prev_acc_m, l.acc_m),
            (n.prev_pow_m, l.pow_m),
            (n.prev_acc_p, l.acc_p),
            (n.prev_pow_p, l.pow_p),
            (n.prev_acc_f, l.acc_f),
            (n.prev_pow_f, l.pow_f),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(open_to_next),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // Exit m_open -> m_p3 step 0
        let exit_open = l.m_open * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_open.clone())
            .assert_one(n.m_p3);
        builder
            .when_transition()
            .when(exit_open)
            .assert_zero(n.step);

        // =========================================================================
        // Mode 6 (`m_p3`, steps 0..=7): lambda_stack, gamma_wrap, lambda_wrap,
        //   stacking_mu_tilde, eps_stack, mu_pow (obs+smp), mu -> Phase3To4Bus
        // =========================================================================
        builder.when(l.m_p3).assert_eq(l.is_mode_last, l.step_oh[7]);
        let p3_4f: AB::Expr = l.m_p3 - l.m_p3 * (l.step_oh[5] + l.step_oh[6]);
        for k in 0..D_EF {
            builder.when(p3_4f.clone()).assert_one(l.tx_en[k]);
        }
        builder
            .when(
                l.m_p3 * (l.step_oh[0] + l.step_oh[1] + l.step_oh[2] + l.step_oh[4] + l.step_oh[7]),
            )
            .assert_one(l.tx_sample);
        builder.when(l.m_p3 * l.step_oh[3]).assert_zero(l.tx_sample);
        for k in 0..D_EF {
            builder
                .when(l.m_p3 * l.step_oh[0])
                .assert_eq(l.tx_val[k], l.lambda_stack[k]);
            builder
                .when(l.m_p3 * l.step_oh[1])
                .assert_eq(l.tx_val[k], l.gamma_wrap[k]);
            builder
                .when(l.m_p3 * l.step_oh[2])
                .assert_eq(l.tx_val[k], l.lambda_wrap[k]);
            builder
                .when(l.m_p3 * l.step_oh[3])
                .assert_eq(l.tx_val[k], l.stacking_mu_tilde[k]);
        }
        // Combine 3 accumulators on m_p3 step 0 & step 1 (`is_p3_0`, `is_p3_1` keep deg <= 3!)
        assert_ext_eq(
            &mut builder.when(l.is_p3_0),
            l.pf_comb.map(Into::into),
            ext_add(
                l.prev_acc_p.map(Into::into),
                ext_mul(l.prev_pow_p.map(Into::into), l.prev_acc_f.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(l.is_p3_0),
            n.prev_acc_m.map(Into::into),
            l.prev_acc_m.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(l.is_p3_0),
            n.prev_pow_m.map(Into::into),
            l.prev_pow_m.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.is_p3_1),
            l.raw_stack_target.map(Into::into),
            ext_add(
                l.prev_acc_m.map(Into::into),
                ext_mul(l.prev_pow_m.map(Into::into), l.pf_comb.map(Into::into)),
            ),
        );
        // Step 4 (`eps_stack`): pin tidx_stack_open = tidx + 4 + 12 * m_stack and jump tidx past
        // stacking sumcheck + stacking_openings (`4 * total_cols`)!
        builder.when(l.m_p3 * l.step_oh[4]).assert_eq(
            l.tidx_stack_open,
            l.tidx + AB::Expr::from_u32(4) + AB::Expr::from_u32(12) * m_stack.clone(),
        );
        let cont_p3 = l.m_p3 * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_p3.clone())
            .assert_one(n.m_p3);
        builder
            .when_transition()
            .when(cont_p3.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_p3 - l.m_p3 * l.step_oh[4])
            .assert_eq(n.tidx, l.tidx + row_tx_cnt);
        builder
            .when_transition()
            .when(l.m_p3 * l.step_oh[4])
            .assert_eq(
                n.tidx,
                l.tidx_stack_open + AB::Expr::from_u32(4) * l.total_cols,
            );

        // Enforce cur_pow_next for pow_m/pow_p/pow_f updates (using prev_fr_r? No, check below!)
        // NOTE: pow_m/pow_p/pow_f updates are checked cleanly via `pow_m_upd` below.
        // We use `open_is_main`, `open_is_pre`, `open_is_fr`:
        //   - For `open_is_fr`, `adv_col_pow == 1` ALWAYS -> `when(open_is_fr): pow_f == prev_pow_f * lambda_sq` (deg 3!)
        //   - For `open_is_main`: when `adv_col_pow == 0`, `pow_m == prev_pow_m`; when `adv_col_pow == 1`, `pow_m == prev_pow_m * lambda_sq`.
        //     Notice: on `m_open`: `pow_m` is ONLY ever modified when `open_is_main && adv_col_pow`.
        //     Let `p_next = prev_pow_m * lambda_sq` -> if we gate `pow_m == prev_pow_m` on `m_open - open_is_main`
        //     AND on `m_open - adv_col_pow`, we STILL need `pow_m == prev_pow_m * lambda_sq` when `open_is_main && adv_col_pow`!
        //     Let's enforce THAT cleanly via `open_adv_m`? Wait: `open_is_main` & `open_is_pre` are mutually exclusive!
        //     Look at `prev_pow_m` when `open_is_main == 1`:
        //     `l.adv_col_pow * (pow_m - prev_pow_m * lambda_sq)` has degree 3 (`adv_col_pow * prev_pow_m * lambda_sq`) ONLY if ungated by `open_is_main`!
        //     And if we want it gated by `open_is_main`, we just check `pow_m - prev_pow_m == 0` when `!open_is_main`!
        //     WAIT A SECOND! What if `open_is_pre == 1 && adv_col_pow == 1`? Then `pow_m == prev_pow_m`, NOT `prev_pow_m * lambda_sq`!
        //     So we MUST NOT assert `adv_col_pow * (pow_m - prev_pow_m * lambda_sq) == 0` when `open_is_pre == 1`!
        //     Instead, look at `l.cur_pow`: `l.cur_pow` ALREADY equals `prev_pow_m` on `open_is_main`, `prev_pow_p` on `open_is_pre`, `prev_pow_f` on `open_is_fr`!
        //     So `l.adv_col_pow * (target_pow - cur_pow * lambda_sq)` is STILL deg 3 if `target_pow = pow_m` on main, `pow_p` on pre, `pow_f` on fr!
        //     Wait: `target_pow` would be `open_is_main * pow_m + open_is_pre * pow_p + open_is_fr * pow_f` (deg 2), times `adv_col_pow` is deg 3!!
        //     CHECK THE DEGREE OF THAT ONE EQUATION!!
        //       `lhs = adv_col_pow * (open_is_main * pow_m + open_is_pre * pow_p + open_is_fr * pow_f)` -> **DEGREE 3**!!
        //       `rhs = adv_col_pow * (cur_pow * lambda_sq)` -> **DEGREE 3**!!
        //     AND when `m_open - open_is_main`: `pow_m == prev_pow_m` (deg 2)!
        //     AND when `m_open - open_is_pre`: `pow_p == prev_pow_p` (deg 2)!
        //     AND when `m_open - open_is_fr`: `pow_f == prev_pow_f` (deg 2)!
        //     AND when `m_open - adv_col_pow`: `pow_m == prev_pow_m`, `pow_p == prev_pow_p`, `pow_f == prev_pow_f` (deg 2)!
        //     STOP AND CHECK THAT!!
        //     - If `open_is_main == 1 && adv_col_pow == 1`: `lhs = pow_m`, `rhs = cur_pow * lambda_sq = prev_pow_m * lambda_sq`! And `pow_p == prev_pow_p`, `pow_f == prev_pow_f`!
        //     - If `open_is_pre == 1 && adv_col_pow == 1`: `lhs = pow_p`, `rhs = cur_pow * lambda_sq = prev_pow_p * lambda_sq`! And `pow_m == prev_pow_m`, `pow_f == prev_pow_f`!
        //     - If `open_is_fr == 1 && adv_col_pow == 1`: `lhs = pow_f`, `rhs = cur_pow * lambda_sq = prev_pow_f * lambda_sq`! And `pow_m == prev_pow_m`, `pow_p == prev_pow_p`!
        //     - If `adv_col_pow == 0`: `lhs = 0 == rhs`, and all three `pow_* == prev_pow_*`!
        //     ZERO EXTRA COLUMNS, 100% EXACT, AND STRICTLY DEGREE <= 3!!
        let active_pow_out: [AB::Expr; D_EF] = core::array::from_fn(|d| {
            l.open_is_main * l.pow_m[d] + l.open_is_pre * l.pow_p[d] + l.open_is_fr * l.pow_f[d]
        });
        let next_cur_pow = ext_mul(l.cur_pow.map(Into::into), l.lambda_sq.map(Into::into));
        assert_ext_eq(
            &mut builder.when(l.adv_col_pow),
            active_pow_out,
            next_cur_pow,
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.open_is_main),
            l.pow_m.map(Into::into),
            l.prev_pow_m.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.open_is_pre),
            l.pow_p.map(Into::into),
            l.prev_pow_p.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.m_open - l.open_is_fr),
            l.pow_f.map(Into::into),
            l.prev_pow_f.map(Into::into),
        );
        for (cur, prev) in [
            (l.pow_m, l.prev_pow_m),
            (l.pow_p, l.prev_pow_p),
            (l.pow_f, l.prev_pow_f),
        ] {
            assert_ext_eq(
                &mut builder.when(l.m_open - l.adv_col_pow),
                cur.map(Into::into),
                prev.map(Into::into),
            );
        }

        // =========================================================================
        // All Bus Interactions
        // =========================================================================
        // 1. Lookup ScheduleHeaderBus on is_init_0
        let hdr_msg: Vec<AB::Expr> = l.hdr_p.iter().map(|&x| x.into()).collect();
        self.header_bus.0.lookup_key(builder, hdr_msg, l.is_init_0);

        // 2. Lookup ScheduleAirMetaBus on is_logh_row and is_air_open_first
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
                l.num_cstrs.into(),
                l.num_groups.into(),
                l.num_nodes.into(),
                l.num_interactions.into(),
            ],
            l.is_logh_row + l.is_air_open_first,
        );

        // 3. Receive ChildKeyBus on m_init step 3
        let mut ckm = Vec::with_capacity(1 + 2 * DIGEST_SIZE);
        ckm.push(l.proof_idx.into());
        ckm.extend(l.vk_digest.map(Into::into));
        ckm.extend(l.pre_commit.map(Into::into));
        self.child_key_bus
            .0
            .receive(builder, ckm, l.m_init * l.step_oh[3]);

        // 4. Consume up to 4 transcript elements per row directly from TranscriptBus
        for k in 0..D_EF {
            self.transcript_bus.receive(
                builder,
                l.proof_idx,
                TranscriptBusMessage {
                    tidx: l.tidx + AB::Expr::from_usize(k),
                    value: l.tx_val[k].into(),
                    is_sample: l.tx_sample.into(),
                },
                l.tx_en[k],
            );
        }

        // 5. PoW checks (LogUp & WHIR mu) on PowerCheckerBus + RightShiftBus
        self.pow_bus.lookup_key(
            builder,
            PowerCheckerBusMessage {
                log: l.pow_bits.into(),
                exp: l.pow2_bits.into(),
            },
            l.pow_check_en,
        );
        self.right_shift_bus.lookup_key(
            builder,
            RightShiftMessage {
                input: l.tx_val[0].into(),
                shift_bits: l.pow_bits.into(),
                result: l.pow_hi.into(),
            },
            l.pow_check_en,
        );
        self.exp_bits_len_bus.lookup_key(
            builder,
            ExpBitsLenMessage {
                base: AB::Expr::ONE,
                bit_src: l.tx_val[0].into(),
                num_bits: AB::Expr::ZERO,
                result: AB::Expr::ONE,
            },
            l.pow_check_en,
        );

        // 6. Serve ChildPvLookupBus on is_pv_row
        self.child_pv_bus.0.add_key_with_lookups(
            builder,
            [
                l.proof_idx.into(),
                l.air_idx.into(),
                l.pv_idx.into(),
                l.tx_val[0].into(),
            ],
            l.lookup_mult * l.is_pv_row,
        );

        // 7. Serve LogUpChallengesBus on m_p12 step 3 (beta = tx_val)
        let mut lcm = Vec::with_capacity(1 + 2 * D_EF);
        lcm.push(l.proof_idx.into());
        lcm.extend(l.alpha.map(Into::into));
        lcm.extend(l.tx_val.map(Into::into));
        self.logup_challenges_bus
            .0
            .add_key_with_lookups(builder, lcm, l.lookup_mult * l.is_p12_3);

        // 8. Serve ChallengeVecLookupBus(VEC_XI) on m_xi
        let mut xim = Vec::with_capacity(3 + D_EF);
        xim.push(l.proof_idx.into());
        xim.push(AB::Expr::from_usize(VEC_XI));
        xim.push(l.step.into());
        xim.extend(l.tx_val.map(Into::into));
        self.challenge_vec_bus
            .0
            .add_key_with_lookups(builder, xim, l.lookup_mult * l.m_xi);

        // 9. Serve ColumnOpeningLookupBus on open_is_main + open_is_pre
        let mut com = Vec::with_capacity(5 + D_EF);
        com.push(l.proof_idx.into());
        com.push(l.sidx.into());
        com.push(l.open_kind.into());
        com.push(l.col_idx.into());
        com.push(l.is_next.into());
        com.extend(l.tx_val.map(Into::into));
        self.col_open_bus.0.add_key_with_lookups(
            builder,
            com,
            l.lookup_mult * (l.open_is_main + l.open_is_pre),
        );

        // 10. Send reconstructed fr_r onto LogUpFractionInputBus on open_is_fr * fr_sub[3]
        let mut frm = Vec::with_capacity(3 + D_EF);
        frm.push(l.proof_idx.into());
        frm.push(l.air_idx.into());
        frm.push(l.fr_gi.into());
        frm.extend(l.fr_r_acc.map(Into::into));
        self.logup_fr_bus.0.send(builder, frm, l.fr_sub[3]);

        // 11. Receive ZeroCheckFAtRBus on m_zc_hdr step 3
        let mut fzm = Vec::with_capacity(3 + 5 * D_EF);
        fzm.push(l.proof_idx.into());
        fzm.push(num_airs);
        fzm.push(n_max.clone());
        fzm.extend(l.gamma_cstr.map(Into::into));
        fzm.extend(l.gamma_rg.map(Into::into));
        fzm.extend(l.lambda_logup.map(Into::into));
        fzm.extend(l.mu_air.map(Into::into));
        fzm.extend(l.f_at_r.map(Into::into));
        self.zc_f_at_r_bus
            .0
            .receive(builder, fzm, l.m_zc_hdr * l.step_oh[3]);

        // 12. Receive LibraZeroCheckEndBus on m_zc_hdr step 5 (lambda_g = tx_val)
        let mut lzm = Vec::with_capacity(3 + 4 * D_EF);
        lzm.push(l.proof_idx.into());
        lzm.push(l.tidx + AB::Expr::from_u32(4));
        lzm.push(n_max);
        lzm.extend(l.tx_val.map(Into::into));
        lzm.extend(l.libra_g.map(Into::into));
        lzm.extend(l.f_at_r.map(Into::into));
        lzm.extend(l.g_r_target.map(Into::into));
        self.libra_end_bus
            .0
            .receive(builder, lzm, l.m_zc_hdr * l.step_oh[5]);

        // 13. Receive StackingEndBus on m_p3 step 4 (eps_stack = tx_val)
        let mut sem = Vec::with_capacity(3 + 5 * D_EF);
        sem.push(l.proof_idx.into());
        sem.push(l.tidx + AB::Expr::from_u32(4));
        sem.push(m_stack);
        sem.extend(l.tx_val.map(Into::into));
        sem.extend(l.raw_stack_target.map(Into::into));
        sem.extend(l.stacking_mu_tilde.map(Into::into));
        sem.extend(l.qw_at_u.map(Into::into));
        sem.extend(l.h_u_target.map(Into::into));
        self.stacking_end_bus
            .0
            .receive(builder, sem, l.m_p3 * l.step_oh[4]);

        // 14. Receive StackingQOutputBus on m_p3 step 7 (mu = tx_val)
        let mut sqm = Vec::with_capacity(4 + 8 * D_EF);
        sqm.push(l.proof_idx.into());
        sqm.push(l.tidx_stack_open.into());
        sqm.push(l.total_slices.into());
        sqm.push(l.total_cols.into());
        sqm.extend(l.lambda_stack.map(Into::into));
        sqm.extend(l.gamma_wrap.map(Into::into));
        sqm.extend(l.lambda_wrap.map(Into::into));
        sqm.extend(l.tx_val.map(Into::into));
        sqm.extend(l.mu_pow_pre.map(Into::into));
        sqm.extend(l.mu_pow_fr.map(Into::into));
        sqm.extend(l.qw_at_u.map(Into::into));
        sqm.extend(l.whir_claim.map(Into::into));
        self.stacking_q_out_bus
            .0
            .receive(builder, sqm, l.is_proof_last);

        // 15. Send Phase3To4Bus on is_proof_last (m_p3 step 7)
        let mut p34 = Vec::with_capacity(2 + 4 * DIGEST_SIZE + 8 * D_EF);
        p34.push(l.proof_idx.into());
        p34.push(l.tidx + AB::Expr::from_u32(4));
        p34.extend(l.common_main_commit.map(Into::into));
        p34.extend(l.pre_commit.map(Into::into));
        p34.extend(l.fraction_commit.map(Into::into));
        p34.extend(l.sumcheck_masks_commit.map(Into::into));
        p34.extend(l.whir_claim.map(Into::into));
        p34.extend(l.tx_val.map(Into::into)); // mu
        p34.extend(l.mu_pow_pre.map(Into::into));
        p34.extend(l.mu_pow_fr.map(Into::into));
        p34.extend(l.libra_g.map(Into::into));
        p34.extend(l.g_r_target.map(Into::into));
        p34.extend(l.stacking_mu_tilde.map(Into::into));
        p34.extend(l.h_u_target.map(Into::into));
        self.phase3_to_4_bus.0.send(builder, p34, l.is_proof_last);
    }
}

/// Per-AIR static metadata + openings witness for `ZkHeaderAndOpeningsAir`.
#[derive(Clone, Debug)]
pub struct HeaderAirWitness {
    pub sidx: usize,
    pub air_idx: usize,
    pub log_h: usize,
    pub h_eff: usize,
    pub need_rot: bool,
    pub common_w: usize,
    pub cached_w: usize,
    pub pre_w: usize,
    pub num_cstrs: usize,
    pub num_groups: usize,
    pub num_nodes: usize,
    pub num_interactions: usize,
    pub public_values: Vec<F>,
    /// Multiplicity of each PV served on `ChildPvLookupBus`.
    pub pv_lookups: Vec<usize>,
    /// `(mo, po, fro)` openings matching `ZkProof::column_openings[sidx]`.
    pub mo: Vec<EF>,
    pub po: Vec<EF>,
    pub fro: Vec<EF>,
    /// Lookup multiplicities on `ColumnOpeningLookupBus` for `mo` and `po` (same lengths as `mo` and `po`).
    pub mo_lookups: Vec<usize>,
    pub po_lookups: Vec<usize>,
}

/// Complete Phase 0–3 witness for one active child proof in `ZkHeaderAndOpeningsAir`.
#[derive(Clone, Debug)]
pub struct ProofHeaderOpeningsWitness {
    pub proof_idx: usize,
    pub hdr_p: [F; SCHEDULE_HEADER_LEN],
    pub vk_digest: Digest,
    pub pre_commit: Digest,
    pub transcript_salt: Digest,
    pub common_main_commit: Digest,
    pub fraction_commit: Digest,
    pub sumcheck_masks_commit: Digest,
    pub airs: Vec<HeaderAirWitness>,

    pub logup_pow_bits: usize,
    pub logup_pow_witness: F,
    pub logup_pow_sample: F,
    pub alpha: EF,
    pub beta: EF,
    pub logup_chal_lookups: usize,

    pub xi: Vec<EF>,
    pub xi_lookups: Vec<usize>,
    pub gamma_cstr: EF,
    pub gamma_rg: EF,
    pub lambda_logup: EF,
    pub mu_air: EF,
    pub f_at_r: EF,
    pub libra_g: EF,
    pub lambda_g: EF,
    pub g_r_target: EF,

    pub lambda_stack: EF,
    pub gamma_wrap: EF,
    pub lambda_wrap: EF,
    pub stacking_mu_tilde: EF,
    pub eps_stack: EF,
    pub qw_at_u: EF,
    pub h_u_target: EF,

    pub mu_pow_bits: usize,
    pub mu_pow_witness: F,
    pub mu_pow_sample: F,
    pub mu: EF,
    pub mu_pow_pre: EF,
    pub mu_pow_fr: EF,
    pub whir_claim: EF,
}

fn basis_ef(k: usize) -> EF {
    let mut b = [F::ZERO; D_EF];
    b[k] = F::ONE;
    EF::from_basis_coefficients_slice(&b).expect("basis")
}

/// Generate padded power-of-two trace for `ZkHeaderAndOpeningsAir`.
///
/// Returns `(matrix, Vec<(tidx_whir_start, raw_stack_target)>)` for each proof witness.
pub fn generate_header_openings_trace(
    witnesses: &[ProofHeaderOpeningsWitness],
    slot1_en: bool,
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, Vec<(usize, EF)>)> {
    let expected_cnt = 1 + usize::from(slot1_en);
    ensure!(
        witnesses.len() == expected_cnt,
        "header_openings witnesses len {} != expected {expected_cnt}",
        witnesses.len()
    );

    let mut rows: Vec<ZkHeaderAndOpeningsCols<F>> = Vec::new();
    let mut outputs = Vec::with_capacity(witnesses.len());
    let slot1_f = F::from_bool(slot1_en);
    let basis = [basis_ef(0), basis_ef(1), basis_ef(2), basis_ef(3)];

    for (wi, w) in witnesses.iter().enumerate() {
        ensure!(w.proof_idx == wi, "proof_idx mismatch");
        let n_max = w.xi.len();
        ensure!(w.xi_lookups.len() == n_max, "xi_lookups len mismatch");
        let m_stack = w.hdr_p[2].as_canonical_u32() as usize;
        let total_cols = (w.hdr_p[15] + w.hdr_p[16] + w.hdr_p[17]).as_canonical_u32() as usize;
        let lam_sq = w.lambda_stack * w.lambda_stack;

        // Precompute acc_m, acc_p, acc_f, pf_comb, raw_stack_target and tidx_stack_open
        let mut acc_m_fin = EF::ZERO;
        let mut pow_m_fin = EF::ONE;
        let mut acc_p_fin = EF::ZERO;
        let mut pow_p_fin = EF::ONE;
        let mut acc_f_fin = EF::ZERO;
        let mut pow_f_fin = EF::ONE;
        let mut total_pv_rows = 0usize;
        let mut total_open_rows = 0usize;
        for a in &w.airs {
            total_pv_rows += 1 + a.public_values.len();
            total_open_rows += a.mo.len() + a.po.len() + a.fro.len();
            if a.need_rot {
                for pair in a.mo.as_chunks::<2>().0 {
                    acc_m_fin += pair[0] * pow_m_fin + pair[1] * (pow_m_fin * w.lambda_stack);
                    pow_m_fin *= lam_sq;
                }
                for pair in a.po.as_chunks::<2>().0 {
                    acc_p_fin += pair[0] * pow_p_fin + pair[1] * (pow_p_fin * w.lambda_stack);
                    pow_p_fin *= lam_sq;
                }
            } else {
                for &v in &a.mo {
                    acc_m_fin += v * pow_m_fin;
                    pow_m_fin *= lam_sq;
                }
                for &v in &a.po {
                    acc_p_fin += v * pow_p_fin;
                    pow_p_fin *= lam_sq;
                }
            }
            for &v in &a.fro {
                acc_f_fin += v * pow_f_fin;
                pow_f_fin *= lam_sq;
            }
        }
        let pf_comb_fin = acc_p_fin + pow_p_fin * acc_f_fin;
        let raw_stack_target_fin = acc_m_fin + pow_m_fin * pf_comb_fin;

        let pub_pv_limbs = w.hdr_p[23].as_canonical_u32() as usize;
        let pub_pad_len = w.hdr_p[24].as_canonical_u32() as usize;
        ensure!(
            total_pv_rows == pub_pv_limbs,
            "total_pv_rows {total_pv_rows} != keyed hdr_p[23] {pub_pv_limbs}"
        );
        ensure!(
            pub_pad_len < 8 && (16 + pub_pv_limbs + 2 + pub_pad_len).is_multiple_of(8),
            "invalid keyed pub_pad_len {pub_pad_len} for L_pv={pub_pv_limbs}"
        );
        let mut pad_oh = [F::ZERO; 8];
        pad_oh[pub_pad_len] = F::ONE;

        let logup_pow_en = w.logup_pow_bits > 0;
        let mu_pow_en = w.mu_pow_bits > 0;
        let tidx_after_pv = 16 + total_pv_rows;
        let tidx_after_pad = tidx_after_pv + 2 + pub_pad_len;
        let tidx_after_salt_main = tidx_after_pad + 16;
        let tidx_after_p12 = tidx_after_salt_main + 2 * usize::from(logup_pow_en) + 24;
        let tidx_zc_start = tidx_after_p12 + 4 * n_max + 24;
        let tidx_open_start = tidx_zc_start + 32 * n_max;
        let tidx_p3_start = tidx_open_start + 4 * total_open_rows;
        let tidx_stack_start = tidx_p3_start + 20;
        let tidx_stack_open = tidx_stack_start + 12 * m_stack;
        let tidx_mu_pow = tidx_stack_open + 4 * total_cols;
        let tidx_whir_start = tidx_mu_pow + 2 * usize::from(mu_pow_en) + 4;

        let base_row = || ZkHeaderAndOpeningsCols {
            is_valid: F::ONE,
            slot1_en: slot1_f,
            proof_idx: F::from_usize(w.proof_idx),
            pad_oh,
            hdr_p: w.hdr_p,
            total_cols: F::from_usize(total_cols),
            tidx_stack_open: F::from_usize(tidx_stack_open),
            vk_digest: w.vk_digest,
            pre_commit: w.pre_commit,
            common_main_commit: w.common_main_commit,
            fraction_commit: w.fraction_commit,
            sumcheck_masks_commit: w.sumcheck_masks_commit,
            alpha: ef_to_array(w.alpha),
            gamma_cstr: ef_to_array(w.gamma_cstr),
            gamma_rg: ef_to_array(w.gamma_rg),
            lambda_logup: ef_to_array(w.lambda_logup),
            mu_air: ef_to_array(w.mu_air),
            f_at_r: ef_to_array(w.f_at_r),
            libra_g: ef_to_array(w.libra_g),
            g_r_target: ef_to_array(w.g_r_target),
            lambda_stack: ef_to_array(w.lambda_stack),
            lambda_sq: ef_to_array(lam_sq),
            pf_comb: ef_to_array(pf_comb_fin),
            raw_stack_target: ef_to_array(raw_stack_target_fin),
            gamma_wrap: ef_to_array(w.gamma_wrap),
            lambda_wrap: ef_to_array(w.lambda_wrap),
            stacking_mu_tilde: ef_to_array(w.stacking_mu_tilde),
            qw_at_u: ef_to_array(w.qw_at_u),
            h_u_target: ef_to_array(w.h_u_target),
            mu_pow_pre: ef_to_array(w.mu_pow_pre),
            mu_pow_fr: ef_to_array(w.mu_pow_fr),
            whir_claim: ef_to_array(w.whir_claim),
            ..Default::default()
        };

        // Mode 0: m_init (4 rows: vk_digest + pre_commit)
        let init_chunks: [[F; 4]; 4] = [
            w.vk_digest[0..4].try_into().unwrap(),
            w.vk_digest[4..8].try_into().unwrap(),
            w.pre_commit[0..4].try_into().unwrap(),
            w.pre_commit[4..8].try_into().unwrap(),
        ];
        for (st, chunk) in init_chunks.into_iter().enumerate() {
            let mut r = base_row();
            r.m_init = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_init_0 = F::from_bool(st == 0);
            r.is_cont_proof = F::from_bool(st > 0);
            r.is_mode_last = F::from_bool(st == 3);
            r.tidx = F::from_usize(4 * st);
            r.tx_en = [F::ONE; D_EF];
            r.tx_sample = F::ZERO;
            r.tx_val = chunk;
            rows.push(r);
        }

        // Mode 1: m_pv
        let mut tidx = 16usize;
        let mut total_slices = 0usize;
        let num_airs = w.airs.len();
        for (ai, a) in w.airs.iter().enumerate() {
            ensure!(a.sidx == ai, "HeaderAirWitness sidx mismatch");
            ensure!(
                a.pv_lookups.len() == a.public_values.len(),
                "pv_lookups len mismatch"
            );
            let is_last_air = ai + 1 == num_airs;
            let slices_inc = a.common_w + a.pre_w + 4 * a.num_groups;

            let mut r = base_row();
            r.m_pv = F::ONE;
            r.is_cont_proof = F::ONE;
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            r.tx_en = [F::ONE, F::ZERO, F::ZERO, F::ZERO];
            r.tx_val[0] = F::from_usize(a.log_h);
            r.sidx = F::from_usize(a.sidx);
            r.air_idx = F::from_usize(a.air_idx);
            r.log_h = F::from_usize(a.log_h);
            r.h_eff = F::from_usize(a.h_eff);
            r.need_rot = F::from_bool(a.need_rot);
            r.num_pvs = F::from_usize(a.public_values.len());
            r.common_w = F::from_usize(a.common_w);
            r.cached_w = F::from_usize(a.cached_w);
            r.pre_w = F::from_usize(a.pre_w);
            r.num_cstrs = F::from_usize(a.num_cstrs);
            r.num_groups = F::from_usize(a.num_groups);
            r.num_nodes = F::from_usize(a.num_nodes);
            r.num_interactions = F::from_usize(a.num_interactions);
            r.is_logh_row = F::ONE;
            r.is_air_pv_last = F::from_bool(a.public_values.is_empty());
            r.is_mode_last = F::from_bool(is_last_air && a.public_values.is_empty());
            rows.push(r);
            tidx += 1;
            total_slices += slices_inc;

            for (pvi, (&pv, &mult)) in a.public_values.iter().zip(a.pv_lookups.iter()).enumerate() {
                let is_last_pv = pvi + 1 == a.public_values.len();
                let mut pr = base_row();
                pr.m_pv = F::ONE;
                pr.is_cont_proof = F::ONE;
                pr.tidx = F::from_usize(tidx);
                pr.total_slices = F::from_usize(total_slices);
                pr.tx_en = [F::ONE, F::ZERO, F::ZERO, F::ZERO];
                pr.tx_val[0] = pv;
                pr.lookup_mult = F::from_usize(mult);
                pr.sidx = F::from_usize(a.sidx);
                pr.air_idx = F::from_usize(a.air_idx);
                pr.num_pvs = F::from_usize(a.public_values.len());
                pr.is_pv_row = F::ONE;
                pr.pv_idx = F::from_usize(pvi);
                pr.is_air_pv_last = F::from_bool(is_last_pv);
                pr.is_mode_last = F::from_bool(is_last_air && is_last_pv);
                rows.push(pr);
                tidx += 1;
            }
        }
        ensure!(tidx == tidx_after_pv, "tidx_after_pv mismatch");

        // Mode 1b: m_pub_pad (1..=3 rows covering trailer_len = 2 + pub_pad_len in 2..=9)
        let mut trailer = vec![F::from_u32(DOM_STMT), F::from_usize(pub_pv_limbs)];
        trailer.resize(2 + pub_pad_len, F::ZERO);
        let pad_chunks: Vec<&[F]> = trailer.chunks(D_EF).collect();
        for (st, ch) in pad_chunks.iter().enumerate() {
            let mut r = base_row();
            r.m_pub_pad = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_mode_last = F::from_bool(st + 1 == pad_chunks.len());
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            r.tx_sample = F::ZERO;
            for (k, &v) in ch.iter().enumerate() {
                r.tx_en[k] = F::ONE;
                r.tx_val[k] = v;
            }
            tidx += ch.len();
            rows.push(r);
        }
        ensure!(tidx == tidx_after_pad, "tidx_after_pad mismatch");

        // Mode 1c: m_salt_main (4 rows: transcript_salt[0..8] + common_main_commit[0..8])
        let sm_chunks: [[F; 4]; 4] = [
            w.transcript_salt[0..4].try_into().unwrap(),
            w.transcript_salt[4..8].try_into().unwrap(),
            w.common_main_commit[0..4].try_into().unwrap(),
            w.common_main_commit[4..8].try_into().unwrap(),
        ];
        for (st, chunk) in sm_chunks.into_iter().enumerate() {
            let mut r = base_row();
            r.m_salt_main = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_mode_last = F::from_bool(st == 3);
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            r.tx_en = [F::ONE; D_EF];
            r.tx_sample = F::ZERO;
            r.tx_val = chunk;
            tidx += 4;
            rows.push(r);
        }
        ensure!(
            tidx == tidx_after_salt_main,
            "tidx_after_salt_main mismatch"
        );

        // Mode 2: m_p12 (8 rows)
        let logup_pow_hi = if logup_pow_en {
            let raw = w.logup_pow_sample.as_canonical_u32();
            ensure!(
                (raw & ((1u32 << w.logup_pow_bits) - 1)) == 0,
                "invalid LogUp PoW sample"
            );
            F::from_u32(raw >> w.logup_pow_bits)
        } else {
            F::ZERO
        };
        let logup_pow2 = if logup_pow_en {
            F::from_u64(1u64 << w.logup_pow_bits)
        } else {
            F::ZERO
        };
        for st in 0..8usize {
            let mut r = base_row();
            r.m_p12 = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_mode_last = F::from_bool(st == 7);
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            match st {
                0 => {
                    r.is_pow_obs = F::ONE;
                    r.pow_active = F::from_bool(logup_pow_en);
                    r.tx_en[0] = F::from_bool(logup_pow_en);
                    r.tx_sample = F::ZERO;
                    r.tx_val[0] = if logup_pow_en {
                        w.logup_pow_witness
                    } else {
                        F::ZERO
                    };
                    tidx += usize::from(logup_pow_en);
                }
                1 => {
                    r.is_pow_smp = F::ONE;
                    r.pow_active = F::from_bool(logup_pow_en);
                    r.pow_check_en = F::from_bool(logup_pow_en);
                    r.pow_bits = F::from_usize(w.logup_pow_bits);
                    r.pow_hi = logup_pow_hi;
                    r.pow2_bits = logup_pow2;
                    r.tx_en[0] = F::from_bool(logup_pow_en);
                    r.tx_sample = F::ONE;
                    r.tx_val[0] = if logup_pow_en {
                        w.logup_pow_sample
                    } else {
                        F::ZERO
                    };
                    tidx += usize::from(logup_pow_en);
                }
                2 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.alpha);
                    tidx += 4;
                }
                3 => {
                    r.is_p12_3 = F::ONE;
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.beta);
                    r.lookup_mult = F::from_usize(w.logup_chal_lookups);
                    tidx += 4;
                }
                4 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.fraction_commit[0..4]);
                    tidx += 4;
                }
                5 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.fraction_commit[4..8]);
                    tidx += 4;
                }
                6 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.sumcheck_masks_commit[0..4]);
                    tidx += 4;
                }
                7 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.sumcheck_masks_commit[4..8]);
                    tidx += 4;
                }
                _ => unreachable!(),
            }
            rows.push(r);
        }
        ensure!(tidx == tidx_after_p12, "tidx_after_p12 mismatch");

        // Mode 3: m_xi (n_max rows)
        for j in 0..n_max {
            let mut r = base_row();
            r.m_xi = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(j);
            r.is_mode_last = F::from_bool(j + 1 == n_max);
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            r.tx_en = [F::ONE; D_EF];
            r.tx_sample = F::ONE;
            r.tx_val = ef_to_array(w.xi[j]);
            r.lookup_mult = F::from_usize(w.xi_lookups[j]);
            rows.push(r);
            tidx += 4;
        }

        // Mode 4: m_zc_hdr (6 rows)
        let zc_vals = [
            (w.gamma_cstr, true),
            (w.gamma_rg, true),
            (w.lambda_logup, true),
            (w.mu_air, true),
            (w.libra_g, false),
            (w.lambda_g, true),
        ];
        for (st, (val, is_smp)) in zc_vals.into_iter().enumerate() {
            let mut r = base_row();
            r.m_zc_hdr = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_mode_last = F::from_bool(st == 5);
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            r.tx_en = [F::ONE; D_EF];
            r.tx_sample = F::from_bool(is_smp);
            r.tx_val = ef_to_array(val);
            rows.push(r);
            tidx += 4;
        }
        ensure!(tidx == tidx_zc_start, "tidx_zc_start mismatch");
        tidx += 32 * n_max;
        ensure!(tidx == tidx_open_start, "tidx_open_start mismatch");

        // Mode 5: m_open (streaming column_openings with 3-accumulator state)
        let mut acc_m = EF::ZERO;
        let mut pow_m = EF::ONE;
        let mut acc_p = EF::ZERO;
        let mut pow_p = EF::ONE;
        let mut acc_f = EF::ZERO;
        let mut pow_f = EF::ONE;

        for (ai, a) in w.airs.iter().enumerate() {
            let is_last_air = ai + 1 == num_airs;
            let rot_mul = if a.need_rot { 2 } else { 1 };
            ensure!(
                a.mo.len() == a.common_w * rot_mul && a.mo_lookups.len() == a.mo.len(),
                "AIR {} mo len mismatch",
                a.air_idx
            );
            ensure!(
                a.po.len() == a.pre_w * rot_mul && a.po_lookups.len() == a.po.len(),
                "AIR {} po len mismatch",
                a.air_idx
            );
            ensure!(
                a.fro.len() == 4 * a.num_groups,
                "AIR {} fro len mismatch",
                a.air_idx
            );

            // Kind 0: MAIN
            for (idx, (&val, &mult)) in a.mo.iter().zip(a.mo_lookups.iter()).enumerate() {
                let col_idx = if a.need_rot { idx / 2 } else { idx };
                let is_next = a.need_rot && (idx % 2 == 1);
                let adv = !a.need_rot || is_next;
                let is_kind_last = idx + 1 == a.mo.len();
                let prev_acc_m = acc_m;
                let prev_pow_m = pow_m;
                let eff_pow = if is_next {
                    prev_pow_m * w.lambda_stack
                } else {
                    prev_pow_m
                };
                acc_m = prev_acc_m + val * eff_pow;
                if adv {
                    pow_m = prev_pow_m * lam_sq;
                }

                let mut r = base_row();
                r.m_open = F::ONE;
                r.is_cont_proof = F::ONE;
                r.tidx = F::from_usize(tidx);
                r.total_slices = F::from_usize(total_slices);
                r.tx_en = [F::ONE; D_EF];
                r.tx_val = ef_to_array(val);
                r.lookup_mult = F::from_usize(mult);
                r.sidx = F::from_usize(a.sidx);
                r.air_idx = F::from_usize(a.air_idx);
                r.log_h = F::from_usize(a.log_h);
                r.h_eff = F::from_usize(a.h_eff);
                r.need_rot = F::from_bool(a.need_rot);
                r.num_pvs = F::from_usize(a.public_values.len());
                r.common_w = F::from_usize(a.common_w);
                r.cached_w = F::from_usize(a.cached_w);
                r.pre_w = F::from_usize(a.pre_w);
                r.num_cstrs = F::from_usize(a.num_cstrs);
                r.num_groups = F::from_usize(a.num_groups);
                r.num_nodes = F::from_usize(a.num_nodes);
                r.num_interactions = F::from_usize(a.num_interactions);
                r.open_is_main = F::ONE;
                r.open_kind = F::from_usize(OPEN_KIND_MAIN);
                r.col_idx = F::from_usize(col_idx);
                r.is_next = F::from_bool(is_next);
                r.is_air_open_first = F::from_bool(idx == 0);
                r.is_kind_last = F::from_bool(is_kind_last);
                r.adv_col_pow = F::from_bool(adv);
                r.cur_pow = ef_to_array(prev_pow_m);
                r.eff_pow = ef_to_array(eff_pow);
                r.prev_acc_m = ef_to_array(prev_acc_m);
                r.acc_m = ef_to_array(acc_m);
                r.prev_pow_m = ef_to_array(prev_pow_m);
                r.pow_m = ef_to_array(pow_m);
                r.prev_acc_p = ef_to_array(acc_p);
                r.acc_p = ef_to_array(acc_p);
                r.prev_pow_p = ef_to_array(pow_p);
                r.pow_p = ef_to_array(pow_p);
                r.prev_acc_f = ef_to_array(acc_f);
                r.acc_f = ef_to_array(acc_f);
                r.prev_pow_f = ef_to_array(pow_f);
                r.pow_f = ef_to_array(pow_f);
                rows.push(r);
                tidx += 4;
            }

            // Kind 1: PRE
            for (idx, (&val, &mult)) in a.po.iter().zip(a.po_lookups.iter()).enumerate() {
                let col_idx = if a.need_rot { idx / 2 } else { idx };
                let is_next = a.need_rot && (idx % 2 == 1);
                let adv = !a.need_rot || is_next;
                let is_kind_last = idx + 1 == a.po.len();
                let is_air_open_last = is_kind_last && a.num_groups == 0;
                let prev_acc_p = acc_p;
                let prev_pow_p = pow_p;
                let eff_pow = if is_next {
                    prev_pow_p * w.lambda_stack
                } else {
                    prev_pow_p
                };
                acc_p = prev_acc_p + val * eff_pow;
                if adv {
                    pow_p = prev_pow_p * lam_sq;
                }

                let mut r = base_row();
                r.m_open = F::ONE;
                r.is_cont_proof = F::ONE;
                r.tidx = F::from_usize(tidx);
                r.total_slices = F::from_usize(total_slices);
                r.tx_en = [F::ONE; D_EF];
                r.tx_val = ef_to_array(val);
                r.lookup_mult = F::from_usize(mult);
                r.sidx = F::from_usize(a.sidx);
                r.air_idx = F::from_usize(a.air_idx);
                r.need_rot = F::from_bool(a.need_rot);
                r.common_w = F::from_usize(a.common_w);
                r.pre_w = F::from_usize(a.pre_w);
                r.num_groups = F::from_usize(a.num_groups);
                r.open_is_pre = F::ONE;
                r.open_kind = F::from_usize(OPEN_KIND_PRE);
                r.col_idx = F::from_usize(col_idx);
                r.is_next = F::from_bool(is_next);
                r.is_kind_last = F::from_bool(is_kind_last);
                r.is_air_open_last = F::from_bool(is_air_open_last);
                r.is_mode_last = F::from_bool(is_last_air && is_air_open_last);
                r.adv_col_pow = F::from_bool(adv);
                r.cur_pow = ef_to_array(prev_pow_p);
                r.eff_pow = ef_to_array(eff_pow);
                r.prev_acc_m = ef_to_array(acc_m);
                r.acc_m = ef_to_array(acc_m);
                r.prev_pow_m = ef_to_array(pow_m);
                r.pow_m = ef_to_array(pow_m);
                r.prev_acc_p = ef_to_array(prev_acc_p);
                r.acc_p = ef_to_array(acc_p);
                r.prev_pow_p = ef_to_array(prev_pow_p);
                r.pow_p = ef_to_array(pow_p);
                r.prev_acc_f = ef_to_array(acc_f);
                r.acc_f = ef_to_array(acc_f);
                r.prev_pow_f = ef_to_array(pow_f);
                r.pow_f = ef_to_array(pow_f);
                rows.push(r);
                tidx += 4;
            }

            // Kind 2: FR
            let mut fr_r = EF::ZERO;
            for (idx, &val) in a.fro.iter().enumerate() {
                let gi = idx / 4;
                let sub = idx % 4;
                if sub == 0 {
                    fr_r = EF::ZERO;
                }
                let prev_fr_r = fr_r;
                fr_r = prev_fr_r + val * basis[sub];
                let is_kind_last = idx + 1 == a.fro.len();
                let prev_acc_f = acc_f;
                let prev_pow_f = pow_f;
                acc_f = prev_acc_f + val * prev_pow_f;
                pow_f = prev_pow_f * lam_sq;

                let mut r = base_row();
                r.m_open = F::ONE;
                r.is_cont_proof = F::ONE;
                r.tidx = F::from_usize(tidx);
                r.total_slices = F::from_usize(total_slices);
                r.tx_en = [F::ONE; D_EF];
                r.tx_val = ef_to_array(val);
                r.sidx = F::from_usize(a.sidx);
                r.air_idx = F::from_usize(a.air_idx);
                r.need_rot = F::from_bool(a.need_rot);
                r.common_w = F::from_usize(a.common_w);
                r.pre_w = F::from_usize(a.pre_w);
                r.num_groups = F::from_usize(a.num_groups);
                r.open_is_fr = F::ONE;
                r.open_kind = F::TWO;
                r.col_idx = F::from_usize(idx);
                r.is_kind_last = F::from_bool(is_kind_last);
                r.is_air_open_last = F::from_bool(is_kind_last);
                r.is_mode_last = F::from_bool(is_last_air && is_kind_last);
                r.adv_col_pow = F::ONE;
                r.fr_sub[sub] = F::ONE;
                r.fr_gi = F::from_usize(gi);
                r.prev_fr_r = ef_to_array(prev_fr_r);
                r.fr_r_acc = ef_to_array(fr_r);
                r.cur_pow = ef_to_array(prev_pow_f);
                r.eff_pow = ef_to_array(prev_pow_f);
                r.prev_acc_m = ef_to_array(acc_m);
                r.acc_m = ef_to_array(acc_m);
                r.prev_pow_m = ef_to_array(pow_m);
                r.pow_m = ef_to_array(pow_m);
                r.prev_acc_p = ef_to_array(acc_p);
                r.acc_p = ef_to_array(acc_p);
                r.prev_pow_p = ef_to_array(pow_p);
                r.pow_p = ef_to_array(pow_p);
                r.prev_acc_f = ef_to_array(prev_acc_f);
                r.acc_f = ef_to_array(acc_f);
                r.prev_pow_f = ef_to_array(prev_pow_f);
                r.pow_f = ef_to_array(pow_f);
                rows.push(r);
                tidx += 4;
            }
        }
        ensure!(tidx == tidx_p3_start, "tidx_p3_start mismatch");
        ensure!(
            acc_m == acc_m_fin && acc_p == acc_p_fin && acc_f == acc_f_fin,
            "3-acc mismatch"
        );

        // Mode 6: m_p3 (8 rows)
        let mu_pow_hi = if mu_pow_en {
            let raw = w.mu_pow_sample.as_canonical_u32();
            ensure!(
                (raw & ((1u32 << w.mu_pow_bits) - 1)) == 0,
                "invalid WHIR mu PoW sample"
            );
            F::from_u32(raw >> w.mu_pow_bits)
        } else {
            F::ZERO
        };
        let mu_pow2 = if mu_pow_en {
            F::from_u64(1u64 << w.mu_pow_bits)
        } else {
            F::ZERO
        };
        for st in 0..8usize {
            let mut r = base_row();
            r.m_p3 = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_p3_0 = F::from_bool(st == 0);
            r.is_p3_1 = F::from_bool(st == 1);
            r.is_mode_last = F::from_bool(st == 7);
            r.is_proof_last = F::from_bool(st == 7);
            r.tidx = F::from_usize(tidx);
            r.total_slices = F::from_usize(total_slices);
            if st == 0 || st == 1 {
                r.prev_acc_m = ef_to_array(acc_m);
                r.prev_pow_m = ef_to_array(pow_m);
                r.prev_acc_p = ef_to_array(acc_p);
                r.prev_pow_p = ef_to_array(pow_p);
                r.prev_acc_f = ef_to_array(acc_f);
                r.prev_pow_f = ef_to_array(pow_f);
            }
            match st {
                0 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.lambda_stack);
                    tidx += 4;
                }
                1 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.gamma_wrap);
                    tidx += 4;
                }
                2 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.lambda_wrap);
                    tidx += 4;
                }
                3 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ZERO;
                    r.tx_val = ef_to_array(w.stacking_mu_tilde);
                    tidx += 4;
                }
                4 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.eps_stack);
                    tidx = tidx_mu_pow;
                }
                5 => {
                    r.is_pow_obs = F::ONE;
                    r.pow_active = F::from_bool(mu_pow_en);
                    r.tx_en[0] = F::from_bool(mu_pow_en);
                    r.tx_sample = F::ZERO;
                    r.tx_val[0] = if mu_pow_en { w.mu_pow_witness } else { F::ZERO };
                    tidx += usize::from(mu_pow_en);
                }
                6 => {
                    r.is_pow_smp = F::ONE;
                    r.pow_active = F::from_bool(mu_pow_en);
                    r.pow_check_en = F::from_bool(mu_pow_en);
                    r.pow_bits = F::from_usize(w.mu_pow_bits);
                    r.pow_hi = mu_pow_hi;
                    r.pow2_bits = mu_pow2;
                    r.tx_en[0] = F::from_bool(mu_pow_en);
                    r.tx_sample = F::ONE;
                    r.tx_val[0] = if mu_pow_en { w.mu_pow_sample } else { F::ZERO };
                    tidx += usize::from(mu_pow_en);
                }
                7 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.mu);
                    tidx += 4;
                }
                _ => unreachable!(),
            }
            rows.push(r);
        }
        ensure!(tidx == tidx_whir_start, "tidx_whir_start mismatch");
        outputs.push((tidx_whir_start, raw_stack_target_fin));
    }

    let height = rows.len().max(min_height).next_power_of_two();
    let pad = ZkHeaderAndOpeningsCols {
        slot1_en: slot1_f,
        ..Default::default()
    };
    rows.resize(height, pad);
    let width = ZkHeaderAndOpeningsCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        let slice = flat.len();
        flat.resize(slice + width, F::ZERO);
        let dst: &mut ZkHeaderAndOpeningsCols<F> =
            core::borrow::BorrowMut::borrow_mut(&mut flat[slice..slice + width]);
        *dst = r;
    }
    Ok((RowMajorMatrix::new(flat, width), outputs))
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

    fn rand_dig(rng: &mut rand::rngs::StdRng) -> Digest {
        core::array::from_fn(|_| random_f(rng))
    }

    #[test]
    fn test_zk_header_and_openings_air_two_proofs_with_and_without_pow() {
        let mut rng = os_rng().expect("os rng");
        // Exercise all 8 trailer residues (`pub_pad_len = 0..=7`, including the 3-row 9-limb case!).
        for extra_pvs in 0..8usize {
            let mut make_w = |proof_idx: usize| {
                let n_max = 8usize;
                let m_stack = 12usize;
                let pv_len0 = 2 + extra_pvs;
                let l_pv = 2 + pv_len0;
                let mut hdr_p = [F::ZERO; SCHEDULE_HEADER_LEN];
                hdr_p[1] = F::from_usize(n_max);
                hdr_p[2] = F::from_usize(m_stack);
                hdr_p[7] = F::TWO; // 2 AIRs
                hdr_p[10] = F::from_usize(4); // logup_pow_bits
                hdr_p[11] = F::ZERO; // mu_pow_bits = 0
                hdr_p[15] = F::from_usize(3);
                hdr_p[16] = F::from_usize(2);
                hdr_p[17] = F::from_usize(1);
                hdr_p[23] = F::from_usize(l_pv);
                hdr_p[24] =
                    F::from_usize(vlean_zk_verify::transcript::public_stmt_trailer_pad(l_pv));
                let airs = vec![
                    HeaderAirWitness {
                        sidx: 0,
                        air_idx: 1,
                        log_h: 8,
                        h_eff: 128,
                        need_rot: true,
                        common_w: 2,
                        cached_w: 0,
                        pre_w: 3,
                        num_cstrs: 1,
                        num_groups: 1,
                        num_nodes: 4,
                        num_interactions: 1,
                        public_values: (0..pv_len0).map(|_| random_f(&mut rng)).collect(),
                        pv_lookups: vec![1; pv_len0],
                        mo: (0..4).map(|_| random_ef(&mut rng)).collect(),
                        po: (0..6).map(|_| random_ef(&mut rng)).collect(),
                        fro: (0..4).map(|_| random_ef(&mut rng)).collect(),
                        mo_lookups: vec![1; 4],
                        po_lookups: vec![1; 6],
                    },
                    HeaderAirWitness {
                        sidx: 1,
                        air_idx: 0,
                        log_h: 7,
                        h_eff: 64,
                        need_rot: false,
                        common_w: 1,
                        cached_w: 0,
                        pre_w: 3,
                        num_cstrs: 0,
                        num_groups: 0,
                        num_nodes: 1,
                        num_interactions: 0,
                        public_values: vec![],
                        pv_lookups: vec![],
                        mo: vec![random_ef(&mut rng)],
                        po: (0..3).map(|_| random_ef(&mut rng)).collect(),
                        fro: vec![],
                        mo_lookups: vec![1],
                        po_lookups: vec![1; 3],
                    },
                ];
                let pow_hi = random_f(&mut rng).as_canonical_u32() >> 4;
                ProofHeaderOpeningsWitness {
                    proof_idx,
                    hdr_p,
                    vk_digest: rand_dig(&mut rng),
                    pre_commit: rand_dig(&mut rng),
                    transcript_salt: rand_dig(&mut rng),
                    common_main_commit: rand_dig(&mut rng),
                    fraction_commit: rand_dig(&mut rng),
                    sumcheck_masks_commit: rand_dig(&mut rng),
                    airs,
                    logup_pow_bits: 4,
                    logup_pow_witness: random_f(&mut rng),
                    logup_pow_sample: F::from_u32(pow_hi << 4),
                    alpha: random_ef(&mut rng),
                    beta: random_ef(&mut rng),
                    logup_chal_lookups: 2,
                    xi: (0..n_max).map(|_| random_ef(&mut rng)).collect(),
                    xi_lookups: vec![2; n_max],
                    gamma_cstr: random_ef(&mut rng),
                    gamma_rg: random_ef(&mut rng),
                    lambda_logup: random_ef(&mut rng),
                    mu_air: random_ef(&mut rng),
                    f_at_r: random_ef(&mut rng),
                    libra_g: random_ef(&mut rng),
                    lambda_g: random_ef(&mut rng),
                    g_r_target: random_ef(&mut rng),
                    lambda_stack: random_ef(&mut rng),
                    gamma_wrap: random_ef(&mut rng),
                    lambda_wrap: random_ef(&mut rng),
                    stacking_mu_tilde: random_ef(&mut rng),
                    eps_stack: random_ef(&mut rng),
                    qw_at_u: random_ef(&mut rng),
                    h_u_target: random_ef(&mut rng),
                    mu_pow_bits: 0,
                    mu_pow_witness: F::ZERO,
                    mu_pow_sample: F::ZERO,
                    mu: random_ef(&mut rng),
                    mu_pow_pre: random_ef(&mut rng),
                    mu_pow_fr: random_ef(&mut rng),
                    whir_claim: random_ef(&mut rng),
                }
            };

            let (trace, outs) =
                generate_header_openings_trace(&[make_w(0), make_w(1)], true, 128).expect("trace");
            assert_eq!(outs.len(), 2);

            let air = ZkHeaderAndOpeningsAir {
                child_enable_bus: ChildEnableBus::new(0),
                header_bus: ScheduleHeaderBus::new(1),
                air_meta_bus: ScheduleAirMetaBus::new(2),
                child_key_bus: ChildKeyBus::new(3),
                transcript_bus: TranscriptBus::new(4),
                pow_bus: PowerCheckerBus::new(5),
                exp_bits_len_bus: ExpBitsLenBus::new(17),
                right_shift_bus: RightShiftBus::new(6),
                child_pv_bus: ChildPvLookupBus::new(7),
                logup_challenges_bus: LogUpChallengesBus::new(8),
                challenge_vec_bus: ChallengeVecLookupBus::new(9),
                col_open_bus: ColumnOpeningLookupBus::new(10),
                logup_fr_bus: LogUpFractionInputBus::new(11),
                zc_f_at_r_bus: ZeroCheckFAtRBus::new(12),
                libra_end_bus: LibraZeroCheckEndBus::new(13),
                stacking_end_bus: StackingEndBus::new(14),
                stacking_q_out_bus: StackingQOutputBus::new(15),
                phase3_to_4_bus: Phase3To4Bus::new(16),
            };
            let air_ref: AirRef<SC> = Arc::new(air);
            let h = trace.height();
            let air_vk =
                extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");

            for row in 0..h {
                let vals = eval_row_base_raw(
                    &air_vk,
                    &[],
                    &trace.values,
                    &[],
                    row,
                    (row + 1) % h,
                    F::from_bool(row == 0),
                    F::from_bool(row + 1 == h),
                    F::from_bool(row + 1 < h),
                );
                for (ci, &cid) in air_vk.constraints.iter().enumerate() {
                    assert_eq!(
                        vals[cid],
                        F::ZERO,
                        "extra_pvs={extra_pvs} constraint {ci} failed at row {row}"
                    );
                }
            }
        }
    }
}
