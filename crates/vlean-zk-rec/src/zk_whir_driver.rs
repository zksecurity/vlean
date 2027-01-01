//! Phase 4–5 ZK-SWIRL verifier conductor AIR (`ZkWhirDriverAir`, AIR 26).
//!
//! Completes the HVZK-WHIR rounds and Construction 7.2 Masked Base Case for 1 or 2 child proofs
//! (`slot1_en` bound on `ChildEnableBus`) with only 4 `TranscriptBus` slots per row:
//! - Mode 0 (`m_init`, steps `0..=3`): receives `Phase3To4Bus`, looks up `ScheduleHeaderBus`,
//!   serves `SaltedCommitmentsBus` for `(0,0), (0,1), (0,2), (4,0)`, computes `beta_base^{1..5}`,
//!   looks up `2^t`, `final_len`, `2^{n_max-1}`, `2^{m_stack-1}`, and authenticates `omega_rs_init`
//!   via `PowerCheckerBus` + `ExpBitsLenBus(TWO_ADIC_GEN_27, 2^{27 - log_rs_init}, 27)`.
//! - Mode 1 (`m_add_mask`): emits additive sum terms (`BaseCaseTargetTermBus`) and eval stream
//!   headers (`CovectorStartBus`) for mask 0 (`VEC_R`, deg 7) and mask 1 (`VEC_U`, deg 2).
//! - Mode 2 (`m_round_sc`): for each WHIR round `r = 0..num_whir_rounds - 1`, observes `mu_tilde_r`,
//!   samples `eps_r`, receives `WhirSumcheckEndBus` + `WhirAlphaStreamBus`, emits additive sum &
//!   rescaled eval streams for `sc_mask_id = 2 + r`.
//! - Mode 3 (`m_round_hdr`): for non-final round `r`, observes `codeword_commits[r]` &
//!   `cs_mask_commits[r]` (serving `SaltedCommitmentsBus`), draws `z0`, observes `y0`, checks
//!   `query_pow`.
//! - Mode 4 (`m_z_sq`): unified repeated-squaring + `eval_eq_mle(alphas[j..t], z_pow_left)` loop
//!   for `z0` and each query `zi`, sending BOTH the `W_final` source stream (`poly_id = 0`) and
//!   the rescaled code-switch mask stream (`poly_id = 1 + cs_mask_id`) onto `CovectorStartBus`.
//! - Mode 5 (`m_round_q`): streams the `16` coset rows per query for non-final rounds (`r == 0`
//!   via 3× `LeafMuBatchBus`, `r > 0` via `OpenedEfBus`) AND BaseCase source spot checks
//!   (`is_base_src == 1`, connecting `OpenedEfBus` + `ZkWhirFoldingBus` + `BaseCaseSpotResultBus`).
//! - Mode 6 (`m_round_gamma`): authenticates carried `gamma` and advances `r`, `log_rs`, `omega_rs`,
//!   and `inv_2k_rem`.
//! - Mode 7 (`m_base_hdr`, steps `0..=8`): authenticates `beta_base`, observes `fresh_main_commit`,
//!   `fresh_masks_commit` (serving `SaltedCommitmentsBus`), `mu_g`, draws `gamma_fin`, receives
//!   `BlindedTranscriptBus`, `EqPolyResultBus(prefix)`, and `BaseCaseTargetResultBus`, checks
//!   `base_pow`, and authenticates `omega_mask`.
//! - Mode 8 (`m_eq_suffix`): receives `eq_suffix[0..final_len]` from `EqPolyResultBus` and sends
//!   `prefix * eq_suffix[c]` onto `BaseCaseTargetTermBus`.
//! - Mode 9 (`m_mask_spot`): draws each mask query `bit_src`, looks up `w_pt` on `ExpBitsLenBus`,
//!   receives `fresh_val` + `carried_val` on `OpenedEfBus`, and receives `BaseCaseSpotResultBus`
//!   for every `mask_id = 0..total_masks - 1`.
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
    interaction::InteractionBuilder, BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing, PrimeField32, TwoAdicField};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{Digest, DIGEST_SIZE, D_EF, EF, F};

use crate::{
    assert_ext_eq,
    base_case_cov::CovectorStartBus,
    base_case_spot::BaseCaseSpotResultBus,
    base_case_target::{BaseCaseTargetResultBus, BaseCaseTargetTermBus},
    blinded_coeff::BlindedTranscriptBus,
    ef_to_array,
    eq_eval::{ChallengeVecLookupBus, EqPolyResultBus, VEC_R, VEC_U, VEC_WHIR_ALPHA},
    ext_add, ext_mul, ext_scale, ext_sub,
    leaf_sponge::{LeafMuBatchBus, OpenedEfBus},
    salted_merkle::SaltedCommitmentsBus,
    schedule_dag::{ChildEnableBus, ScheduleCommitDescBus, ScheduleHeaderBus, SCHEDULE_HEADER_LEN},
    whir_rounds::{WhirAlphaStreamBus, WhirSumcheckEndBus, ZkWhirFoldingBus},
    zk_header_openings::Phase3To4Bus,
};

/// Tag on `EqPolyResultBus` for `prefix = eval_mobius_eq_mle(u[..t], alphas[..t])`.
pub const EQ_TAG_WHIR_PREFIX: usize = 3;
/// Tag on `EqPolyResultBus` for `eq_suffix[c] = eval_eq_mle(u[t..], bits(c))`.
pub const EQ_TAG_WHIR_SUFFIX: usize = 4;

/// Maximum number of masks supported in one-hot mask spot checks (`2 + 4 + 3 = 9 <= 10`).
pub const MAX_MASKS_OH: usize = 10;

/// BabyBear `2^27`-th primitive root of unity (`F::two_adic_generator(27)`).
#[inline]
pub fn babybear_two_adic_gen_27() -> F {
    F::two_adic_generator(27)
}

/// BabyBear `2^4`-th primitive root of unity (`F::two_adic_generator(4)`).
#[inline]
pub fn babybear_omega_4() -> F {
    F::two_adic_generator(4)
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZkWhirDriverCols<T> {
    pub is_valid: T,
    pub slot1_en: T,
    pub proof_idx: T,
    pub tidx: T,

    /// Mutually exclusive mode booleans (sum == `is_valid`):
    pub m_init: T,
    pub m_add_mask: T,
    pub m_round_sc: T,
    pub m_round_hdr: T,
    pub m_z_sq: T,
    pub m_round_q: T,
    pub m_round_gamma: T,
    pub m_base_hdr: T,
    pub m_eq_suffix: T,
    pub m_mask_spot: T,

    pub step: T,
    pub step_oh: [T; 10],
    pub is_mode_last: T,
    pub is_proof_last: T,
    pub is_cont_proof: T,

    /// Cached degree-2 helper indicators keeping all gates & interaction counts <= degree 3
    pub is_init_0: T,
    pub is_pow_obs: T,
    pub is_pow_smp: T,
    pub pow_check_en: T,
    pub commit_serve_en: T,
    pub add_cov_start_en: T,
    pub sc_alpha_en: T,
    pub z_sq_wfinal_en: T,
    pub z_sq_switch_en: T,
    pub q_is_r0: T,
    pub q_is_later: T,
    pub q_is_base_src: T,
    pub q_draw_en: T,
    pub base_hdr_6: T,
    pub exp_omega_en: T,

    /// 4-slot transcript consumer
    pub tx_en: [T; D_EF],
    pub tx_sample: T,
    pub tx_val: [T; D_EF],

    /// Cached ScheduleHeaderBus fields carried across the proof
    pub hdr_p: [T; SCHEDULE_HEADER_LEN],
    pub total_folds_t: T,
    pub pow2_t: T,
    pub final_len: T,
    pub scale_m0: T,
    pub scale_m1: T,
    pub total_blinded_coeffs: T,

    /// PoW helpers (for query_pow and base_pow)
    pub pow_active: T,
    pub pow_bits: T,
    pub pow_hi: T,
    pub pow2_bits: T,

    /// PowerCheckerBus / ExpBitsLenBus shared lookup fields
    pub pow_lkp_en: T,
    pub pow_lkp_log: T,
    pub pow_lkp_exp: T,
    pub exp_lkp_en: T,
    pub exp_base: T,
    pub exp_bit_src: T,
    pub exp_num_bits: T,
    pub exp_result: T,

    /// SaltedCommitmentsBus serving state (active on `commit_serve_en == 1`)
    pub cm_major: T,
    pub cm_minor: T,
    pub cm_tree_k: T,
    pub cm_has_salt: T,
    pub cm_leaf_w: T,
    pub cm_depth: T,
    pub cm_root: [T; DIGEST_SIZE],
    pub cm_lookups: T,

    /// Phase 3->4 carried commitments and scalars
    pub common_main_commit: [T; DIGEST_SIZE],
    pub pre_commit: [T; DIGEST_SIZE],
    pub fraction_commit: [T; DIGEST_SIZE],
    pub sumcheck_masks_commit: [T; DIGEST_SIZE],
    pub mu: [T; D_EF],
    pub mu_pow_pre: [T; D_EF],
    pub mu_pow_fr: [T; D_EF],
    pub libra_g: [T; D_EF],
    pub g_r_target: [T; D_EF],
    pub stacking_mu_tilde: [T; D_EF],
    pub h_u_target: [T; D_EF],

    /// Running WHIR round state
    pub whir_round: T,
    pub round_oh: [T; 4],
    pub is_last_round: T,
    pub log_rs: T,
    pub omega_rs: T,
    pub omega_mask: T,
    pub t_r: T,
    pub inv_2k_rem: T,
    pub tidx_sc_end: T,
    pub claim: [T; D_EF],
    pub prev_claim: [T; D_EF],
    pub extra_target_acc: [T; D_EF],
    pub prev_extra_target: [T; D_EF],
    pub bp: [T; D_EF],
    pub cur_bp: [T; D_EF],
    pub beta_base: [T; D_EF],
    pub beta_2: [T; D_EF],
    pub beta_3: [T; D_EF],
    pub beta_4: [T; D_EF],
    pub beta_5: [T; D_EF],

    /// Per-round sumcheck & code-switch state
    pub mu_tilde_r: [T; D_EF],
    pub eps_r: [T; D_EF],
    pub eps_r_inv: [T; D_EF],
    pub eps_inv_scaled: [T; D_EF],
    pub round_z0: [T; D_EF],
    /// Multiplicative inverse of `round_z0`, proving `z0 != 0` on `m_round_hdr` (degree 3).
    pub z0_inv: [T; D_EF],
    pub round_y0: [T; D_EF],
    pub round_gamma: [T; D_EF],
    pub gamma_pow: [T; D_EF],
    pub next_gamma_pow: [T; D_EF],
    pub gamma_pow_scaled: [T; D_EF],
    pub cw_commit_buf: [T; DIGEST_SIZE],

    /// `m_add_mask` & `m_round_sc` sub-state
    pub mask_phase_is_m1: T,
    pub var_idx: T,
    pub deg_idx: T,
    pub is_deg_zero: T,
    pub is_deg_last: T,
    pub add_poly_id: T,
    pub add_chal: [T; D_EF],
    pub add_term: [T; D_EF],

    /// `m_z_sq` sub-state (repeated squaring + eq_mle)
    pub is_z0_sq: T,
    pub sq_in_eq: T,
    pub sq_alpha_idx: T,
    pub z_orig: [T; D_EF],
    pub z_sq_cur: [T; D_EF],
    pub z_sq_next: [T; D_EF],
    pub sq_alpha: [T; D_EF],
    pub sq_az: [T; D_EF],
    pub sq_step_k: [T; D_EF],
    pub sq_prev_eq: [T; D_EF],
    pub sq_eq_acc: [T; D_EF],

    /// `m_round_q` & `m_mask_spot` query sub-state
    pub query_idx: T,
    pub coset_row: T,
    pub is_coset_first: T,
    pub is_coset_last: T,
    pub q_bit_src: T,
    pub q_zi_root: T,
    pub q_zi: T,
    pub q_tw: T,
    pub q_yi: [T; D_EF],
    pub mu_acc0: [T; D_EF],
    pub mu_acc1: [T; D_EF],
    pub mu_acc2: [T; D_EF],
    pub cw_val: [T; D_EF],
    pub g_val: [T; D_EF],

    /// BaseCase state (carried across `m_base_hdr`, `m_eq_suffix`, `m_round_q` base_src, `m_mask_spot`)
    pub joint_target: [T; D_EF],
    pub mu_g: [T; D_EF],
    pub gamma_fin: [T; D_EF],
    pub prefix: [T; D_EF],
    pub eq_suffix_val: [T; D_EF],
    pub eq_suffix_rot_unused: [T; D_EF],
    pub c_shifted: T,
    pub mask_id: T,
    pub mask_oh: [T; MAX_MASKS_OH],
    pub mask_is_sc: T,
    pub mask_poly_len: T,
    pub carried_major: T,
    pub carried_minor: T,
    pub carried_ef_idx: T,

    /// Shared `CovectorStartBus` payload fields (used by `add_cov_start_en`, `sc_alpha_en`,
    /// `z_sq_wfinal_en`, `z_sq_switch_en` — mutually exclusive!)
    pub cov_send_en: T,
    pub cov_poly_id: T,
    pub cov_start: T,
    pub cov_len: T,
    pub cov_init: [T; D_EF],
    pub cov_point: [T; D_EF],

    /// Shared `BaseCaseTargetTermBus` payload fields (used by `m_add_mask`, `m_round_sc` sum rows, `m_eq_suffix`)
    pub term_send_en: T,
    pub term_poly_id: T,
    pub term_coeff_idx: T,
    pub term_val: [T; D_EF],
}

#[derive(Clone, Debug)]
pub struct ZkWhirDriverAir {
    pub child_enable_bus: ChildEnableBus,
    pub header_bus: ScheduleHeaderBus,
    pub commit_desc_bus: ScheduleCommitDescBus,
    pub phase3_to_4_bus: Phase3To4Bus,
    pub transcript_bus: TranscriptBus,
    pub pow_bus: PowerCheckerBus,
    pub right_shift_bus: RightShiftBus,
    pub exp_bits_len_bus: ExpBitsLenBus,
    pub salted_commitments_bus: SaltedCommitmentsBus,
    pub leaf_mu_batch_bus: LeafMuBatchBus,
    pub opened_ef_bus: OpenedEfBus,
    pub whir_folding_bus: ZkWhirFoldingBus,
    pub whir_alpha_stream_bus: WhirAlphaStreamBus,
    pub whir_sc_end_bus: WhirSumcheckEndBus,
    pub challenge_vec_bus: ChallengeVecLookupBus,
    pub eq_poly_result_bus: EqPolyResultBus,
    pub blinded_tx_bus: BlindedTranscriptBus,
    pub covector_start_bus: CovectorStartBus,
    pub base_target_term_bus: BaseCaseTargetTermBus,
    pub base_target_result_bus: BaseCaseTargetResultBus,
    pub base_spot_result_bus: BaseCaseSpotResultBus,
    pub k_whir: usize,
}

impl BaseAir<F> for ZkWhirDriverAir {
    fn width(&self) -> usize {
        ZkWhirDriverCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZkWhirDriverAir {}
impl PartitionedBaseAir<F> for ZkWhirDriverAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZkWhirDriverAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &ZkWhirDriverCols<AB::Var> = (*loc).borrow();
            let nr: &ZkWhirDriverCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.slot1_en,
            l.proof_idx,
            l.m_init,
            l.m_add_mask,
            l.m_round_sc,
            l.m_round_hdr,
            l.m_z_sq,
            l.m_round_q,
            l.m_round_gamma,
            l.m_base_hdr,
            l.m_eq_suffix,
            l.m_mask_spot,
            l.is_mode_last,
            l.is_proof_last,
            l.is_cont_proof,
            l.is_init_0,
            l.is_pow_obs,
            l.is_pow_smp,
            l.pow_check_en,
            l.commit_serve_en,
            l.add_cov_start_en,
            l.sc_alpha_en,
            l.z_sq_wfinal_en,
            l.z_sq_switch_en,
            l.q_is_r0,
            l.q_is_later,
            l.q_is_base_src,
            l.q_draw_en,
            l.base_hdr_6,
            l.exp_omega_en,
            l.tx_sample,
            l.pow_active,
            l.pow_lkp_en,
            l.exp_lkp_en,
            l.is_last_round,
            l.mask_phase_is_m1,
            l.is_deg_zero,
            l.is_deg_last,
            l.is_z0_sq,
            l.sq_in_eq,
            l.is_coset_first,
            l.is_coset_last,
            l.mask_is_sc,
            l.cov_send_en,
            l.term_send_en,
        ] {
            builder.assert_bool(bit);
        }
        for k in 0..10 {
            builder.assert_bool(l.step_oh[k]);
        }
        for k in 0..4 {
            builder.assert_bool(l.round_oh[k]);
            builder.assert_bool(l.tx_en[k]);
        }
        for k in 0..MAX_MASKS_OH {
            builder.assert_bool(l.mask_oh[k]);
        }

        // Constant slot1_en bound on row 0 via ChildEnableBus
        builder.when_transition().assert_eq(n.slot1_en, l.slot1_en);
        self.child_enable_bus.0.lookup_key(
            builder,
            [l.slot1_en.into()],
            l.is_init_0 * (AB::Expr::ONE - l.proof_idx),
        );

        // Modes partition is_valid
        let mode_sum: AB::Expr = l.m_init
            + l.m_add_mask
            + l.m_round_sc
            + l.m_round_hdr
            + l.m_z_sq
            + l.m_round_q
            + l.m_round_gamma
            + l.m_base_hdr
            + l.m_eq_suffix
            + l.m_mask_spot;
        builder.assert_eq(mode_sum, l.is_valid);

        // Fixed-step one-hot partition (`m_init` 0..3, `m_round_hdr` 0..7, `m_base_hdr` 0..8)
        let m_fixed: AB::Expr = l.m_init + l.m_round_hdr + l.m_base_hdr;
        let mut oh_sum = AB::Expr::ZERO;
        let mut oh_val = AB::Expr::ZERO;
        for k in 0..10 {
            oh_sum += l.step_oh[k].into();
            oh_val += l.step_oh[k] * AB::Expr::from_usize(k);
        }
        builder.assert_eq(oh_sum, m_fixed.clone());
        builder.assert_eq(oh_val, m_fixed * l.step);

        // Round one-hot partition on active proof rows
        let roh_sum: AB::Expr = l.round_oh[0] + l.round_oh[1] + l.round_oh[2] + l.round_oh[3];
        let roh_val: AB::Expr =
            l.round_oh[1] + AB::Expr::TWO * l.round_oh[2] + AB::Expr::from_u32(3) * l.round_oh[3];
        builder.assert_eq(roh_sum, l.is_valid);
        builder.assert_eq(roh_val, l.is_valid * l.whir_round);

        // Helper degree-2 indicators
        builder.assert_eq(l.is_init_0, l.m_init * l.step_oh[0]);
        builder.assert_eq(
            l.is_pow_obs,
            l.m_round_hdr * l.step_oh[6] + l.m_base_hdr * l.step_oh[7],
        );
        builder.assert_eq(
            l.is_pow_smp,
            l.m_round_hdr * l.step_oh[7] + l.m_base_hdr * l.step_oh[8],
        );
        builder.assert_eq(l.pow_check_en, l.is_pow_smp * l.pow_active);
        builder.assert_eq(
            l.commit_serve_en,
            l.m_init
                + l.m_round_hdr * (l.step_oh[1] + l.step_oh[3])
                + l.m_base_hdr * (l.step_oh[2] + l.step_oh[4]),
        );
        builder.assert_eq(l.add_cov_start_en, l.m_add_mask * l.is_deg_zero);
        builder.assert_eq(l.base_hdr_6, l.m_base_hdr * l.step_oh[6]);
        builder.assert_eq(
            l.exp_omega_en,
            l.m_init * l.step_oh[1] + l.m_base_hdr * l.step_oh[8],
        );
        builder.assert_eq(l.is_cont_proof, l.is_valid * (AB::Expr::ONE - l.is_init_0));
        builder.assert_eq(l.is_proof_last, l.m_mask_spot * l.is_mode_last);
        builder.assert_eq(
            l.cov_send_en,
            l.add_cov_start_en + l.sc_alpha_en + l.z_sq_wfinal_en + l.z_sq_switch_en,
        );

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

        // Carry proof-level constants across n.is_cont_proof
        for k in 0..SCHEDULE_HEADER_LEN {
            builder
                .when_transition()
                .when(n.is_cont_proof)
                .assert_eq(n.hdr_p[k], l.hdr_p[k]);
        }
        for (nv, lv) in [
            (n.total_folds_t, l.total_folds_t),
            (n.pow2_t, l.pow2_t),
            (n.final_len, l.final_len),
            (n.scale_m0, l.scale_m0),
            (n.scale_m1, l.scale_m1),
            (n.total_blinded_coeffs, l.total_blinded_coeffs),
            (n.omega_mask, l.omega_mask),
        ] {
            builder
                .when_transition()
                .when(n.is_cont_proof)
                .assert_eq(nv, lv);
        }
        for k in 0..DIGEST_SIZE {
            for (nv, lv) in [
                (n.common_main_commit[k], l.common_main_commit[k]),
                (n.pre_commit[k], l.pre_commit[k]),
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
            (n.mu, l.mu),
            (n.mu_pow_pre, l.mu_pow_pre),
            (n.mu_pow_fr, l.mu_pow_fr),
            (n.libra_g, l.libra_g),
            (n.g_r_target, l.g_r_target),
            (n.stacking_mu_tilde, l.stacking_mu_tilde),
            (n.h_u_target, l.h_u_target),
            (n.beta_base, l.beta_base),
            (n.beta_2, l.beta_2),
            (n.beta_3, l.beta_3),
            (n.beta_4, l.beta_4),
            (n.beta_5, l.beta_5),
            (n.joint_target, l.joint_target),
            (n.mu_g, l.mu_g),
            (n.gamma_fin, l.gamma_fin),
            (n.prefix, l.prefix),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(n.is_cont_proof),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        let n_max: AB::Expr = l.hdr_p[1].into();
        let m_stack: AB::Expr = l.hdr_p[2].into();
        let log_final: AB::Expr = l.hdr_p[3].into();
        let k_whir_hdr: AB::Expr = l.hdr_p[4].into();
        let log_blowup: AB::Expr = l.hdr_p[5].into();
        let num_whir_rounds: AB::Expr = l.hdr_p[6].into();
        let mask_queries: AB::Expr = l.hdr_p[8].into();
        let log_mask_domain: AB::Expr = l.hdr_p[9].into();
        let folding_pow_bits: AB::Expr = l.hdr_p[12].into();
        let query_pow_bits: AB::Expr = l.hdr_p[13].into();
        let base_pow_bits: AB::Expr = l.hdr_p[14].into();
        let total_masks: AB::Expr = l.hdr_p[22].into();
        let one_ef = [
            AB::Expr::ONE,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        let row_tx_cnt: AB::Expr = l.tx_en[0] + l.tx_en[1] + l.tx_en[2] + l.tx_en[3];

        // Pin t_r from round_oh * hdr_p[18..22] (degree 2!)
        let t_r_expr: AB::Expr = l.round_oh[0] * l.hdr_p[18]
            + l.round_oh[1] * l.hdr_p[19]
            + l.round_oh[2] * l.hdr_p[20]
            + l.round_oh[3] * l.hdr_p[21];
        builder.when(l.is_valid).assert_eq(l.t_r, t_r_expr);
        // Pin k_whir_hdr == self.k_whir on is_init_0
        builder
            .when(l.is_init_0)
            .assert_eq(k_whir_hdr.clone(), AB::Expr::from_usize(self.k_whir));
        builder.when(l.is_init_0).assert_eq(
            l.total_folds_t,
            num_whir_rounds.clone() * AB::Expr::from_usize(self.k_whir),
        );
        builder
            .when(l.is_init_0)
            .assert_eq(l.total_folds_t + log_final.clone(), m_stack.clone());

        // Exact total_blinded_coeffs formula pinned on is_init_0:
        //   final_len + (q0 + q1 + q2 + q3) + 8*n_max + 3*m_stack + 3*t + (num_whir_rounds - 1) + total_masks * mask_queries
        //   (Note: hdr_p[18..22] has 0 in unused slots so sum(hdr_p[18..22]) == t_fin + sum_{r<last} t_r!)
        let sum_qs: AB::Expr = l.hdr_p[18] + l.hdr_p[19] + l.hdr_p[20] + l.hdr_p[21];
        let expected_blinded = l.final_len
            + sum_qs
            + AB::Expr::from_u32(8) * n_max.clone()
            + AB::Expr::from_u32(3) * m_stack.clone()
            + AB::Expr::from_u32(3) * l.total_folds_t
            + (num_whir_rounds.clone() - AB::Expr::ONE)
            + total_masks.clone() * mask_queries.clone();
        builder
            .when(l.is_init_0)
            .assert_eq(l.total_blinded_coeffs, expected_blinded);

        // =========================================================================
        // Mode 0 (`m_init`, steps 0..=3): Phase3To4, ScheduleHeader, 4 commits,
        //   beta powers, PowerChecker lookups, initial omega_rs authentication
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_init).assert_zero(l.tx_en[k]);
        }
        builder.when(l.m_init).assert_zero(l.whir_round);
        builder
            .when(l.m_init)
            .assert_eq(l.is_mode_last, l.step_oh[3]);
        builder
            .when(l.m_init)
            .assert_eq(l.log_rs, m_stack.clone() + log_blowup.clone());
        // beta_base powers & initial extra_target_acc computed cleanly across steps 0..3
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.beta_2.map(Into::into),
            ext_mul(l.beta_base.map(Into::into), l.beta_base.map(Into::into)),
        );
        // Compute all four beta powers (`beta_2..beta_5`) and the full 4-term `init_extra` on `is_init_0` (deg 3).
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.beta_3.map(Into::into),
            ext_mul(l.beta_2.map(Into::into), l.beta_base.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.beta_4.map(Into::into),
            ext_mul(l.beta_3.map(Into::into), l.beta_base.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.beta_5.map(Into::into),
            ext_mul(l.beta_4.map(Into::into), l.beta_base.map(Into::into)),
        );
        // And accumulate extra_target_acc across steps 0..3 using a single degree-3 formula on `m_init`!
        // Wait: `extra_target_acc = prev_extra_target + step_beta * step_val` where `step_beta` & `step_val`
        // are selected on `m_init` — even simpler: on `is_init_0`, `extra_target_acc = beta_base * libra_g + beta_2 * g_r_target + beta_3 * stacking_mu_tilde + beta_4 * h_u_target` ALL AT ONCE!!
        // CHECK DEGREE OF THAT SUM OF 4 `ext_mul`s: STILL DEGREE 2, GATED BY `is_init_0` (DEG 1) -> **DEGREE 3**!!
        let init_extra = ext_add(
            ext_add(
                ext_mul(l.beta_base.map(Into::into), l.libra_g.map(Into::into)),
                ext_mul(l.beta_2.map(Into::into), l.g_r_target.map(Into::into)),
            ),
            ext_add(
                ext_mul(
                    l.beta_3.map(Into::into),
                    l.stacking_mu_tilde.map(Into::into),
                ),
                ext_mul(l.beta_4.map(Into::into), l.h_u_target.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.extra_target_acc.map(Into::into),
            init_extra,
        );
        assert_ext_eq(
            &mut builder.when(l.is_init_0),
            l.bp.map(Into::into),
            l.beta_5.map(Into::into),
        );

        // PowerCheckerBus lookups on m_init steps 0..3 + m_base_hdr step 0 & 8 (all deg <= 3)
        //   m_init step 0: (t, pow2_t)
        //   m_init step 1: (27 - log_rs, exp_bit_src) + exp_omega_en -> omega_rs
        //   m_init step 2: (log_final, final_len)
        //   m_init step 3: (n_max - 1, scale_m0)
        //   m_base_hdr step 0: (m_stack - 1, scale_m1)? Wait: scale_m1 is needed in m_add_mask BEFORE m_base_hdr!
        //   Just check scale_m1 on `m_add_mask` first row (`is_deg_zero && var_idx == 0 && mask_phase_is_m1 == 1`)!
        builder
            .when(l.m_init * l.step_oh[0])
            .assert_eq(l.pow_lkp_log, l.total_folds_t);
        builder
            .when(l.m_init * l.step_oh[0])
            .assert_eq(l.pow_lkp_exp, l.pow2_t);
        builder
            .when(l.m_init * l.step_oh[1])
            .assert_eq(l.pow_lkp_log, AB::Expr::from_u32(27) - l.log_rs);
        builder
            .when(l.m_init * l.step_oh[1])
            .assert_eq(l.pow_lkp_exp, l.exp_bit_src);
        builder
            .when(l.m_init * l.step_oh[1])
            .assert_eq(l.exp_result, l.omega_rs);
        builder
            .when(l.m_init * l.step_oh[2])
            .assert_eq(l.pow_lkp_log, log_final.clone());
        builder
            .when(l.m_init * l.step_oh[2])
            .assert_eq(l.pow_lkp_exp, l.final_len);
        builder
            .when(l.m_init * l.step_oh[3])
            .assert_eq(l.pow_lkp_log, n_max.clone() - AB::Expr::ONE);
        builder
            .when(l.m_init * l.step_oh[3])
            .assert_eq(l.pow_lkp_exp, l.scale_m0);

        // Serve the 4 Phase 0–1 commitments on m_init steps 0..3: (0,0), (0,1), (0,2), (4,0)
        builder
            .when(l.m_init * l.step_oh[0])
            .assert_zero(l.cm_major);
        builder
            .when(l.m_init * l.step_oh[0])
            .assert_zero(l.cm_minor);
        builder
            .when(l.m_init * l.step_oh[1])
            .assert_zero(l.cm_major);
        builder.when(l.m_init * l.step_oh[1]).assert_one(l.cm_minor);
        builder
            .when(l.m_init * l.step_oh[2])
            .assert_zero(l.cm_major);
        builder
            .when(l.m_init * l.step_oh[2])
            .assert_eq(l.cm_minor, AB::Expr::TWO);
        builder
            .when(l.m_init * l.step_oh[3])
            .assert_eq(l.cm_major, AB::Expr::from_u32(4));
        builder
            .when(l.m_init * l.step_oh[3])
            .assert_zero(l.cm_minor);
        for k in 0..DIGEST_SIZE {
            builder
                .when(l.m_init * l.step_oh[0])
                .assert_eq(l.cm_root[k], l.common_main_commit[k]);
            builder
                .when(l.m_init * l.step_oh[1])
                .assert_eq(l.cm_root[k], l.pre_commit[k]);
            builder
                .when(l.m_init * l.step_oh[2])
                .assert_eq(l.cm_root[k], l.fraction_commit[k]);
            builder
                .when(l.m_init * l.step_oh[3])
                .assert_eq(l.cm_root[k], l.sumcheck_masks_commit[k]);
        }

        let cont_init = l.m_init * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_init.clone())
            .assert_one(n.m_init);
        builder
            .when_transition()
            .when(cont_init.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_init.clone())
            .assert_eq(n.tidx, l.tidx);
        builder
            .when_transition()
            .when(cont_init.clone())
            .assert_eq(n.omega_rs, l.omega_rs);
        builder
            .when_transition()
            .when(cont_init.clone())
            .assert_eq(n.inv_2k_rem, l.inv_2k_rem);
        for (na, la) in [
            (n.claim, l.claim),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(cont_init.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // Exit m_init -> m_add_mask (mask 0, var_idx = 0, deg_idx = 0)
        let exit_init = l.m_init * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_one(n.m_add_mask);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_zero(n.mask_phase_is_m1);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_zero(n.var_idx);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_zero(n.deg_idx);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_eq(n.tidx, l.tidx);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_eq(n.log_rs, l.log_rs);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_eq(n.omega_rs, l.omega_rs);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_eq(n.inv_2k_rem, l.inv_2k_rem);
        builder
            .when_transition()
            .when(exit_init.clone())
            .assert_zero(n.whir_round);
        for (na, la) in [
            (n.claim, l.claim),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(exit_init.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // =========================================================================
        // Mode 1 (`m_add_mask`): mask 0 (`n_max`, deg 7, VEC_R) & mask 1 (`m_stack`, deg 2, VEC_U)
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_add_mask).assert_zero(l.tx_en[k]);
        }
        builder
            .when(l.m_add_mask)
            .assert_eq(l.add_poly_id, AB::Expr::ONE + l.mask_phase_is_m1);
        builder
            .when(l.m_add_mask * l.is_deg_zero)
            .assert_zero(l.deg_idx);
        builder.when(l.m_add_mask * l.is_deg_last).assert_eq(
            l.deg_idx,
            AB::Expr::from_u32(7) - AB::Expr::from_u32(5) * l.mask_phase_is_m1,
        );
        // On m_add_mask, send additive_mask_sum_covector term on BaseCaseTargetTermBus:
        //   coeff_idx = var_idx * stride + deg_idx (stride = 8 if m0 else 3)
        //   val = (m0 ? beta_base * scale_m0 : beta_3 * scale_m1) * (1 + is_deg_zero)
        let add_stride: AB::Expr =
            AB::Expr::from_u32(8) - AB::Expr::from_u32(5) * l.mask_phase_is_m1;
        builder
            .when(l.m_add_mask)
            .assert_eq(l.term_poly_id, l.add_poly_id);
        builder
            .when(l.m_add_mask)
            .assert_eq(l.term_coeff_idx, l.var_idx * add_stride + l.deg_idx);
        // Pre-scaled base term in `add_term`:
        //   when(m_add_mask * (1 - mask_phase_is_m1)): add_term == scale_m0 * beta_base -> deg 4 if gated!
        //   Fix: gate `add_term` by `m_add_mask` on `m0` vs `m1` using two linear rows? No,
        //   `scale_m0` is a SCALAR and `beta_base` is EF, so `(1 - mask_phase_is_m1) * scale_m0 * beta_base` is deg 3!
        //   AND `term_val = add_term * (1 + is_deg_zero)` is deg 2, gated by `m_add_mask` -> **DEGREE 3**!!
        let m0_part = ext_scale(
            l.beta_base.map(Into::into),
            (AB::Expr::ONE - l.mask_phase_is_m1) * l.scale_m0,
        );
        let m1_part = ext_scale(l.beta_3.map(Into::into), l.mask_phase_is_m1 * l.scale_m1);
        assert_ext_eq(
            &mut builder.when(l.m_add_mask),
            l.add_term.map(Into::into),
            ext_add(m0_part, m1_part),
        );
        assert_ext_eq(
            &mut builder.when(l.m_add_mask),
            l.term_val.map(Into::into),
            ext_scale(l.add_term.map(Into::into), AB::Expr::ONE + l.is_deg_zero),
        );
        // On `add_cov_start_en = m_add_mask * is_deg_zero`: send CovectorStartBus for eval stream!
        builder
            .when(l.add_cov_start_en)
            .assert_eq(l.cov_poly_id, l.add_poly_id);
        builder
            .when(l.add_cov_start_en)
            .assert_eq(l.cov_start, l.term_coeff_idx);
        builder.when(l.add_cov_start_en).assert_eq(
            l.cov_len,
            AB::Expr::from_u32(8) - AB::Expr::from_u32(5) * l.mask_phase_is_m1,
        );
        let add_cov_init: [AB::Expr; D_EF] = core::array::from_fn(|d| {
            (AB::Expr::ONE - l.mask_phase_is_m1) * l.beta_2[d] + l.mask_phase_is_m1 * l.beta_4[d]
        });
        assert_ext_eq(
            &mut builder.when(l.add_cov_start_en),
            l.cov_init.map(Into::into),
            add_cov_init,
        );
        assert_ext_eq(
            &mut builder.when(l.add_cov_start_en),
            l.cov_point.map(Into::into),
            l.add_chal.map(Into::into),
        );

        // Transitions inside m_add_mask (check scale_m1 via PowerCheckerBus on m1 start!)
        let cont_deg = l.m_add_mask * (AB::Expr::ONE - l.is_deg_last);
        builder
            .when_transition()
            .when(cont_deg.clone())
            .assert_one(n.m_add_mask);
        builder
            .when_transition()
            .when(cont_deg.clone())
            .assert_eq(n.mask_phase_is_m1, l.mask_phase_is_m1);
        builder
            .when_transition()
            .when(cont_deg.clone())
            .assert_eq(n.var_idx, l.var_idx);
        builder
            .when_transition()
            .when(cont_deg.clone())
            .assert_eq(n.deg_idx, l.deg_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_deg)
            .assert_zero(n.is_deg_zero);

        // End of a variable in m_add_mask (`m_add_mask * is_deg_last`, not mode last):
        // Either next var in same mask, or switch from m0 (`var_idx + 1 == n_max`) to m1 (`var_idx = 0`)!
        let end_var_not_last = l.m_add_mask * l.is_deg_last * (AB::Expr::ONE - l.is_mode_last);
        // Keep gate deg <= 2 by noting `is_mode_last => is_deg_last` on m_add_mask:
        builder
            .when(l.m_add_mask * l.is_mode_last)
            .assert_one(l.is_deg_last);
        builder
            .when(l.m_add_mask * l.is_mode_last)
            .assert_one(l.mask_phase_is_m1);
        builder
            .when(l.m_add_mask * l.is_mode_last)
            .assert_eq(l.var_idx + AB::Expr::ONE, m_stack.clone());
        let _ = end_var_not_last;
        let end_var = l.m_add_mask * l.is_deg_last - l.m_add_mask * l.is_mode_last;
        builder
            .when_transition()
            .when(end_var.clone())
            .assert_one(n.m_add_mask);
        builder
            .when_transition()
            .when(end_var.clone())
            .assert_zero(n.deg_idx);
        builder
            .when_transition()
            .when(end_var.clone())
            .assert_one(n.is_deg_zero);
        let is_switch = (l.m_add_mask - l.mask_phase_is_m1) * n.mask_phase_is_m1;
        builder
            .when_transition()
            .when(end_var.clone())
            .assert_bool(n.mask_phase_is_m1 - l.mask_phase_is_m1);
        builder
            .when_transition()
            .when(is_switch.clone())
            .assert_one(l.is_deg_last);
        builder
            .when_transition()
            .when(is_switch.clone())
            .assert_zero(n.var_idx);
        builder
            .when_transition()
            .when(is_switch.clone())
            .assert_eq(l.var_idx + AB::Expr::ONE, n_max.clone());
        builder
            .when_transition()
            .when(is_switch.clone())
            .assert_one(n.pow_lkp_en);
        builder
            .when_transition()
            .when(end_var - is_switch)
            .assert_eq(n.var_idx, l.var_idx + AB::Expr::ONE);
        // Carry round-0 init state through m_add_mask
        let exit_add = l.m_add_mask * l.is_mode_last;
        let stay_add = l.m_add_mask - exit_add.clone();
        builder
            .when_transition()
            .when(l.m_add_mask)
            .assert_eq(n.tidx, l.tidx);
        builder
            .when_transition()
            .when(l.m_add_mask)
            .assert_eq(n.log_rs, l.log_rs);
        builder
            .when_transition()
            .when(l.m_add_mask)
            .assert_eq(n.omega_rs, l.omega_rs);
        builder
            .when_transition()
            .when(l.m_add_mask)
            .assert_eq(n.inv_2k_rem, l.inv_2k_rem);
        builder
            .when_transition()
            .when(l.m_add_mask)
            .assert_zero(n.whir_round);
        for (na, la) in [
            (n.claim, l.claim),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(stay_add.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        // Exit m_add_mask -> m_round_sc (round 0, step = 0): hand off to prev_claim / prev_extra_target / cur_bp
        builder
            .when_transition()
            .when(exit_add.clone())
            .assert_one(n.m_round_sc);
        builder
            .when_transition()
            .when(exit_add.clone())
            .assert_zero(n.step);
        for (na, la) in [
            (n.prev_claim, l.claim),
            (n.prev_extra_target, l.extra_target_acc),
            (n.cur_bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(exit_add.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // =========================================================================
        // Mode 2 (`m_round_sc`, steps 0 .. 2 + 3*k_whir - 1):
        //   step 0: obs mu_tilde_r, extra_target_acc += bp * mu_tilde_r, cur_bp = bp, bp *= beta_base
        //   step 1: smp eps_r, eps_r * eps_r_inv == 1, eps_inv_scaled = eps_r_inv * inv_2k_rem,
        //           receive WhirSumcheckEndBus, claim = claim_out, jump tidx = tidx_sc_end
        //   steps 2 .. 2 + 3*k_whir - 1: (var_idx = 0..k_whir-1, deg_idx = 0..2)
        //           emit additive_mask_sum_covector term & on deg_idx == 0 receive WhirAlphaStreamBus
        //           + send CovectorStartBus for sc_mask_id = 2 + r!
        // =========================================================================
        // Note: use `is_deg_zero` for step 0? No, keep `m_round_sc` clean using `step`:
        //   - `sc_is_0` = `m_round_sc && step == 0` (checked via `tx_en[0] * (1 - tx_sample)`!)
        //   - `sc_is_1` = `m_round_sc && step == 1` (checked via `tx_en[0] * tx_sample`!)
        //   - `sc_is_sum` = `m_round_sc && step >= 2` (`tx_en[0] == 0` -> `m_round_sc - m_round_sc * tx_en[0]`)!
        let sc_is_1: AB::Expr = l.m_round_sc * l.tx_sample;
        let sc_is_0: AB::Expr = l.m_round_sc * (l.tx_en[0] - l.tx_sample);
        let sc_is_sum: AB::Expr = l.m_round_sc * (AB::Expr::ONE - l.tx_en[0]);
        builder.when(sc_is_1.clone()).assert_one(l.tx_en[0]);
        for k in 1..D_EF {
            builder.when(l.m_round_sc).assert_eq(l.tx_en[k], l.tx_en[0]);
        }
        builder.when(sc_is_0.clone()).assert_zero(l.step);
        builder.when(sc_is_1.clone()).assert_one(l.step);
        assert_ext_eq(
            &mut builder.when(sc_is_0.clone()),
            l.mu_tilde_r.map(Into::into),
            l.tx_val.map(Into::into),
        );
        // Step 0 arithmetic (wait: `ext_mul` gated by `sc_is_0` (deg 2) would be deg 4!
        // Gate `extra_target_acc` and `bp` update on `l.tx_en[0]`? No, on `sc_is_0` we only need
        // `next_extra_target == prev_extra_target + cur_bp * mu_tilde_r` and `n.bp == cur_bp * beta_base`!
        // Notice: `l.m_round_sc` has `prev_extra_target` and `cur_bp` ONLY changing on step 0!
        // If we simply define `sc_0` on `m_round_sc`: wait — on step 0, `l.m_round_sc` is deg 1,
        // so `when(l.m_round_sc)` on `cur_bp * mu_tilde_r` is deg 3! Wait: on steps 1..13, `extra_target_acc`
        // stays equal to `prev_extra_target + cur_bp * mu_tilde_r` (constant across the whole `m_round_sc`!!)!
        // CHECK THAT!!
        // - `prev_extra_target` is constant across `m_round_sc` (equals `extra_target_acc` from before round `r`)
        // - `cur_bp` is constant across `m_round_sc` (equals `bp` from before round `r`)
        // - `mu_tilde_r` is constant across `m_round_sc` (observed on step 0)
        // - `extra_target_acc == prev_extra_target + cur_bp * mu_tilde_r` holds on EVERY row of `m_round_sc` (gated by `l.m_round_sc`, **DEGREE 3**!!)
        // - `bp == cur_bp * beta_base` holds on EVERY row of `m_round_sc` (gated by `l.m_round_sc`, **DEGREE 3**!!)
        // - `eps_r * eps_r_inv == 1` holds on EVERY row of `m_round_sc` (gated by `l.m_round_sc`, **DEGREE 3**!!)
        // - `eps_inv_scaled == eps_r_inv * inv_2k_rem` holds on EVERY row of `m_round_sc` (gated by `l.m_round_sc`, **DEGREE 3**!!)
        // WHOA!! MAKING ALL 4 ROUND-SC PRODUCTS INVARIANT ACROSS `m_round_sc` KEEPS EVERY SINGLE ONE DEGREE <= 3 WITH ZERO EXTRA BOOLEANS!!)
        assert_ext_eq(
            &mut builder.when(l.m_round_sc),
            l.extra_target_acc.map(Into::into),
            ext_add(
                l.prev_extra_target.map(Into::into),
                ext_mul(l.cur_bp.map(Into::into), l.mu_tilde_r.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.m_round_sc),
            l.bp.map(Into::into),
            ext_mul(l.cur_bp.map(Into::into), l.beta_base.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.m_round_sc),
            ext_mul(l.eps_r.map(Into::into), l.eps_r_inv.map(Into::into)),
            one_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when(l.m_round_sc),
            l.eps_inv_scaled.map(Into::into),
            ext_scale(l.eps_r_inv.map(Into::into), l.inv_2k_rem.into()),
        );
        assert_ext_eq(
            &mut builder.when(sc_is_1.clone()),
            l.eps_r.map(Into::into),
            l.tx_val.map(Into::into),
        );
        // On sc_is_sum (steps 2..2+3*k_whir-1): emit additive_mask_sum_covector(k_whir, 2)
        //   poly_id = 3 + whir_round, coeff_idx = 3*var_idx + deg_idx, val = cur_bp * 2^{k_whir-1} * (1 + is_deg_zero)
        let sc_half_scale = F::from_u64(1u64 << (self.k_whir - 1));
        builder.when(sc_is_sum.clone()).assert_eq(
            l.step,
            AB::Expr::TWO + AB::Expr::from_u32(3) * l.var_idx + l.deg_idx,
        );
        builder
            .when(sc_is_sum.clone())
            .assert_eq(l.term_poly_id, AB::Expr::from_u32(3) + l.whir_round);
        builder.when(sc_is_sum.clone()).assert_eq(
            l.term_coeff_idx,
            AB::Expr::from_u32(3) * l.var_idx + l.deg_idx,
        );
        builder
            .when(l.m_round_sc * l.is_deg_zero)
            .assert_zero(l.deg_idx);
        builder
            .when(l.m_round_sc * l.is_deg_last)
            .assert_eq(l.deg_idx, AB::Expr::TWO);
        assert_ext_eq(
            &mut builder.when(sc_is_sum.clone()),
            l.term_val.map(Into::into),
            ext_scale(
                l.cur_bp.map(Into::into),
                AB::Expr::from(sc_half_scale) * (AB::Expr::ONE + l.is_deg_zero),
            ),
        );
        builder.assert_eq(l.sc_alpha_en, sc_is_sum.clone() * l.is_deg_zero);
        builder
            .when(l.sc_alpha_en)
            .assert_eq(l.cov_poly_id, AB::Expr::from_u32(3) + l.whir_round);
        builder
            .when(l.sc_alpha_en)
            .assert_eq(l.cov_start, AB::Expr::from_u32(3) * l.var_idx);
        builder
            .when(l.sc_alpha_en)
            .assert_eq(l.cov_len, AB::Expr::from_u32(3));
        assert_ext_eq(
            &mut builder.when(l.sc_alpha_en),
            l.cov_init.map(Into::into),
            l.eps_inv_scaled.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.sc_alpha_en),
            l.cov_point.map(Into::into),
            l.add_chal.map(Into::into),
        );
        // End of m_round_sc: step == 2 + 3*k_whir - 1
        builder
            .when(l.m_round_sc * l.is_mode_last)
            .assert_eq(l.step, AB::Expr::from_usize(2 + 3 * self.k_whir - 1));
        builder.when(l.m_round_sc).assert_eq(
            l.is_last_round * (l.whir_round + AB::Expr::ONE - num_whir_rounds.clone()),
            AB::Expr::ZERO,
        );
        builder
            .when(l.m_round_sc * l.is_last_round)
            .assert_one(l.inv_2k_rem);

        // Transitions inside m_round_sc
        let cont_sc = l.m_round_sc * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_one(n.m_round_sc);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_eq(n.whir_round, l.whir_round);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_eq(n.is_last_round, l.is_last_round);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_eq(n.log_rs, l.log_rs);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_eq(n.omega_rs, l.omega_rs);
        builder
            .when_transition()
            .when(cont_sc.clone())
            .assert_eq(n.inv_2k_rem, l.inv_2k_rem);
        // tidx: step 0 -> +4, step 1 -> tidx_sc_end, steps >= 2 -> unchanged
        builder
            .when_transition()
            .when(sc_is_0.clone())
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));
        builder
            .when_transition()
            .when(sc_is_1.clone())
            .assert_eq(n.tidx, l.tidx_sc_end);
        builder
            .when_transition()
            .when(sc_is_sum.clone() - l.m_round_sc * l.is_mode_last)
            .assert_eq(n.tidx, l.tidx);
        for (na, la) in [
            (n.prev_claim, l.prev_claim),
            (n.claim, l.claim),
            (n.prev_extra_target, l.prev_extra_target),
            (n.cur_bp, l.cur_bp),
            (n.mu_tilde_r, l.mu_tilde_r),
            (n.eps_r, l.eps_r),
            (n.eps_r_inv, l.eps_r_inv),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(cont_sc.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        // Step 1 -> step 2 initializes var_idx = 0, deg_idx = 0, is_deg_zero = 1; inside sc_is_sum increments
        builder
            .when_transition()
            .when(sc_is_1.clone())
            .assert_zero(n.var_idx);
        builder
            .when_transition()
            .when(sc_is_1.clone())
            .assert_zero(n.deg_idx);
        builder
            .when_transition()
            .when(sc_is_1.clone())
            .assert_one(n.is_deg_zero);
        let sc_sum_cont = sc_is_sum.clone() - l.m_round_sc * l.is_mode_last;
        builder
            .when_transition()
            .when(sc_sum_cont.clone())
            .assert_eq(n.var_idx, l.var_idx + l.is_deg_last);
        builder
            .when_transition()
            .when(sc_sum_cont.clone())
            .assert_eq(
                n.deg_idx,
                (AB::Expr::ONE - l.is_deg_last) * (l.deg_idx + AB::Expr::ONE),
            );
        builder
            .when_transition()
            .when(sc_sum_cont)
            .assert_eq(n.is_deg_zero, l.is_deg_last);

        // Exit m_round_sc: if !is_last_round -> m_round_hdr (step 0), else -> m_base_hdr (step 0)
        let exit_sc = l.m_round_sc * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.m_round_hdr, AB::Expr::ONE - l.is_last_round);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.m_base_hdr, l.is_last_round);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.tidx, l.tidx);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.whir_round, l.whir_round);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.log_rs, l.log_rs);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.omega_rs, l.omega_rs);
        builder
            .when_transition()
            .when(exit_sc.clone())
            .assert_eq(n.inv_2k_rem, l.inv_2k_rem);
        for (na, la) in [
            (n.prev_claim, l.claim),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(exit_sc.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // =========================================================================
        // Mode 3 (`m_round_hdr`, steps 0..=7): non-final round commits, z0, y0, query_pow
        // =========================================================================
        builder
            .when(l.m_round_hdr)
            .assert_eq(l.is_mode_last, l.step_oh[7]);
        builder
            .when(l.m_round_hdr)
            .assert_zero(l.step_oh[8] + l.step_oh[9]);
        let rh_4f: AB::Expr = l.m_round_hdr - l.m_round_hdr * (l.step_oh[6] + l.step_oh[7]);
        for k in 0..D_EF {
            builder.when(rh_4f.clone()).assert_one(l.tx_en[k]);
        }
        builder
            .when(
                l.m_round_hdr
                    * (l.step_oh[0] + l.step_oh[1] + l.step_oh[2] + l.step_oh[3] + l.step_oh[5]),
            )
            .assert_zero(l.tx_sample);
        builder
            .when(l.m_round_hdr * l.step_oh[4])
            .assert_one(l.tx_sample);
        // Bind codeword_commits[r] (steps 0,1) -> (1, r) and cs_mask_commits[r] (steps 2,3) -> (2, r)
        for k in 0..D_EF {
            builder
                .when(l.m_round_hdr * l.step_oh[0])
                .assert_eq(l.cw_commit_buf[k], l.tx_val[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[1])
                .assert_eq(l.cm_root[k], l.cw_commit_buf[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[1])
                .assert_eq(l.cm_root[4 + k], l.tx_val[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[2])
                .assert_eq(l.cw_commit_buf[k], l.tx_val[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[3])
                .assert_eq(l.cm_root[k], l.cw_commit_buf[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[3])
                .assert_eq(l.cm_root[4 + k], l.tx_val[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[4])
                .assert_eq(l.round_z0[k], l.tx_val[k]);
            builder
                .when(l.m_round_hdr * l.step_oh[5])
                .assert_eq(l.round_y0[k], l.tx_val[k]);
        }
        builder
            .when(l.m_round_hdr * l.step_oh[1])
            .assert_one(l.cm_major);
        builder
            .when(l.m_round_hdr * l.step_oh[1])
            .assert_eq(l.cm_minor, l.whir_round);
        builder
            .when(l.m_round_hdr * l.step_oh[3])
            .assert_eq(l.cm_major, AB::Expr::TWO);
        builder
            .when(l.m_round_hdr * l.step_oh[3])
            .assert_eq(l.cm_minor, l.whir_round);
        // Carry cw_commit_buf[0..4] from step 0->1 and 2->3
        for k in 0..D_EF {
            builder
                .when_transition()
                .when(l.m_round_hdr * (l.step_oh[0] + l.step_oh[2]))
                .assert_eq(n.cw_commit_buf[k], l.cw_commit_buf[k]);
        }
        // Enforce z0 != 0 across all 8 rows of m_round_hdr (strictly degree 3!)
        assert_ext_eq(
            &mut builder.when(l.m_round_hdr),
            ext_mul(l.round_z0.map(Into::into), l.z0_inv.map(Into::into)),
            one_ef.clone(),
        );
        // Fold claim += gamma * y0 and init gamma_pow = gamma^2 across m_round_hdr (deg 3 gated by m_round_hdr!)
        assert_ext_eq(
            &mut builder.when(l.m_round_hdr),
            l.claim.map(Into::into),
            ext_add(
                l.prev_claim.map(Into::into),
                ext_mul(l.round_gamma.map(Into::into), l.round_y0.map(Into::into)),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.m_round_hdr),
            l.gamma_pow.map(Into::into),
            ext_mul(l.round_gamma.map(Into::into), l.round_gamma.map(Into::into)),
        );
        let cont_rh = l.m_round_hdr * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_rh.clone())
            .assert_one(n.m_round_hdr);
        builder
            .when_transition()
            .when(cont_rh.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_rh.clone())
            .assert_eq(n.tidx, l.tidx + row_tx_cnt.clone());
        for (nv, lv) in [
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
            (n.inv_2k_rem, l.inv_2k_rem),
        ] {
            builder
                .when_transition()
                .when(cont_rh.clone())
                .assert_eq(nv, lv);
        }
        for (na, la) in [
            (n.prev_claim, l.prev_claim),
            (n.round_z0, l.round_z0),
            (n.z0_inv, l.z0_inv),
            (n.round_y0, l.round_y0),
            (n.round_gamma, l.round_gamma),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(cont_rh.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }
        // Exit m_round_hdr -> m_z_sq for z0 (`is_z0_sq = 1`, step = 0, sq_prev_eq = 1)
        let exit_rh = l.m_round_hdr * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_rh.clone())
            .assert_one(n.m_z_sq);
        builder
            .when_transition()
            .when(exit_rh.clone())
            .assert_one(n.is_z0_sq);
        builder
            .when_transition()
            .when(exit_rh.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_rh.clone())
            .assert_zero(n.query_idx);
        builder
            .when_transition()
            .when(exit_rh.clone())
            .assert_eq(n.tidx, l.tidx + row_tx_cnt.clone());
        for (nv, lv) in [
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
            (n.inv_2k_rem, l.inv_2k_rem),
        ] {
            builder
                .when_transition()
                .when(exit_rh.clone())
                .assert_eq(nv, lv);
        }
        assert_ext_eq(
            &mut builder.when_transition().when(exit_rh.clone()),
            n.z_orig.map(Into::into),
            l.round_z0.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(exit_rh.clone()),
            n.z_sq_cur.map(Into::into),
            l.round_z0.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(exit_rh.clone()),
            n.sq_prev_eq.map(Into::into),
            one_ef.clone(),
        );
        for (na, la) in [
            (n.claim, l.claim),
            (n.round_gamma, l.round_gamma),
            (n.gamma_pow, l.gamma_pow),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(exit_rh.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // =========================================================================
        // Mode 4 (`m_z_sq`): repeated squaring & eq_mle for z0 / zi -> CovectorStartBus
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_z_sq).assert_zero(l.tx_en[k]);
        }
        // z_sq_next == z_sq_cur^2 (deg 3)
        assert_ext_eq(
            &mut builder.when(l.m_z_sq),
            l.z_sq_next.map(Into::into),
            ext_mul(l.z_sq_cur.map(Into::into), l.z_sq_cur.map(Into::into)),
        );
        // Active eq_mle steps: `sq_in_eq == 1` for `step < t - (r + 1)*k_whir`
        let j_off: AB::Expr = (l.whir_round + AB::Expr::ONE) * AB::Expr::from_usize(self.k_whir);
        let t_minus_j: AB::Expr = l.total_folds_t - j_off.clone();
        builder.when(l.sq_in_eq).assert_one(l.m_z_sq);
        builder
            .when(l.sq_in_eq)
            .assert_eq(l.sq_alpha_idx, j_off.clone() + l.step);
        assert_ext_eq(
            &mut builder.when(l.sq_in_eq),
            l.sq_az.map(Into::into),
            ext_mul(l.sq_alpha.map(Into::into), l.z_sq_cur.map(Into::into)),
        );
        let sq_eq_step = ext_add(
            ext_sub(
                ext_sub(one_ef.clone(), l.sq_alpha.map(Into::into)),
                l.z_sq_cur.map(Into::into),
            ),
            ext_scale(l.sq_az.map(Into::into), AB::Expr::TWO),
        );
        assert_ext_eq(
            &mut builder.when(l.sq_in_eq),
            l.sq_step_k.map(Into::into),
            sq_eq_step,
        );
        assert_ext_eq(
            &mut builder.when(l.sq_in_eq),
            l.sq_eq_acc.map(Into::into),
            ext_mul(l.sq_prev_eq.map(Into::into), l.sq_step_k.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder.when(l.m_z_sq - l.sq_in_eq),
            l.sq_eq_acc.map(Into::into),
            l.sq_prev_eq.map(Into::into),
        );
        // Active weight `cur_gp`: `round_gamma` when `is_z0_sq == 1`, else `gamma_pow`
        let cur_gp: [AB::Expr; D_EF] = core::array::from_fn(|d| {
            l.is_z0_sq * l.round_gamma[d] + (AB::Expr::ONE - l.is_z0_sq) * l.gamma_pow[d]
        });
        assert_ext_eq(
            &mut builder.when(l.m_z_sq),
            l.gamma_pow_scaled.map(Into::into),
            ext_scale(cur_gp.clone(), l.inv_2k_rem.into()),
        );
        // At `step == t_minus_j` (`z_sq_wfinal_en == 1`): emit W_final source stream (`poly_id = 0`)
        builder.when(l.z_sq_wfinal_en).assert_one(l.m_z_sq);
        builder.when(l.z_sq_wfinal_en).assert_zero(l.sq_in_eq);
        builder.when(l.z_sq_wfinal_en).assert_eq(l.step, t_minus_j);
        builder.when(l.z_sq_wfinal_en).assert_zero(l.cov_poly_id);
        builder.when(l.z_sq_wfinal_en).assert_zero(l.cov_start);
        builder
            .when(l.z_sq_wfinal_en)
            .assert_eq(l.cov_len, l.final_len);
        // Note: `cur_gp` is deg 2 and `sq_eq_acc` is deg 1 -> `ext_mul(cur_gp, sq_eq_acc)` is deg 3!
        // To stay deg <= 3 gated by `z_sq_wfinal_en`, store `cur_gp`? Wait: `gamma_pow` is ALREADY a col,
        // and `round_gamma` is ALREADY a col! Better: on `is_z0_sq == 1`, use `round_gamma` vs `gamma_pow`
        // via `when(z_sq_wfinal_en)` on `ext_mul(l.next_gamma_pow, l.sq_eq_acc)` where `next_gamma_pow == cur_gp` on `m_z_sq`!
        assert_ext_eq(
            &mut builder.when(l.m_z_sq),
            l.next_gamma_pow.map(Into::into),
            cur_gp,
        );
        assert_ext_eq(
            &mut builder.when(l.z_sq_wfinal_en),
            l.cov_init.map(Into::into),
            ext_mul(
                l.next_gamma_pow.map(Into::into),
                l.sq_eq_acc.map(Into::into),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.z_sq_wfinal_en),
            l.cov_point.map(Into::into),
            l.z_sq_cur.map(Into::into),
        );

        // At `step == m_stack - j_off - 1` (`z_sq_switch_en == m_z_sq * is_mode_last`):
        //   emit code-switch mask stream (`poly_id = 3 + num_whir_rounds + whir_round`, len = t_r + is_z0_sq)
        builder.assert_eq(l.z_sq_switch_en, l.m_z_sq * l.is_mode_last);
        builder
            .when(l.z_sq_switch_en)
            .assert_eq(l.step + AB::Expr::ONE, m_stack.clone() - j_off);
        builder.when(l.z_sq_switch_en).assert_eq(
            l.cov_poly_id,
            AB::Expr::from_u32(3) + num_whir_rounds.clone() + l.whir_round,
        );
        builder.when(l.z_sq_switch_en).assert_zero(l.cov_start);
        builder
            .when(l.z_sq_switch_en)
            .assert_eq(l.cov_len, l.t_r + l.is_z0_sq);
        assert_ext_eq(
            &mut builder.when(l.z_sq_switch_en),
            l.cov_init.map(Into::into),
            ext_mul(
                l.gamma_pow_scaled.map(Into::into),
                l.z_sq_next.map(Into::into),
            ),
        );
        assert_ext_eq(
            &mut builder.when(l.z_sq_switch_en),
            l.cov_point.map(Into::into),
            l.z_orig.map(Into::into),
        );

        // Transitions inside m_z_sq
        let cont_sq = l.m_z_sq - l.z_sq_switch_en;
        builder
            .when_transition()
            .when(cont_sq.clone())
            .assert_one(n.m_z_sq);
        builder
            .when_transition()
            .when(cont_sq.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        // Ensure sq_in_eq switches 1 -> 0 strictly at z_sq_wfinal_en!
        builder
            .when_transition()
            .when(cont_sq.clone())
            .assert_eq(n.sq_in_eq, l.sq_in_eq - n.z_sq_wfinal_en);
        for (nv, lv) in [
            (n.tidx, l.tidx),
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
            (n.inv_2k_rem, l.inv_2k_rem),
            (n.is_z0_sq, l.is_z0_sq),
            (n.query_idx, l.query_idx),
        ] {
            builder
                .when_transition()
                .when(cont_sq.clone())
                .assert_eq(nv, lv);
        }
        assert_ext_eq(
            &mut builder.when_transition().when(cont_sq.clone()),
            n.z_sq_cur.map(Into::into),
            l.z_sq_next.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(cont_sq.clone()),
            n.sq_prev_eq.map(Into::into),
            l.sq_eq_acc.map(Into::into),
        );
        for (na, la) in [
            (n.z_orig, l.z_orig),
            (n.claim, l.claim),
            (n.round_gamma, l.round_gamma),
            (n.gamma_pow, l.gamma_pow),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(cont_sq.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // Exit m_z_sq:
        //   - if is_z0_sq == 1 -> m_round_q (q = 0, coset_row = 0, gamma_pow unchanged = gamma^2)
        //   - if is_z0_sq == 0 && q + 1 < t_r -> m_round_q (q + 1, coset_row = 0, gamma_pow *= gamma)
        //   - if is_z0_sq == 0 && q + 1 == t_r -> m_round_gamma!
        builder
            .when_transition()
            .when(l.z_sq_switch_en)
            .assert_eq(n.m_round_q + n.m_round_gamma, AB::Expr::ONE);
        builder
            .when_transition()
            .when(l.z_sq_switch_en * l.is_z0_sq)
            .assert_one(n.m_round_q);
        builder
            .when_transition()
            .when(l.z_sq_switch_en * l.is_z0_sq)
            .assert_zero(n.query_idx);
        builder
            .when_transition()
            .when(l.z_sq_switch_en)
            .assert_eq(n.tidx, l.tidx);
        builder
            .when_transition()
            .when(l.z_sq_switch_en)
            .assert_eq(n.whir_round, l.whir_round);
        builder
            .when_transition()
            .when(l.z_sq_switch_en)
            .assert_eq(n.log_rs, l.log_rs);
        builder
            .when_transition()
            .when(l.z_sq_switch_en)
            .assert_eq(n.omega_rs, l.omega_rs);
        builder
            .when_transition()
            .when(l.z_sq_switch_en)
            .assert_eq(n.inv_2k_rem, l.inv_2k_rem);
        builder
            .when_transition()
            .when(l.z_sq_switch_en * n.m_round_q)
            .assert_zero(n.q_is_base_src);
        builder
            .when_transition()
            .when(l.z_sq_switch_en * n.m_round_q)
            .assert_one(n.is_coset_first);
        builder
            .when_transition()
            .when(l.z_sq_switch_en - l.z_sq_switch_en * l.is_z0_sq)
            .assert_eq(n.query_idx, l.query_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(l.z_sq_switch_en * n.m_round_gamma)
            .assert_eq(l.query_idx + AB::Expr::ONE, l.t_r);
        // gamma_pow update on z_sq_switch_en: stays gamma_pow if is_z0_sq, else gamma_pow * round_gamma!
        // Compute `z_sq_next`? No, check `n.gamma_pow`:
        //   when(z_sq_switch_en * is_z0_sq): n.gamma_pow == l.gamma_pow (deg 3)
        //   when(z_sq_switch_en - z_sq_switch_en * is_z0_sq): ... wait, ext_mul would be deg 4!
        //   Instead: update `gamma_pow` on `m_round_q`'s `is_coset_last` (when folding `claim += gamma_pow * yi`!),
        //   so `m_z_sq` simply passes `gamma_pow` straight through unchanged!!
        //   WAIT A SECOND!! If `m_round_q` updates `next_gamma_pow = gamma_pow * round_gamma` on `m_round_q`
        //   and carries `gamma_pow` across `m_z_sq`, then `m_z_sq` needs ZERO `gamma_pow` multiplication!
        //   Wait: `m_z_sq` needs the UN-INCREMENTED `gamma_pow` (`gamma^{q+2}`) for query `q`, and THEN
        //   query `q + 1` needs `gamma^{q+3}`! So `m_round_q` keeps `gamma_pow = gamma^{q+2}`, passes BOTH
        //   `gamma_pow` (for `m_z_sq`) and `round_gamma`, and on `m_z_sq` (`m_z_sq` is deg 1!) we can compute
        //   `next_gp = gamma_pow * round_gamma`? No, `m_round_q` has `is_coset_last` (deg 1!) so on `m_round_q`
        //   we don't even have a degree problem if `m_round_q` sets `n.gamma_pow = l.gamma_pow * l.round_gamma`
        //   ONLY on `m_round_q * (1 - q_is_base_src)`? No, wait: `m_z_sq` runs AFTER `m_round_q`, so if
        //   `m_z_sq` computes `g_next = gamma_pow * round_gamma` in `prev_claim` (not used in `m_z_sq`!)
        //   gated by `l.m_z_sq` (deg 1 × deg 2 = **DEGREE 3**!!):
        //   - On `is_z0_sq == 1`: `n.gamma_pow == l.gamma_pow` (deg 3)
        //   - On `is_z0_sq == 0`: `n.gamma_pow == l.prev_claim` (deg 3, where `l.prev_claim == l.gamma_pow * l.round_gamma`!)
        //   BOOM!! ZERO EXTRA COLUMNS, STRICTLY DEGREE <= 3!!
        assert_ext_eq(
            &mut builder.when(l.m_z_sq),
            l.prev_claim.map(Into::into),
            ext_mul(l.gamma_pow.map(Into::into), l.round_gamma.map(Into::into)),
        );
        assert_ext_eq(
            &mut builder
                .when_transition()
                .when(l.z_sq_switch_en * l.is_z0_sq),
            n.gamma_pow.map(Into::into),
            l.gamma_pow.map(Into::into),
        );
        assert_ext_eq(
            &mut builder
                .when_transition()
                .when(l.z_sq_switch_en - l.z_sq_switch_en * l.is_z0_sq),
            n.gamma_pow.map(Into::into),
            l.prev_claim.map(Into::into),
        );
        for (na, la) in [
            (n.prev_claim, l.claim),
            (n.round_gamma, l.round_gamma),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(l.z_sq_switch_en),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // =========================================================================
        // Mode 5 (`m_round_q`, 16 coset rows/query): non-final rounds + BaseCase source spot
        // =========================================================================
        builder.assert_eq(l.q_is_r0 + l.q_is_later + l.q_is_base_src, l.m_round_q);
        builder.when(l.q_is_r0).assert_zero(l.whir_round);
        builder.when(l.q_is_later).assert_zero(l.round_oh[0]);
        builder
            .when(l.q_is_base_src)
            .assert_eq(l.whir_round + AB::Expr::ONE, num_whir_rounds.clone());
        builder.assert_eq(l.q_draw_en, l.m_round_q * l.is_coset_first);
        builder
            .when(l.m_round_q)
            .assert_eq(l.tx_en[0], l.is_coset_first);
        for k in 1..D_EF {
            builder.when(l.m_round_q).assert_zero(l.tx_en[k]);
        }
        builder.when(l.m_round_q).assert_one(l.tx_sample);
        builder.when(l.q_draw_en).assert_zero(l.coset_row);
        builder.when(l.q_draw_en).assert_one(l.q_tw);
        builder
            .when(l.q_draw_en)
            .assert_eq(l.q_bit_src, l.tx_val[0]);
        builder.when(l.q_draw_en).assert_eq(l.exp_base, l.omega_rs);
        builder
            .when(l.q_draw_en)
            .assert_eq(l.exp_bit_src, l.q_bit_src);
        builder
            .when(l.q_draw_en)
            .assert_eq(l.exp_num_bits, l.log_rs - AB::Expr::from_usize(self.k_whir));
        builder
            .when(l.q_draw_en)
            .assert_eq(l.exp_result, l.q_zi_root);
        builder.when(l.m_round_q * l.is_coset_last).assert_eq(
            l.coset_row,
            AB::Expr::from_usize((1usize << self.k_whir) - 1),
        );
        // On q_is_r0: cw_val == mu_acc0 + mu_acc1 + mu_acc2
        assert_ext_eq(
            &mut builder.when(l.q_is_r0),
            l.cw_val.map(Into::into),
            ext_add(
                ext_add(l.mu_acc0.map(Into::into), l.mu_acc1.map(Into::into)),
                l.mu_acc2.map(Into::into),
            ),
        );
        // On non-base_src: claim == prev_claim + gamma_pow * q_yi (deg 3 gated by `m_round_q - q_is_base_src`!)
        assert_ext_eq(
            &mut builder.when(l.q_is_r0 + l.q_is_later),
            l.claim.map(Into::into),
            ext_add(
                l.prev_claim.map(Into::into),
                ext_mul(l.gamma_pow.map(Into::into), l.q_yi.map(Into::into)),
            ),
        );

        let omega4 = babybear_omega_4();
        let cont_coset = l.m_round_q * (AB::Expr::ONE - l.is_coset_last);
        builder
            .when_transition()
            .when(cont_coset.clone())
            .assert_one(n.m_round_q);
        builder
            .when_transition()
            .when(cont_coset.clone())
            .assert_zero(n.is_coset_first);
        builder
            .when_transition()
            .when(cont_coset.clone())
            .assert_eq(n.coset_row, l.coset_row + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_coset.clone())
            .assert_eq(n.q_tw, l.q_tw * AB::Expr::from(omega4));
        builder
            .when_transition()
            .when(cont_coset.clone())
            .assert_eq(n.tidx, l.tidx + l.is_coset_first);
        for (nv, lv) in [
            (n.whir_round, l.whir_round),
            (n.q_is_r0, l.q_is_r0),
            (n.q_is_later, l.q_is_later),
            (n.q_is_base_src, l.q_is_base_src),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
            (n.inv_2k_rem, l.inv_2k_rem),
            (n.query_idx, l.query_idx),
            (n.q_bit_src, l.q_bit_src),
            (n.q_zi_root, l.q_zi_root),
            (n.q_zi, l.q_zi),
        ] {
            builder
                .when_transition()
                .when(cont_coset.clone())
                .assert_eq(nv, lv);
        }
        for (na, la) in [
            (n.prev_claim, l.prev_claim),
            (n.q_yi, l.q_yi),
            (n.round_gamma, l.round_gamma),
            (n.gamma_pow, l.gamma_pow),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(cont_coset.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // End of coset for non-base_src (`(q_is_r0 + q_is_later) * is_coset_last`): jump to `m_z_sq` for `q_zi`!
        let end_q_round = (l.q_is_r0 + l.q_is_later) * l.is_coset_last;
        builder
            .when_transition()
            .when(end_q_round.clone())
            .assert_one(n.m_z_sq);
        builder
            .when_transition()
            .when(end_q_round.clone())
            .assert_zero(n.is_z0_sq);
        builder
            .when_transition()
            .when(end_q_round.clone())
            .assert_zero(n.step);
        for (nv, lv) in [
            (n.tidx, l.tidx),
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
            (n.inv_2k_rem, l.inv_2k_rem),
            (n.query_idx, l.query_idx),
        ] {
            builder
                .when_transition()
                .when(end_q_round.clone())
                .assert_eq(nv, lv);
        }
        let zi_ef = [
            l.q_zi.into(),
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        assert_ext_eq(
            &mut builder.when_transition().when(end_q_round.clone()),
            n.z_orig.map(Into::into),
            zi_ef.clone(),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(end_q_round.clone()),
            n.z_sq_cur.map(Into::into),
            zi_ef,
        );
        assert_ext_eq(
            &mut builder.when_transition().when(end_q_round.clone()),
            n.sq_prev_eq.map(Into::into),
            one_ef.clone(),
        );
        for (na, la) in [
            (n.claim, l.claim),
            (n.round_gamma, l.round_gamma),
            (n.gamma_pow, l.gamma_pow),
            (n.extra_target_acc, l.extra_target_acc),
            (n.bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(end_q_round.clone()),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // End of coset for BaseCase source spot (`q_is_base_src * is_coset_last`):
        //   either next source query `q + 1` or (when `is_mode_last == 1`, `q + 1 == t_r`) enter `m_mask_spot`!
        let end_q_base = l.q_is_base_src * l.is_coset_last;
        builder
            .when(l.q_is_base_src * l.is_mode_last)
            .assert_one(l.is_coset_last);
        builder
            .when(l.q_is_base_src * l.is_mode_last)
            .assert_eq(l.query_idx + AB::Expr::ONE, l.t_r);
        let next_q_base = end_q_base - l.q_is_base_src * l.is_mode_last;
        builder
            .when_transition()
            .when(next_q_base.clone())
            .assert_one(n.q_is_base_src);
        builder
            .when_transition()
            .when(next_q_base.clone())
            .assert_one(n.is_coset_first);
        builder
            .when_transition()
            .when(next_q_base.clone())
            .assert_eq(n.query_idx, l.query_idx + AB::Expr::ONE);
        for (nv, lv) in [
            (n.tidx, l.tidx),
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
        ] {
            builder
                .when_transition()
                .when(next_q_base.clone())
                .assert_eq(nv, lv);
        }
        let exit_q_base = l.q_is_base_src * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_q_base.clone())
            .assert_one(n.m_mask_spot);
        builder
            .when_transition()
            .when(exit_q_base.clone())
            .assert_zero(n.query_idx);
        builder
            .when_transition()
            .when(exit_q_base.clone())
            .assert_zero(n.mask_id);
        builder
            .when_transition()
            .when(exit_q_base.clone())
            .assert_eq(n.tidx, l.tidx);
        builder
            .when_transition()
            .when(exit_q_base)
            .assert_zero(n.whir_round);

        // =========================================================================
        // Mode 6 (`m_round_gamma`, 1 row/non-final round): authenticate gamma & advance round
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_round_gamma).assert_one(l.tx_en[k]);
        }
        builder.when(l.m_round_gamma).assert_one(l.tx_sample);
        assert_ext_eq(
            &mut builder.when(l.m_round_gamma),
            l.tx_val.map(Into::into),
            l.round_gamma.map(Into::into),
        );
        builder
            .when_transition()
            .when(l.m_round_gamma)
            .assert_one(n.m_round_sc);
        builder
            .when_transition()
            .when(l.m_round_gamma)
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(l.m_round_gamma)
            .assert_eq(n.tidx, l.tidx + AB::Expr::from_u32(4));
        builder
            .when_transition()
            .when(l.m_round_gamma)
            .assert_eq(n.whir_round, l.whir_round + AB::Expr::ONE);
        builder
            .when_transition()
            .when(l.m_round_gamma)
            .assert_eq(n.log_rs, l.log_rs - AB::Expr::ONE);
        builder
            .when_transition()
            .when(l.m_round_gamma)
            .assert_eq(n.omega_rs, l.omega_rs * l.omega_rs);
        builder.when_transition().when(l.m_round_gamma).assert_eq(
            n.inv_2k_rem,
            l.inv_2k_rem * AB::Expr::from_usize(1usize << self.k_whir),
        );
        for (na, la) in [
            (n.prev_claim, l.prev_claim),
            (n.prev_extra_target, l.extra_target_acc),
            (n.cur_bp, l.bp),
        ] {
            assert_ext_eq(
                &mut builder.when_transition().when(l.m_round_gamma),
                na.map(Into::into),
                la.map(Into::into),
            );
        }

        // =========================================================================
        // Mode 7 (`m_base_hdr`, steps 0..=8): beta_base, fresh commits, mu_g, gamma_fin,
        //   BlindedTranscriptBus, BaseCaseTargetResultBus, base_pow, omega_mask
        // =========================================================================
        builder
            .when(l.m_base_hdr)
            .assert_eq(l.is_mode_last, l.step_oh[8]);
        builder.when(l.m_base_hdr).assert_zero(l.step_oh[9]);
        let bh_4f: AB::Expr = l.m_base_hdr - l.m_base_hdr * (l.step_oh[7] + l.step_oh[8]);
        for k in 0..D_EF {
            builder.when(bh_4f.clone()).assert_one(l.tx_en[k]);
        }
        builder
            .when(l.m_base_hdr * (l.step_oh[0] + l.step_oh[6]))
            .assert_one(l.tx_sample);
        builder
            .when(
                l.m_base_hdr
                    * (l.step_oh[1] + l.step_oh[2] + l.step_oh[3] + l.step_oh[4] + l.step_oh[5]),
            )
            .assert_zero(l.tx_sample);
        assert_ext_eq(
            &mut builder.when(l.m_base_hdr * l.step_oh[0]),
            l.tx_val.map(Into::into),
            l.beta_base.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when(l.m_base_hdr * l.step_oh[0]),
            l.joint_target.map(Into::into),
            ext_add(
                l.prev_claim.map(Into::into),
                l.extra_target_acc.map(Into::into),
            ),
        );
        for k in 0..D_EF {
            builder
                .when(l.m_base_hdr * l.step_oh[1])
                .assert_eq(l.cw_commit_buf[k], l.tx_val[k]);
            builder
                .when(l.m_base_hdr * l.step_oh[2])
                .assert_eq(l.cm_root[k], l.cw_commit_buf[k]);
            builder
                .when(l.m_base_hdr * l.step_oh[2])
                .assert_eq(l.cm_root[4 + k], l.tx_val[k]);
            builder
                .when(l.m_base_hdr * l.step_oh[3])
                .assert_eq(l.cw_commit_buf[k], l.tx_val[k]);
            builder
                .when(l.m_base_hdr * l.step_oh[4])
                .assert_eq(l.cm_root[k], l.cw_commit_buf[k]);
            builder
                .when(l.m_base_hdr * l.step_oh[4])
                .assert_eq(l.cm_root[4 + k], l.tx_val[k]);
            builder
                .when(l.m_base_hdr * l.step_oh[5])
                .assert_eq(l.mu_g[k], l.tx_val[k]);
            builder
                .when(l.base_hdr_6)
                .assert_eq(l.gamma_fin[k], l.tx_val[k]);
        }
        builder
            .when(l.m_base_hdr * l.step_oh[2])
            .assert_eq(l.cm_major, AB::Expr::from_u32(3));
        builder
            .when(l.m_base_hdr * l.step_oh[2])
            .assert_zero(l.cm_minor);
        builder
            .when(l.m_base_hdr * l.step_oh[4])
            .assert_eq(l.cm_major, AB::Expr::from_u32(4));
        builder
            .when(l.m_base_hdr * l.step_oh[4])
            .assert_one(l.cm_minor);
        for k in 0..D_EF {
            builder
                .when_transition()
                .when(l.m_base_hdr * (l.step_oh[1] + l.step_oh[3]))
                .assert_eq(n.cw_commit_buf[k], l.cw_commit_buf[k]);
        }
        // Step 8 also authenticates omega_mask via PowerCheckerBus(27 - log_mask_domain) + ExpBitsLenBus!
        // Note: on step 8, pow_check_en may ALSO need PowerCheckerBus(base_pow_bits) — so authenticate
        // omega_mask on `m_base_hdr` step 7 (which only observes pow_witness, no pow_check_en!) -> Wait:
        // we put `exp_omega_en` on `m_base_hdr * step_oh[8]`, let's check if step 8 has TWO PowerChecker lookups:
        // `pow_lkp_en` is separate from `pow_check_en` (two separate `pow_bus.lookup_key` calls: one for
        // `pow_check_en`, one for `pow_lkp_en`!) so step 8 handles BOTH cleanly in parallel!!
        builder.when(l.m_base_hdr * l.step_oh[8]).assert_eq(
            l.pow_lkp_log,
            AB::Expr::from_u32(27) - log_mask_domain.clone(),
        );
        builder
            .when(l.m_base_hdr * l.step_oh[8])
            .assert_eq(l.pow_lkp_exp, l.exp_bit_src);
        builder
            .when(l.m_base_hdr * l.step_oh[8])
            .assert_eq(l.exp_result, l.omega_mask);

        // Shared PoW checks for query_pow (`m_round_hdr` 6,7) and base_pow (`m_base_hdr` 7,8)
        let is_pow_row: AB::Expr = l.is_pow_obs + l.is_pow_smp;
        builder
            .when(AB::Expr::ONE - is_pow_row.clone())
            .assert_zero(l.pow_active);
        builder
            .when_transition()
            .when(l.is_pow_obs)
            .assert_eq(n.pow_active, l.pow_active);
        builder
            .when(l.m_round_hdr * l.step_oh[7])
            .assert_eq(l.pow_bits, query_pow_bits);
        builder
            .when(l.m_base_hdr * l.step_oh[8])
            .assert_eq(l.pow_bits, base_pow_bits);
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

        let cont_bh = l.m_base_hdr * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_bh.clone())
            .assert_one(n.m_base_hdr);
        builder
            .when_transition()
            .when(cont_bh.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_bh.clone() - l.base_hdr_6)
            .assert_eq(n.tidx, l.tidx + row_tx_cnt.clone());
        builder.when_transition().when(l.base_hdr_6).assert_eq(
            n.tidx,
            l.tidx + AB::Expr::from_u32(4) + AB::Expr::from_u32(4) * l.total_blinded_coeffs,
        );
        for (nv, lv) in [
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
        ] {
            builder
                .when_transition()
                .when(cont_bh.clone())
                .assert_eq(nv, lv);
        }
        // Exit m_base_hdr -> m_eq_suffix (step = 0, c_shifted = 0)
        let exit_bh = l.m_base_hdr * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_bh.clone())
            .assert_one(n.m_eq_suffix);
        builder
            .when_transition()
            .when(exit_bh.clone())
            .assert_zero(n.step);
        builder
            .when_transition()
            .when(exit_bh.clone())
            .assert_zero(n.c_shifted);
        builder
            .when_transition()
            .when(exit_bh.clone())
            .assert_eq(n.tidx, l.tidx + row_tx_cnt);
        for (nv, lv) in [
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
        ] {
            builder
                .when_transition()
                .when(exit_bh.clone())
                .assert_eq(nv, lv);
        }

        // =========================================================================
        // Mode 8 (`m_eq_suffix`, `final_len` rows): emit prefix * eq_suffix[c]
        // =========================================================================
        for k in 0..D_EF {
            builder.when(l.m_eq_suffix).assert_zero(l.tx_en[k]);
        }
        builder.when(l.m_eq_suffix).assert_zero(l.term_poly_id);
        builder
            .when(l.m_eq_suffix)
            .assert_eq(l.term_coeff_idx, l.step);
        assert_ext_eq(
            &mut builder.when(l.m_eq_suffix),
            l.term_val.map(Into::into),
            ext_mul(l.prefix.map(Into::into), l.eq_suffix_val.map(Into::into)),
        );
        builder
            .when(l.m_eq_suffix * l.is_mode_last)
            .assert_eq(l.step + AB::Expr::ONE, l.final_len);
        let cont_suf = l.m_eq_suffix * (AB::Expr::ONE - l.is_mode_last);
        builder
            .when_transition()
            .when(cont_suf.clone())
            .assert_one(n.m_eq_suffix);
        builder
            .when_transition()
            .when(cont_suf.clone())
            .assert_eq(n.step, l.step + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_suf.clone())
            .assert_eq(n.c_shifted, l.c_shifted + l.pow2_t);
        for (nv, lv) in [
            (n.tidx, l.tidx),
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
        ] {
            builder
                .when_transition()
                .when(cont_suf.clone())
                .assert_eq(nv, lv);
        }
        // Exit m_eq_suffix -> m_round_q (BaseCase source spot checks, q = 0)
        let exit_suf = l.m_eq_suffix * l.is_mode_last;
        builder
            .when_transition()
            .when(exit_suf.clone())
            .assert_one(n.q_is_base_src);
        builder
            .when_transition()
            .when(exit_suf.clone())
            .assert_one(n.is_coset_first);
        builder
            .when_transition()
            .when(exit_suf.clone())
            .assert_zero(n.query_idx);
        for (nv, lv) in [
            (n.tidx, l.tidx),
            (n.whir_round, l.whir_round),
            (n.log_rs, l.log_rs),
            (n.omega_rs, l.omega_rs),
        ] {
            builder
                .when_transition()
                .when(exit_suf.clone())
                .assert_eq(nv, lv);
        }

        // =========================================================================
        // Mode 9 (`m_mask_spot`, `mask_queries * total_masks` rows)
        // =========================================================================
        let mut moh_sum = AB::Expr::ZERO;
        let mut moh_val = AB::Expr::ZERO;
        for k in 0..MAX_MASKS_OH {
            moh_sum += l.mask_oh[k].into();
            moh_val += l.mask_oh[k] * AB::Expr::from_usize(k);
        }
        builder.assert_eq(moh_sum, l.m_mask_spot);
        builder.assert_eq(moh_val, l.m_mask_spot * l.mask_id);

        builder
            .when(l.m_mask_spot)
            .assert_eq(l.tx_en[0], l.mask_oh[0]);
        for k in 1..D_EF {
            builder.when(l.m_mask_spot).assert_zero(l.tx_en[k]);
        }
        builder.when(l.m_mask_spot).assert_one(l.tx_sample);
        builder
            .when(l.mask_oh[0])
            .assert_eq(l.q_bit_src, l.tx_val[0]);
        builder
            .when(l.mask_oh[0])
            .assert_eq(l.exp_base, l.omega_mask);
        builder
            .when(l.mask_oh[0])
            .assert_eq(l.exp_bit_src, l.q_bit_src);
        builder
            .when(l.mask_oh[0])
            .assert_eq(l.exp_num_bits, log_mask_domain.clone());
        builder.when(l.mask_oh[0]).assert_eq(l.exp_result, l.q_zi);

        // Pin `carried_major, carried_minor, carried_ef_idx, mask_poly_len` from `mask_id` & `hdr_p`:
        //   - sumcheck masks (`mask_is_sc == 1`): `mask_id < 2 + num_whir_rounds`, carried=(4, 0, mask_id)
        //   - code-switch masks (`mask_is_sc == 0`): `cs_r = mask_id - (2 + num_whir_rounds)`, carried=(2, cs_r, 0)
        //   Wait: enforce exact `mask_is_sc` transition at `mask_id == 2 + num_whir_rounds`:
        //     - `mask_oh[0] => mask_is_sc == 1`
        //     - when `mask_is_sc` flips `1 -> 0` between rows: assert `n.mask_id == 2 + num_whir_rounds`!
        builder.when(l.mask_oh[0]).assert_one(l.mask_is_sc);
        builder.when(l.m_mask_spot).assert_eq(
            l.carried_major,
            AB::Expr::TWO + AB::Expr::TWO * l.mask_is_sc,
        );
        builder.when(l.m_mask_spot).assert_eq(
            l.carried_minor,
            (AB::Expr::ONE - l.mask_is_sc) * (l.mask_id - AB::Expr::TWO - num_whir_rounds.clone()),
        );
        builder
            .when(l.m_mask_spot)
            .assert_eq(l.carried_ef_idx, l.mask_is_sc * l.mask_id);
        // Pin `mask_poly_len`:
        //   mask 0: 8*n_max + mask_queries
        //   mask 1: 3*m_stack + mask_queries
        //   sc masks >= 2: 3*k_whir + mask_queries
        //   cs mask `cs_r`: round_queries[cs_r] + 1 + mask_queries (using `round_oh`? No, `cs_r` is in `0..3`:
        //   check `cs_r` via `(1 - mask_is_sc)` -> notice on `m_mask_spot`, `whir_round` is free to hold `cs_r`!
        //   Wait: if `whir_round` holds `cs_r` (`0` when `mask_is_sc == 1`, `carried_minor` when `mask_is_sc == 0`),
        //   then `l.t_r` ALREADY equals `hdr_p[18 + cs_r]` automatically via `round_oh`!! GENIUS!!)
        builder
            .when(l.m_mask_spot)
            .assert_eq(l.whir_round, l.carried_minor);
        let sc_ge2: AB::Expr = l.mask_is_sc - l.mask_oh[0] - l.mask_oh[1];
        let expected_mask_len = l.mask_oh[0] * (AB::Expr::from_u32(8) * n_max)
            + l.mask_oh[1] * (AB::Expr::from_u32(3) * m_stack.clone())
            + sc_ge2 * AB::Expr::from_usize(3 * self.k_whir)
            + (AB::Expr::ONE - l.mask_is_sc) * (l.t_r + AB::Expr::ONE)
            + mask_queries.clone();
        builder
            .when(l.m_mask_spot)
            .assert_eq(l.mask_poly_len, expected_mask_len);

        // Transitions inside m_mask_spot (`is_deg_last` marks last mask_id of a query!)
        builder
            .when(l.m_mask_spot * l.is_deg_last)
            .assert_eq(l.mask_id + AB::Expr::ONE, total_masks);
        builder
            .when(l.m_mask_spot * l.is_mode_last)
            .assert_one(l.is_deg_last);
        builder
            .when(l.m_mask_spot * l.is_mode_last)
            .assert_eq(l.query_idx + AB::Expr::ONE, mask_queries);
        let cont_ms_same_q = l.m_mask_spot * (AB::Expr::ONE - l.is_deg_last);
        builder
            .when_transition()
            .when(cont_ms_same_q.clone())
            .assert_one(n.m_mask_spot);
        builder
            .when_transition()
            .when(cont_ms_same_q.clone())
            .assert_eq(n.query_idx, l.query_idx);
        builder
            .when_transition()
            .when(cont_ms_same_q.clone())
            .assert_eq(n.mask_id, l.mask_id + AB::Expr::ONE);
        builder
            .when_transition()
            .when(cont_ms_same_q.clone())
            .assert_eq(n.tidx, l.tidx + l.mask_oh[0]);
        builder
            .when_transition()
            .when(cont_ms_same_q.clone())
            .assert_eq(n.q_bit_src, l.q_bit_src);
        builder
            .when_transition()
            .when(cont_ms_same_q.clone())
            .assert_eq(n.q_zi, l.q_zi);
        let sc_flip = l.mask_is_sc - n.mask_is_sc;
        builder
            .when_transition()
            .when(cont_ms_same_q)
            .assert_bool(sc_flip);
        // Strictly degree 3: whenever mask_is_sc flips 1 -> 0 across rows, n.carried_minor == 0
        // (which pins n.mask_id == 2 + num_whir_rounds via the carried_minor constraint!).
        builder
            .when_transition()
            .assert_zero(l.mask_is_sc * (AB::Expr::ONE - n.mask_is_sc) * n.carried_minor);

        let next_ms_q = l.m_mask_spot * l.is_deg_last - l.is_proof_last;
        builder
            .when_transition()
            .when(next_ms_q.clone())
            .assert_one(n.m_mask_spot);
        builder
            .when_transition()
            .when(next_ms_q.clone())
            .assert_eq(n.query_idx, l.query_idx + AB::Expr::ONE);
        builder
            .when_transition()
            .when(next_ms_q.clone())
            .assert_zero(n.mask_id);
        builder
            .when_transition()
            .when(next_ms_q)
            .assert_eq(n.tidx, l.tidx + l.mask_oh[0]);

        // Pin `pow_lkp_en`, `exp_lkp_en`, `term_send_en` cleanly!
        builder.assert_eq(l.exp_lkp_en, l.exp_omega_en + l.q_draw_en + l.mask_oh[0]);
        builder
            .when(l.exp_omega_en)
            .assert_eq(l.exp_base, AB::Expr::from(babybear_two_adic_gen_27()));
        builder
            .when(l.exp_omega_en)
            .assert_eq(l.exp_num_bits, AB::Expr::from_u32(27));
        builder.assert_eq(l.term_send_en, l.m_add_mask + sc_is_sum + l.m_eq_suffix);
        // `pow_lkp_en`: active on `m_init` (steps 0..3), `m_base_hdr * step_oh[8]`, and `m_add_mask` m1 start
        builder
            .when(l.m_init + l.m_base_hdr * l.step_oh[8])
            .assert_one(l.pow_lkp_en);
        builder
            .when(l.m_add_mask * l.pow_lkp_en)
            .assert_eq(l.pow_lkp_log, m_stack - AB::Expr::ONE);
        builder
            .when(l.m_add_mask * l.pow_lkp_en)
            .assert_eq(l.pow_lkp_exp, l.scale_m1);

        // =========================================================================
        // All Bus Interactions
        // =========================================================================
        // 1. ScheduleHeaderBus on is_init_0
        let hdr_msg: Vec<AB::Expr> = l.hdr_p.iter().map(|&x| x.into()).collect();
        self.header_bus.0.lookup_key(builder, hdr_msg, l.is_init_0);

        // 2. Receive Phase3To4Bus on is_init_0
        let mut p34 = Vec::with_capacity(2 + 4 * DIGEST_SIZE + 8 * D_EF);
        p34.push(l.proof_idx.into());
        p34.push(l.tidx.into());
        p34.extend(l.common_main_commit.map(Into::into));
        p34.extend(l.pre_commit.map(Into::into));
        p34.extend(l.fraction_commit.map(Into::into));
        p34.extend(l.sumcheck_masks_commit.map(Into::into));
        p34.extend(l.claim.map(Into::into));
        p34.extend(l.mu.map(Into::into));
        p34.extend(l.mu_pow_pre.map(Into::into));
        p34.extend(l.mu_pow_fr.map(Into::into));
        p34.extend(l.libra_g.map(Into::into));
        p34.extend(l.g_r_target.map(Into::into));
        p34.extend(l.stacking_mu_tilde.map(Into::into));
        p34.extend(l.h_u_target.map(Into::into));
        self.phase3_to_4_bus.0.receive(builder, p34, l.is_init_0);

        // 3. Consume up to 4 transcript elements per row on TranscriptBus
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

        // 4. PowerCheckerBus (general power lookups + PoW checks), RightShiftBus, ExpBitsLenBus
        self.pow_bus.lookup_key(
            builder,
            PowerCheckerBusMessage {
                log: l.pow_lkp_log.into(),
                exp: l.pow_lkp_exp.into(),
            },
            l.pow_lkp_en,
        );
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
                base: l.exp_base.into(),
                bit_src: l.exp_bit_src.into(),
                num_bits: l.exp_num_bits.into(),
                result: l.exp_result.into(),
            },
            l.exp_lkp_en,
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

        // 5. Lookup ScheduleCommitDescBus & serve SaltedCommitmentsBus on commit_serve_en
        self.commit_desc_bus.0.lookup_key(
            builder,
            [
                l.cm_major.into(),
                l.cm_minor.into(),
                l.cm_tree_k.into(),
                l.cm_has_salt.into(),
                l.cm_leaf_w.into(),
                l.cm_depth.into(),
            ],
            l.commit_serve_en,
        );
        let mut scm = Vec::with_capacity(7 + DIGEST_SIZE);
        scm.push(l.proof_idx.into());
        scm.push(l.cm_major.into());
        scm.push(l.cm_minor.into());
        scm.push(l.cm_tree_k.into());
        scm.push(l.cm_has_salt.into());
        scm.push(l.cm_leaf_w.into());
        scm.push(l.cm_depth.into());
        scm.extend(l.cm_root.map(Into::into));
        self.salted_commitments_bus.0.add_key_with_lookups(
            builder,
            scm,
            l.cm_lookups * l.commit_serve_en,
        );

        // 6. Receive 3 LeafMuBatchBus messages on q_is_r0
        for (minor, start_pow, acc) in [
            (0usize, one_ef, l.mu_acc0.map(Into::into)),
            (
                1usize,
                l.mu_pow_pre.map(Into::into),
                l.mu_acc1.map(Into::into),
            ),
            (
                2usize,
                l.mu_pow_fr.map(Into::into),
                l.mu_acc2.map(Into::into),
            ),
        ] {
            let mut bm = Vec::with_capacity(5 + 3 * D_EF);
            bm.push(l.proof_idx.into());
            bm.push(l.query_idx.into());
            bm.push(l.q_bit_src.into());
            bm.push(AB::Expr::from_usize(minor));
            bm.push(l.coset_row.into());
            bm.extend(l.mu.map(Into::into));
            bm.extend(start_pow);
            bm.extend(acc);
            self.leaf_mu_batch_bus.0.receive(builder, bm, l.q_is_r0);
        }

        // 7. Receive OpenedEfBus:
        //    - Slot A (primary): on `q_is_later + q_is_base_src` -> cw_val from `(1, r - 1)`,
        //      OR on `m_mask_spot` -> carried_val from `(carried_major, carried_minor, 0, carried_ef_idx)`
        //    - Slot B (fresh): on `q_is_base_src * is_coset_last` -> g_val from `(3, 0, 0, 0)`,
        //      OR on `m_mask_spot` -> fresh_val from `(4, 1, 0, mask_id)`
        let ef_a_en: AB::Expr = l.q_is_later + l.q_is_base_src + l.m_mask_spot;
        let mut efa = Vec::with_capacity(7 + D_EF);
        efa.push(l.proof_idx.into());
        efa.push(
            (l.q_is_later + l.q_is_base_src) * AB::Expr::ONE + l.m_mask_spot * l.carried_major,
        );
        efa.push(
            (l.q_is_later + l.q_is_base_src) * (l.whir_round - AB::Expr::ONE)
                + l.m_mask_spot * l.carried_minor,
        );
        efa.push(l.query_idx.into());
        efa.push(l.q_bit_src.into());
        efa.push((l.q_is_later + l.q_is_base_src) * l.coset_row);
        efa.push(l.m_mask_spot * l.carried_ef_idx);
        efa.extend(l.cw_val.map(Into::into));
        self.opened_ef_bus.0.receive(builder, efa, ef_a_en);

        let ef_b_en: AB::Expr = l.q_is_base_src * l.is_coset_last + l.m_mask_spot;
        let mut efb = Vec::with_capacity(7 + D_EF);
        efb.push(l.proof_idx.into());
        efb.push(l.q_is_base_src * AB::Expr::from_u32(3) + l.m_mask_spot * AB::Expr::from_u32(4));
        efb.push(l.m_mask_spot.into());
        efb.push(l.query_idx.into());
        efb.push(l.q_bit_src.into());
        efb.push(AB::Expr::ZERO);
        efb.push(l.m_mask_spot * l.mask_id);
        efb.extend(l.g_val.map(Into::into));
        self.opened_ef_bus.0.receive(builder, efb, ef_b_en);

        // 8. Send height-0 leaves onto ZkWhirFoldingBus on every m_round_q row
        let mut fm = Vec::with_capacity(9 + 2 * D_EF);
        fm.push(l.proof_idx.into());
        fm.push(l.whir_round.into());
        fm.push(l.query_idx.into());
        fm.push(AB::Expr::ZERO); // height = 0
        fm.push(l.q_zi_root.into());
        fm.push(l.coset_row.into());
        fm.push(AB::Expr::from_usize(1usize << self.k_whir));
        fm.push(l.q_tw.into());
        fm.push(l.q_zi.into());
        fm.extend(l.cw_val.map(Into::into));
        fm.extend(l.q_yi.map(Into::into));
        self.whir_folding_bus.0.send(builder, fm, l.m_round_q);

        // 9. Receive WhirSumcheckEndBus on sc_is_1 & WhirAlphaStreamBus on sc_alpha_en
        let mut wem = Vec::with_capacity(5 + 5 * D_EF);
        wem.push(l.proof_idx.into());
        wem.push(l.whir_round.into());
        wem.push(l.tidx + AB::Expr::from_u32(4));
        wem.push(l.tidx_sc_end.into());
        wem.push(folding_pow_bits);
        wem.extend(l.prev_claim.map(Into::into));
        wem.extend(l.mu_tilde_r.map(Into::into));
        wem.extend(l.eps_r.map(Into::into));
        wem.extend(l.eps_r_inv.map(Into::into));
        wem.extend(l.claim.map(Into::into));
        self.whir_sc_end_bus.0.receive(builder, wem, sc_is_1);

        let mut wam = Vec::with_capacity(3 + D_EF);
        wam.push(l.proof_idx.into());
        wam.push(l.whir_round.into());
        wam.push(l.var_idx.into());
        wam.extend(l.add_chal.map(Into::into));
        self.whir_alpha_stream_bus
            .0
            .receive(builder, wam, l.sc_alpha_en);

        // 10. Lookup ChallengeVecLookupBus (`VEC_R`/`VEC_U` on `add_cov_start_en`, `VEC_WHIR_ALPHA` on `sq_in_eq`)
        let mut cvm1 = Vec::with_capacity(3 + D_EF);
        cvm1.push(l.proof_idx.into());
        cvm1.push(
            (AB::Expr::ONE - l.mask_phase_is_m1) * AB::Expr::from_usize(VEC_R)
                + l.mask_phase_is_m1 * AB::Expr::from_usize(VEC_U),
        );
        cvm1.push(l.var_idx.into());
        cvm1.extend(l.add_chal.map(Into::into));
        self.challenge_vec_bus
            .0
            .lookup_key(builder, cvm1, l.add_cov_start_en);

        let mut cvm2 = Vec::with_capacity(3 + D_EF);
        cvm2.push(l.proof_idx.into());
        cvm2.push(AB::Expr::from_usize(VEC_WHIR_ALPHA));
        cvm2.push(l.sq_alpha_idx.into());
        cvm2.extend(l.sq_alpha.map(Into::into));
        self.challenge_vec_bus
            .0
            .lookup_key(builder, cvm2, l.sq_in_eq);

        // 11. Receive EqPolyResultBus: prefix (on base_hdr_6) and eq_suffix[c] (on m_eq_suffix)
        let mut eqp = Vec::with_capacity(9 + 2 * D_EF);
        eqp.push(l.proof_idx.into());
        eqp.push(AB::Expr::from_usize(EQ_TAG_WHIR_PREFIX));
        eqp.push(AB::Expr::ZERO);
        eqp.push(l.total_folds_t.into());
        eqp.push(AB::Expr::ONE); // is_mobius = 1
        eqp.push(AB::Expr::from_usize(VEC_U));
        eqp.push(AB::Expr::from_usize(VEC_WHIR_ALPHA));
        eqp.push(AB::Expr::ZERO);
        eqp.push(AB::Expr::ZERO);
        eqp.extend(l.prefix.map(Into::into));
        eqp.extend(l.eq_suffix_rot_unused.map(Into::into));
        self.eq_poly_result_bus
            .0
            .receive(builder, eqp, l.base_hdr_6);

        let mut eqs = Vec::with_capacity(9 + 2 * D_EF);
        eqs.push(l.proof_idx.into());
        eqs.push(AB::Expr::from_usize(EQ_TAG_WHIR_SUFFIX));
        eqs.push(l.c_shifted.into());
        eqs.push(log_final);
        eqs.push(AB::Expr::ZERO); // is_mobius = 0
        eqs.push(AB::Expr::from_usize(VEC_U));
        eqs.push(AB::Expr::ZERO);
        eqs.push(l.total_folds_t.into());
        eqs.push(AB::Expr::ONE); // r_is_bits = 1
        eqs.extend(l.eq_suffix_val.map(Into::into));
        eqs.extend(l.eq_suffix_rot_unused.map(Into::into));
        self.eq_poly_result_bus
            .0
            .receive(builder, eqs, l.m_eq_suffix);

        // 12. Receive BlindedTranscriptBus & BaseCaseTargetResultBus on base_hdr_6
        self.blinded_tx_bus.0.receive(
            builder,
            [
                l.proof_idx.into(),
                l.tidx + AB::Expr::from_u32(4),
                l.total_blinded_coeffs.into(),
                AB::Expr::ONE + l.hdr_p[22].into(),
            ],
            l.base_hdr_6,
        );
        let mut btr = Vec::with_capacity(1 + 3 * D_EF);
        btr.push(l.proof_idx.into());
        btr.extend(l.mu_g.map(Into::into));
        btr.extend(l.gamma_fin.map(Into::into));
        btr.extend(l.joint_target.map(Into::into));
        self.base_target_result_bus
            .0
            .receive(builder, btr, l.base_hdr_6);

        // 13. Send CovectorStartBus on cov_send_en
        let mut csm = Vec::with_capacity(4 + 2 * D_EF);
        csm.push(l.proof_idx.into());
        csm.push(l.cov_poly_id.into());
        csm.push(l.cov_start.into());
        csm.push(l.cov_len.into());
        csm.extend(l.cov_init.map(Into::into));
        csm.extend(l.cov_point.map(Into::into));
        self.covector_start_bus.0.send(builder, csm, l.cov_send_en);

        // 14. Send non-geometric BaseCaseTargetTermBus terms on term_send_en
        let mut btt = Vec::with_capacity(3 + D_EF);
        btt.push(l.proof_idx.into());
        btt.push(l.term_poly_id.into());
        btt.push(l.term_coeff_idx.into());
        btt.extend(l.term_val.map(Into::into));
        self.base_target_term_bus
            .0
            .send(builder, btt, l.term_send_en);

        // 15. Receive BaseCaseSpotResultBus on `q_is_base_src * is_coset_last` AND `m_mask_spot`
        let spot_en: AB::Expr = l.q_is_base_src * l.is_coset_last + l.m_mask_spot;
        let mut bsr = Vec::with_capacity(5 + 3 * D_EF);
        bsr.push(l.proof_idx.into());
        bsr.push(l.m_mask_spot * (AB::Expr::ONE + l.mask_id));
        bsr.push(l.q_is_base_src * (l.final_len + l.t_r) + l.m_mask_spot * l.mask_poly_len);
        bsr.push(l.query_idx.into());
        bsr.push(l.q_zi.into());
        bsr.extend(l.g_val.map(Into::into));
        let carried_spot: [AB::Expr; D_EF] =
            core::array::from_fn(|d| l.q_is_base_src * l.q_yi[d] + l.m_mask_spot * l.cw_val[d]);
        bsr.extend(carried_spot);
        bsr.extend(l.gamma_fin.map(Into::into));
        self.base_spot_result_bus.0.receive(builder, bsr, spot_en);
    }
}

/// Witness for one non-final WHIR round in `ZkWhirDriverAir`.
#[derive(Clone, Debug)]
pub struct WhirDriverRoundWitness {
    pub mu_tilde_r: EF,
    pub eps_r: EF,
    pub tidx_sc_end: usize,
    pub claim_out: EF,
    pub alphas: Vec<EF>,
    /// `Some(...)` for non-final rounds (`r < num_whir_rounds - 1`).
    pub non_final: Option<WhirDriverNonFinalWitness>,
}

#[derive(Clone, Debug)]
pub struct WhirDriverNonFinalWitness {
    pub codeword_commit: Digest,
    pub cw_desc: (usize, bool, usize, usize), // (tree_k, has_salt, lw, depth)
    pub cw_lookups: usize,
    pub cs_mask_commit: Digest,
    pub cs_desc: (usize, bool, usize, usize),
    pub cs_lookups: usize,
    pub z0: EF,
    pub y0: EF,
    pub query_pow_witness: F,
    pub query_pow_sample: F,
    pub gamma: EF,
    /// Per query: `(bit_src, zi_root, zi, yi, coset_leaves)`.
    /// For `r == 0`, `coset_leaves` holds `[mu_acc0, mu_acc1, mu_acc2]` per coset row (16 entries).
    /// For `r > 0`, `coset_leaves` holds `[cw_val, ZERO, ZERO]` per coset row (16 entries).
    pub queries: Vec<(F, F, F, EF, Vec<[EF; 3]>)>,
}

/// Complete Phase 4–5 witness for one active child proof in `ZkWhirDriverAir`.
#[derive(Clone, Debug)]
pub struct ProofWhirDriverWitness {
    pub proof_idx: usize,
    pub tidx_start: usize,
    pub hdr_p: [F; SCHEDULE_HEADER_LEN],
    pub common_main_commit: Digest,
    pub pre_commit: Digest,
    pub fraction_commit: Digest,
    pub sumcheck_masks_commit: Digest,
    /// `(tree_k, has_salt, lw, depth, lookups)` for `(0,0), (0,1), (0,2), (4,0)`.
    pub init_commit_descs: [(usize, bool, usize, usize, usize); 4],
    pub initial_whir_claim: EF,
    pub mu: EF,
    pub mu_pow_pre: EF,
    pub mu_pow_fr: EF,
    pub libra_g: EF,
    pub g_r_target: EF,
    pub stacking_mu_tilde: EF,
    pub h_u_target: EF,
    pub rs: Vec<EF>,
    pub us: Vec<EF>,
    pub rounds: Vec<WhirDriverRoundWitness>,

    pub beta_base: EF,
    pub fresh_main_commit: Digest,
    pub fresh_main_desc: (usize, bool, usize, usize, usize),
    pub fresh_masks_commit: Digest,
    pub fresh_masks_desc: (usize, bool, usize, usize, usize),
    pub mu_g: EF,
    pub gamma_fin: EF,
    pub base_pow_witness: F,
    pub base_pow_sample: F,
    pub prefix: EF,
    pub prefix_rot_unused: EF,
    pub eq_suffix_vals: Vec<(EF, EF)>, // (eq_val, rot_unused) len == final_len
    /// BaseCase source spot checks: `(bit_src, zi_root, zi, f_val, g_val, coset_cw_vals)`.
    pub source_spots: Vec<(F, F, F, EF, EF, Vec<EF>)>,
    /// BaseCase mask spot checks: `(bit_src, w_pt, Vec<(fresh_val, carried_val)>)`.
    pub mask_spots: Vec<(F, F, Vec<(EF, EF)>)>,
}

/// Outputs produced by `generate_whir_driver_trace` to balance downstream tables 1-to-1.
#[derive(Clone, Debug, Default)]
pub struct WhirDriverOutputs {
    /// All geometric stream headers sent on `CovectorStartBus` (exact input to `BaseCaseCovectorAir`!).
    pub covector_streams: Vec<crate::base_case_cov::CovectorStream>,
    /// All non-geometric terms sent on `BaseCaseTargetTermBus` (additive sums + `prefix * eq_suffix`).
    pub direct_target_terms: Vec<crate::base_case_cov::CovectorTerm>,
    /// All `PowerCheckerBus` logs looked up by `ZkWhirDriverAir` (for multiplicity accounting).
    pub pow_logs: Vec<usize>,
    /// All `ExpBitsLenBus` requests `(base, bit_src, num_bits)` made by `ZkWhirDriverAir`.
    pub exp_requests: Vec<(F, F, usize)>,
    /// All `RightShiftBus` requests `(input, shift_bits)` made by `ZkWhirDriverAir`.
    pub shift_requests: Vec<(F, usize)>,
    /// All `ChallengeVecLookupBus` reads `(proof_idx, vec_id, idx)`.
    pub challenge_reads: Vec<(usize, usize, usize)>,
    /// Per-proof verified `joint_target`.
    pub joint_targets: Vec<EF>,
}

/// Generate padded power-of-two trace for `ZkWhirDriverAir`.
pub fn generate_whir_driver_trace(
    witnesses: &[ProofWhirDriverWitness],
    slot1_en: bool,
    k_whir: usize,
    min_height: usize,
) -> Result<(RowMajorMatrix<F>, WhirDriverOutputs)> {
    let expected_cnt = 1 + usize::from(slot1_en);
    ensure!(
        witnesses.len() == expected_cnt,
        "whir_driver witnesses len {} != expected {expected_cnt}",
        witnesses.len()
    );

    let mut rows: Vec<ZkWhirDriverCols<F>> = Vec::new();
    let mut out = WhirDriverOutputs::default();
    let slot1_f = F::from_bool(slot1_en);
    let gen27 = babybear_two_adic_gen_27();
    let omega4 = babybear_omega_4();
    let two_k = 1usize << k_whir;
    let sc_half_scale = F::from_u64(1u64 << (k_whir - 1));
    let inv_2k = F::from_usize(two_k).inverse();

    for (wi, w) in witnesses.iter().enumerate() {
        ensure!(w.proof_idx == wi, "proof_idx mismatch");
        let n_max = w.hdr_p[1].as_canonical_u32() as usize;
        let m_stack = w.hdr_p[2].as_canonical_u32() as usize;
        let log_final = w.hdr_p[3].as_canonical_u32() as usize;
        let log_blowup = w.hdr_p[5].as_canonical_u32() as usize;
        let num_whir_rounds = w.hdr_p[6].as_canonical_u32() as usize;
        let mask_queries = w.hdr_p[8].as_canonical_u32() as usize;
        let log_mask_domain = w.hdr_p[9].as_canonical_u32() as usize;
        let query_pow_bits = w.hdr_p[13].as_canonical_u32() as usize;
        let base_pow_bits = w.hdr_p[14].as_canonical_u32() as usize;
        let total_masks = w.hdr_p[22].as_canonical_u32() as usize;
        let t = num_whir_rounds * k_whir;
        let final_len = 1usize << log_final;
        let pow2_t = 1usize << t;
        let scale_m0 = F::from_u64(1u64 << (n_max - 1));
        let scale_m1 = F::from_u64(1u64 << (m_stack - 1));
        let sum_qs: usize = (0..4)
            .map(|r| w.hdr_p[18 + r].as_canonical_u32() as usize)
            .sum();
        let total_blinded_coeffs = final_len
            + sum_qs
            + 8 * n_max
            + 3 * m_stack
            + 3 * t
            + (num_whir_rounds - 1)
            + total_masks * mask_queries;

        ensure!(w.rounds.len() == num_whir_rounds, "rounds len mismatch");
        ensure!(
            w.eq_suffix_vals.len() == final_len,
            "eq_suffix len mismatch"
        );
        ensure!(
            total_masks <= MAX_MASKS_OH,
            "total_masks exceeds MAX_MASKS_OH"
        );

        let all_alphas: Vec<EF> = w
            .rounds
            .iter()
            .flat_map(|r| r.alphas.iter().copied())
            .collect();
        ensure!(all_alphas.len() == t, "total alphas != t");

        let beta_2 = w.beta_base * w.beta_base;
        let beta_3 = beta_2 * w.beta_base;
        let beta_4 = beta_3 * w.beta_base;
        let beta_5 = beta_4 * w.beta_base;
        let omega_mask = F::two_adic_generator(log_mask_domain);

        // Pre-simulate final claim and extra_target_acc to populate constant `joint_target`
        let mut sim_extra = w.beta_base * w.libra_g
            + beta_2 * w.g_r_target
            + beta_3 * w.stacking_mu_tilde
            + beta_4 * w.h_u_target;
        let mut sim_bp = beta_5;
        let mut sim_claim = w.initial_whir_claim;
        for rw in &w.rounds {
            sim_extra += sim_bp * rw.mu_tilde_r;
            sim_bp *= w.beta_base;
            sim_claim = rw.claim_out;
            if let Some(nf) = &rw.non_final {
                sim_claim += nf.gamma * nf.y0;
                let mut gp = nf.gamma * nf.gamma;
                for q in &nf.queries {
                    sim_claim += gp * q.3;
                    gp *= nf.gamma;
                }
            }
        }
        let joint_target = sim_claim + sim_extra;
        out.joint_targets.push(joint_target);

        let base_row = |whir_round: usize| {
            let mut r = ZkWhirDriverCols {
                is_valid: F::ONE,
                slot1_en: slot1_f,
                proof_idx: F::from_usize(w.proof_idx),
                hdr_p: w.hdr_p,
                total_folds_t: F::from_usize(t),
                pow2_t: F::from_usize(pow2_t),
                final_len: F::from_usize(final_len),
                scale_m0,
                scale_m1,
                total_blinded_coeffs: F::from_usize(total_blinded_coeffs),
                common_main_commit: w.common_main_commit,
                pre_commit: w.pre_commit,
                fraction_commit: w.fraction_commit,
                sumcheck_masks_commit: w.sumcheck_masks_commit,
                mu: ef_to_array(w.mu),
                mu_pow_pre: ef_to_array(w.mu_pow_pre),
                mu_pow_fr: ef_to_array(w.mu_pow_fr),
                libra_g: ef_to_array(w.libra_g),
                g_r_target: ef_to_array(w.g_r_target),
                stacking_mu_tilde: ef_to_array(w.stacking_mu_tilde),
                h_u_target: ef_to_array(w.h_u_target),
                whir_round: F::from_usize(whir_round),
                t_r: w.hdr_p[18 + whir_round],
                omega_mask,
                beta_base: ef_to_array(w.beta_base),
                beta_2: ef_to_array(beta_2),
                beta_3: ef_to_array(beta_3),
                beta_4: ef_to_array(beta_4),
                beta_5: ef_to_array(beta_5),
                joint_target: ef_to_array(joint_target),
                mu_g: ef_to_array(w.mu_g),
                gamma_fin: ef_to_array(w.gamma_fin),
                prefix: ef_to_array(w.prefix),
                ..Default::default()
            };
            r.round_oh[whir_round] = F::ONE;
            r
        };

        let mut tidx = w.tidx_start;
        let mut log_rs = m_stack + log_blowup;
        let mut omega_rs = F::two_adic_generator(log_rs);
        let mut inv_2k_rem = inv_2k.exp_u64((num_whir_rounds - 1) as u64);
        let mut claim = w.initial_whir_claim;
        let mut extra_target = w.beta_base * w.libra_g
            + beta_2 * w.g_r_target
            + beta_3 * w.stacking_mu_tilde
            + beta_4 * w.h_u_target;
        let mut bp = beta_5;

        // =====================================================================
        // Mode 0: m_init (4 rows)
        // =====================================================================
        let init_commits: [(usize, usize, Digest); 4] = [
            (0, 0, w.common_main_commit),
            (0, 1, w.pre_commit),
            (0, 2, w.fraction_commit),
            (4, 0, w.sumcheck_masks_commit),
        ];
        for st in 0..4usize {
            let mut r = base_row(0);
            r.m_init = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.is_init_0 = F::from_bool(st == 0);
            r.is_cont_proof = F::from_bool(st > 0);
            r.is_mode_last = F::from_bool(st == 3);
            r.tidx = F::from_usize(tidx);
            r.log_rs = F::from_usize(log_rs);
            r.omega_rs = omega_rs;
            r.inv_2k_rem = inv_2k_rem;
            r.claim = ef_to_array(claim);
            r.extra_target_acc = ef_to_array(extra_target);
            r.bp = ef_to_array(bp);
            r.commit_serve_en = F::ONE;
            let (maj, min, root) = init_commits[st];
            let (tk, hs, lw, dp, lk) = w.init_commit_descs[st];
            r.cm_major = F::from_usize(maj);
            r.cm_minor = F::from_usize(min);
            r.cm_tree_k = F::from_usize(tk);
            r.cm_has_salt = F::from_bool(hs);
            r.cm_leaf_w = F::from_usize(lw);
            r.cm_depth = F::from_usize(dp);
            r.cm_root = root;
            r.cm_lookups = F::from_usize(lk);
            r.pow_lkp_en = F::ONE;
            match st {
                0 => {
                    r.pow_lkp_log = F::from_usize(t);
                    r.pow_lkp_exp = F::from_usize(pow2_t);
                    out.pow_logs.push(t);
                }
                1 => {
                    let shift = 27 - log_rs;
                    let exp_val = F::from_u64(1u64 << shift);
                    r.pow_lkp_log = F::from_usize(shift);
                    r.pow_lkp_exp = exp_val;
                    r.exp_omega_en = F::ONE;
                    r.exp_lkp_en = F::ONE;
                    r.exp_base = gen27;
                    r.exp_bit_src = exp_val;
                    r.exp_num_bits = F::from_u32(27);
                    r.exp_result = omega_rs;
                    out.pow_logs.push(shift);
                    out.exp_requests.push((gen27, exp_val, 27));
                }
                2 => {
                    r.pow_lkp_log = F::from_usize(log_final);
                    r.pow_lkp_exp = F::from_usize(final_len);
                    out.pow_logs.push(log_final);
                }
                3 => {
                    r.pow_lkp_log = F::from_usize(n_max - 1);
                    r.pow_lkp_exp = scale_m0;
                    out.pow_logs.push(n_max - 1);
                }
                _ => unreachable!(),
            }
            rows.push(r);
        }

        // =====================================================================
        // Mode 1: m_add_mask (mask 0 + mask 1)
        // =====================================================================
        for (is_m1, n_vars, deg, vec_id, chals, sc_sum, beta_sum, beta_eval) in [
            (
                false,
                n_max,
                7usize,
                VEC_R,
                &w.rs,
                scale_m0,
                w.beta_base,
                beta_2,
            ),
            (
                true, m_stack, 2usize, VEC_U, &w.us, scale_m1, beta_3, beta_4,
            ),
        ] {
            let stride = deg + 1;
            let poly_id = 1 + usize::from(is_m1);
            let add_term = beta_sum * sc_sum;
            for j in 0..n_vars {
                let ch = chals[j];
                for d in 0..=deg {
                    let coeff_idx = j * stride + d;
                    let tval = if d == 0 { add_term.double() } else { add_term };
                    let is_last_row_mode = is_m1 && j + 1 == n_vars && d == deg;
                    let mut r = base_row(0);
                    r.m_add_mask = F::ONE;
                    r.is_cont_proof = F::ONE;
                    r.is_mode_last = F::from_bool(is_last_row_mode);
                    r.tidx = F::from_usize(tidx);
                    r.log_rs = F::from_usize(log_rs);
                    r.omega_rs = omega_rs;
                    r.inv_2k_rem = inv_2k_rem;
                    r.claim = ef_to_array(claim);
                    r.extra_target_acc = ef_to_array(extra_target);
                    r.bp = ef_to_array(bp);
                    r.mask_phase_is_m1 = F::from_bool(is_m1);
                    r.var_idx = F::from_usize(j);
                    r.deg_idx = F::from_usize(d);
                    r.is_deg_zero = F::from_bool(d == 0);
                    r.is_deg_last = F::from_bool(d == deg);
                    r.add_poly_id = F::from_usize(poly_id);
                    r.add_term = ef_to_array(add_term);
                    r.term_send_en = F::ONE;
                    r.term_poly_id = F::from_usize(poly_id);
                    r.term_coeff_idx = F::from_usize(coeff_idx);
                    r.term_val = ef_to_array(tval);
                    out.direct_target_terms
                        .push(crate::base_case_cov::CovectorTerm {
                            proof_idx: w.proof_idx,
                            poly_id,
                            coeff_idx,
                            cov_val: tval,
                        });
                    if d == 0 {
                        r.add_cov_start_en = F::ONE;
                        r.cov_send_en = F::ONE;
                        r.cov_poly_id = F::from_usize(poly_id);
                        r.cov_start = F::from_usize(coeff_idx);
                        r.cov_len = F::from_usize(stride);
                        r.cov_init = ef_to_array(beta_eval);
                        r.cov_point = ef_to_array(ch);
                        r.add_chal = ef_to_array(ch);
                        out.challenge_reads.push((w.proof_idx, vec_id, j));
                        out.covector_streams
                            .push(crate::base_case_cov::CovectorStream {
                                proof_idx: w.proof_idx,
                                poly_id,
                                start_coeff_idx: coeff_idx,
                                init_term: beta_eval,
                                point: ch,
                                len: stride,
                            });
                    }
                    if is_m1 && j == 0 && d == 0 {
                        r.pow_lkp_en = F::ONE;
                        r.pow_lkp_log = F::from_usize(m_stack - 1);
                        r.pow_lkp_exp = scale_m1;
                        out.pow_logs.push(m_stack - 1);
                    }
                    rows.push(r);
                }
            }
        }

        // =====================================================================
        // Modes 2–6: WHIR rounds 0 .. num_whir_rounds - 1
        // =====================================================================
        for (ri, rw) in w.rounds.iter().enumerate() {
            let is_last_r = ri + 1 == num_whir_rounds;
            let t_r = w.hdr_p[18 + ri].as_canonical_u32() as usize;
            let prev_claim = claim;
            let prev_extra = extra_target;
            let cur_bp = bp;
            extra_target = prev_extra + cur_bp * rw.mu_tilde_r;
            bp = cur_bp * w.beta_base;
            claim = rw.claim_out;
            let eps_inv = rw.eps_r.inverse();
            let eps_inv_scaled = eps_inv * inv_2k_rem;
            let sc_poly_id = 3 + ri;

            // Mode 2: m_round_sc (2 + 3*k_whir rows)
            for st in 0..(2 + 3 * k_whir) {
                let mut r = base_row(ri);
                r.m_round_sc = F::ONE;
                r.is_cont_proof = F::ONE;
                r.step = F::from_usize(st);
                r.is_last_round = F::from_bool(is_last_r);
                r.is_mode_last = F::from_bool(st + 1 == 2 + 3 * k_whir);
                r.log_rs = F::from_usize(log_rs);
                r.omega_rs = omega_rs;
                r.inv_2k_rem = inv_2k_rem;
                r.tidx_sc_end = F::from_usize(rw.tidx_sc_end);
                r.prev_claim = ef_to_array(prev_claim);
                r.claim = ef_to_array(claim);
                r.prev_extra_target = ef_to_array(prev_extra);
                r.extra_target_acc = ef_to_array(extra_target);
                r.cur_bp = ef_to_array(cur_bp);
                r.bp = ef_to_array(bp);
                r.mu_tilde_r = ef_to_array(rw.mu_tilde_r);
                r.eps_r = ef_to_array(rw.eps_r);
                r.eps_r_inv = ef_to_array(eps_inv);
                r.eps_inv_scaled = ef_to_array(eps_inv_scaled);

                if st == 0 {
                    r.tidx = F::from_usize(tidx);
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ZERO;
                    r.tx_val = ef_to_array(rw.mu_tilde_r);
                    tidx += 4;
                } else if st == 1 {
                    r.tidx = F::from_usize(tidx);
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(rw.eps_r);
                    tidx = rw.tidx_sc_end;
                } else {
                    let sidx = st - 2;
                    let j = sidx / 3;
                    let d = sidx % 3;
                    let coeff_idx = 3 * j + d;
                    let tval = cur_bp
                        * if d == 0 {
                            sc_half_scale.double()
                        } else {
                            sc_half_scale
                        };
                    r.tidx = F::from_usize(tidx);
                    r.var_idx = F::from_usize(j);
                    r.deg_idx = F::from_usize(d);
                    r.is_deg_zero = F::from_bool(d == 0);
                    r.is_deg_last = F::from_bool(d == 2);
                    r.term_send_en = F::ONE;
                    r.term_poly_id = F::from_usize(sc_poly_id);
                    r.term_coeff_idx = F::from_usize(coeff_idx);
                    r.term_val = ef_to_array(tval);
                    out.direct_target_terms
                        .push(crate::base_case_cov::CovectorTerm {
                            proof_idx: w.proof_idx,
                            poly_id: sc_poly_id,
                            coeff_idx,
                            cov_val: tval,
                        });
                    if d == 0 {
                        let al = rw.alphas[j];
                        r.sc_alpha_en = F::ONE;
                        r.cov_send_en = F::ONE;
                        r.cov_poly_id = F::from_usize(sc_poly_id);
                        r.cov_start = F::from_usize(3 * j);
                        r.cov_len = F::from_u32(3);
                        r.cov_init = ef_to_array(eps_inv_scaled);
                        r.cov_point = ef_to_array(al);
                        r.add_chal = ef_to_array(al);
                        out.covector_streams
                            .push(crate::base_case_cov::CovectorStream {
                                proof_idx: w.proof_idx,
                                poly_id: sc_poly_id,
                                start_coeff_idx: 3 * j,
                                init_term: eps_inv_scaled,
                                point: al,
                                len: 3,
                            });
                    }
                }
                rows.push(r);
            }

            if let Some(nf) = &rw.non_final {
                ensure!(!is_last_r, "non_final present on last round");
                ensure!(nf.queries.len() == t_r, "round {ri} queries len != t_r");
                ensure!(nf.z0 != EF::ZERO, "degenerate WHIR OOD point z0 == 0");
                let z0_inv = nf.z0.inverse();
                let prev_cl_rh = claim;
                claim = prev_cl_rh + nf.gamma * nf.y0;
                let mut gamma_pow = nf.gamma * nf.gamma;

                // Mode 3: m_round_hdr (8 rows)
                let qpow_en = query_pow_bits > 0;
                let qpow_hi = if qpow_en {
                    let raw = nf.query_pow_sample.as_canonical_u32();
                    ensure!(
                        (raw & ((1u32 << query_pow_bits) - 1)) == 0,
                        "invalid query PoW"
                    );
                    F::from_u32(raw >> query_pow_bits)
                } else {
                    F::ZERO
                };
                let qpow2 = if qpow_en {
                    F::from_u64(1u64 << query_pow_bits)
                } else {
                    F::ZERO
                };
                for st in 0..8usize {
                    let mut r = base_row(ri);
                    r.m_round_hdr = F::ONE;
                    r.is_cont_proof = F::ONE;
                    r.step = F::from_usize(st);
                    r.step_oh[st] = F::ONE;
                    r.is_mode_last = F::from_bool(st == 7);
                    r.tidx = F::from_usize(tidx);
                    r.log_rs = F::from_usize(log_rs);
                    r.omega_rs = omega_rs;
                    r.inv_2k_rem = inv_2k_rem;
                    r.prev_claim = ef_to_array(prev_cl_rh);
                    r.claim = ef_to_array(claim);
                    r.extra_target_acc = ef_to_array(extra_target);
                    r.bp = ef_to_array(bp);
                    r.round_z0 = ef_to_array(nf.z0);
                    r.z0_inv = ef_to_array(z0_inv);
                    r.round_y0 = ef_to_array(nf.y0);
                    r.round_gamma = ef_to_array(nf.gamma);
                    r.gamma_pow = ef_to_array(gamma_pow);
                    match st {
                        0 => {
                            r.tx_en = [F::ONE; D_EF];
                            r.tx_val.copy_from_slice(&nf.codeword_commit[0..4]);
                            r.cw_commit_buf[0..4].copy_from_slice(&nf.codeword_commit[0..4]);
                            tidx += 4;
                        }
                        1 => {
                            r.tx_en = [F::ONE; D_EF];
                            r.tx_val.copy_from_slice(&nf.codeword_commit[4..8]);
                            r.cw_commit_buf[0..4].copy_from_slice(&nf.codeword_commit[0..4]);
                            r.commit_serve_en = F::ONE;
                            r.cm_major = F::ONE;
                            r.cm_minor = F::from_usize(ri);
                            r.cm_tree_k = F::from_usize(nf.cw_desc.0);
                            r.cm_has_salt = F::from_bool(nf.cw_desc.1);
                            r.cm_leaf_w = F::from_usize(nf.cw_desc.2);
                            r.cm_depth = F::from_usize(nf.cw_desc.3);
                            r.cm_root = nf.codeword_commit;
                            r.cm_lookups = F::from_usize(nf.cw_lookups);
                            tidx += 4;
                        }
                        2 => {
                            r.tx_en = [F::ONE; D_EF];
                            r.tx_val.copy_from_slice(&nf.cs_mask_commit[0..4]);
                            r.cw_commit_buf[0..4].copy_from_slice(&nf.cs_mask_commit[0..4]);
                            tidx += 4;
                        }
                        3 => {
                            r.tx_en = [F::ONE; D_EF];
                            r.tx_val.copy_from_slice(&nf.cs_mask_commit[4..8]);
                            r.cw_commit_buf[0..4].copy_from_slice(&nf.cs_mask_commit[0..4]);
                            r.commit_serve_en = F::ONE;
                            r.cm_major = F::TWO;
                            r.cm_minor = F::from_usize(ri);
                            r.cm_tree_k = F::from_usize(nf.cs_desc.0);
                            r.cm_has_salt = F::from_bool(nf.cs_desc.1);
                            r.cm_leaf_w = F::from_usize(nf.cs_desc.2);
                            r.cm_depth = F::from_usize(nf.cs_desc.3);
                            r.cm_root = nf.cs_mask_commit;
                            r.cm_lookups = F::from_usize(nf.cs_lookups);
                            tidx += 4;
                        }
                        4 => {
                            r.tx_en = [F::ONE; D_EF];
                            r.tx_sample = F::ONE;
                            r.tx_val = ef_to_array(nf.z0);
                            tidx += 4;
                        }
                        5 => {
                            r.tx_en = [F::ONE; D_EF];
                            r.tx_val = ef_to_array(nf.y0);
                            tidx += 4;
                        }
                        6 => {
                            r.is_pow_obs = F::ONE;
                            r.pow_active = F::from_bool(qpow_en);
                            r.tx_en[0] = F::from_bool(qpow_en);
                            r.tx_val[0] = if qpow_en {
                                nf.query_pow_witness
                            } else {
                                F::ZERO
                            };
                            tidx += usize::from(qpow_en);
                        }
                        7 => {
                            r.is_pow_smp = F::ONE;
                            r.pow_active = F::from_bool(qpow_en);
                            r.pow_check_en = F::from_bool(qpow_en);
                            r.pow_bits = F::from_usize(query_pow_bits);
                            r.pow_hi = qpow_hi;
                            r.pow2_bits = qpow2;
                            r.tx_en[0] = F::from_bool(qpow_en);
                            r.tx_sample = F::ONE;
                            r.tx_val[0] = if qpow_en {
                                nf.query_pow_sample
                            } else {
                                F::ZERO
                            };
                            if qpow_en {
                                out.pow_logs.push(query_pow_bits);
                                out.shift_requests
                                    .push((nf.query_pow_sample, query_pow_bits));
                            }
                            tidx += usize::from(qpow_en);
                        }
                        _ => unreachable!(),
                    }
                    rows.push(r);
                }

                // Helper closure to emit Mode 4 (`m_z_sq`) for z0 or query zi
                let j_off = (ri + 1) * k_whir;
                let t_minus_j = t - j_off;
                let sq_len = m_stack - j_off;
                let cs_poly_id = 3 + num_whir_rounds + ri;

                let mut push_z_sq = |rows: &mut Vec<ZkWhirDriverCols<F>>,
                                     is_z0: bool,
                                     q_idx: usize,
                                     z_orig: EF,
                                     cur_claim: EF,
                                     cur_gp: EF,
                                     cur_tidx: usize| {
                    let eff_gp = if is_z0 { nf.gamma } else { cur_gp };
                    let gp_scaled = eff_gp * inv_2k_rem;
                    let gp_next_store = cur_gp * nf.gamma;
                    let mut z_cur = z_orig;
                    let mut eq_acc = EF::ONE;

                    for s in 0..sq_len {
                        let z_next = z_cur * z_cur;
                        let in_eq = s < t_minus_j;
                        let is_wf = s == t_minus_j;
                        let is_sw = s + 1 == sq_len;
                        let prev_eq = eq_acc;
                        let (al, az, step_k) = if in_eq {
                            let al = all_alphas[j_off + s];
                            let az = al * z_cur;
                            let sk = EF::ONE - al - z_cur + az.double();
                            eq_acc = prev_eq * sk;
                            out.challenge_reads
                                .push((w.proof_idx, VEC_WHIR_ALPHA, j_off + s));
                            (al, az, sk)
                        } else {
                            (EF::ZERO, EF::ZERO, EF::ZERO)
                        };

                        let mut r = base_row(ri);
                        r.m_z_sq = F::ONE;
                        r.is_cont_proof = F::ONE;
                        r.step = F::from_usize(s);
                        r.is_mode_last = F::from_bool(is_sw);
                        r.tidx = F::from_usize(cur_tidx);
                        r.log_rs = F::from_usize(log_rs);
                        r.omega_rs = omega_rs;
                        r.inv_2k_rem = inv_2k_rem;
                        r.is_z0_sq = F::from_bool(is_z0);
                        r.query_idx = F::from_usize(q_idx);
                        r.sq_in_eq = F::from_bool(in_eq);
                        r.sq_alpha_idx = F::from_usize(if in_eq { j_off + s } else { 0 });
                        r.z_orig = ef_to_array(z_orig);
                        r.z_sq_cur = ef_to_array(z_cur);
                        r.z_sq_next = ef_to_array(z_next);
                        r.sq_alpha = ef_to_array(al);
                        r.sq_az = ef_to_array(az);
                        r.sq_step_k = ef_to_array(step_k);
                        r.sq_prev_eq = ef_to_array(prev_eq);
                        r.sq_eq_acc = ef_to_array(eq_acc);
                        r.claim = ef_to_array(cur_claim);
                        r.prev_claim = ef_to_array(gp_next_store);
                        r.round_gamma = ef_to_array(nf.gamma);
                        r.gamma_pow = ef_to_array(cur_gp);
                        r.next_gamma_pow = ef_to_array(eff_gp);
                        r.gamma_pow_scaled = ef_to_array(gp_scaled);
                        r.extra_target_acc = ef_to_array(extra_target);
                        r.bp = ef_to_array(bp);
                        if is_wf {
                            let init = eff_gp * eq_acc;
                            r.z_sq_wfinal_en = F::ONE;
                            r.cov_send_en = F::ONE;
                            r.cov_poly_id = F::ZERO;
                            r.cov_start = F::ZERO;
                            r.cov_len = F::from_usize(final_len);
                            r.cov_init = ef_to_array(init);
                            r.cov_point = ef_to_array(z_cur);
                            out.covector_streams
                                .push(crate::base_case_cov::CovectorStream {
                                    proof_idx: w.proof_idx,
                                    poly_id: 0,
                                    start_coeff_idx: 0,
                                    init_term: init,
                                    point: z_cur,
                                    len: final_len,
                                });
                        }
                        if is_sw {
                            let init = gp_scaled * z_next;
                            let sw_len = t_r + usize::from(is_z0);
                            r.z_sq_switch_en = F::ONE;
                            r.cov_send_en = F::ONE;
                            r.cov_poly_id = F::from_usize(cs_poly_id);
                            r.cov_start = F::ZERO;
                            r.cov_len = F::from_usize(sw_len);
                            r.cov_init = ef_to_array(init);
                            r.cov_point = ef_to_array(z_orig);
                            out.covector_streams
                                .push(crate::base_case_cov::CovectorStream {
                                    proof_idx: w.proof_idx,
                                    poly_id: cs_poly_id,
                                    start_coeff_idx: 0,
                                    init_term: init,
                                    point: z_orig,
                                    len: sw_len,
                                });
                        }
                        rows.push(r);
                        z_cur = z_next;
                    }
                };

                // Emit z0 squaring
                push_z_sq(&mut rows, true, 0, nf.z0, claim, gamma_pow, tidx);

                // Mode 5 (`m_round_q`) + Mode 4 (`m_z_sq`) for each query q = 0..t_r - 1
                for (q_idx, &(bit_src, zi_root, zi, yi, ref coset_leaves)) in
                    nf.queries.iter().enumerate()
                {
                    ensure!(coset_leaves.len() == two_k, "bad coset len");
                    let prev_cl_q = claim;
                    claim = prev_cl_q + gamma_pow * yi;
                    let mut tw = F::ONE;
                    for c_row in 0..two_k {
                        let is_first_c = c_row == 0;
                        let is_last_c = c_row + 1 == two_k;
                        let mut r = base_row(ri);
                        r.m_round_q = F::ONE;
                        r.is_cont_proof = F::ONE;
                        r.q_is_r0 = F::from_bool(ri == 0);
                        r.q_is_later = F::from_bool(ri > 0);
                        r.is_coset_first = F::from_bool(is_first_c);
                        r.is_coset_last = F::from_bool(is_last_c);
                        r.q_draw_en = F::from_bool(is_first_c);
                        r.tidx = F::from_usize(tidx);
                        r.log_rs = F::from_usize(log_rs);
                        r.omega_rs = omega_rs;
                        r.inv_2k_rem = inv_2k_rem;
                        r.query_idx = F::from_usize(q_idx);
                        r.coset_row = F::from_usize(c_row);
                        r.q_bit_src = bit_src;
                        r.q_zi_root = zi_root;
                        r.q_zi = zi;
                        r.q_tw = tw;
                        r.q_yi = ef_to_array(yi);
                        r.prev_claim = ef_to_array(prev_cl_q);
                        r.claim = ef_to_array(claim);
                        r.round_gamma = ef_to_array(nf.gamma);
                        r.gamma_pow = ef_to_array(gamma_pow);
                        r.extra_target_acc = ef_to_array(extra_target);
                        r.bp = ef_to_array(bp);
                        r.tx_sample = F::ONE;
                        if is_first_c {
                            r.tx_en[0] = F::ONE;
                            r.tx_val[0] = bit_src;
                            r.exp_lkp_en = F::ONE;
                            r.exp_base = omega_rs;
                            r.exp_bit_src = bit_src;
                            r.exp_num_bits = F::from_usize(log_rs - k_whir);
                            r.exp_result = zi_root;
                            out.exp_requests.push((omega_rs, bit_src, log_rs - k_whir));
                            tidx += 1;
                        }
                        let [a0, a1, a2] = coset_leaves[c_row];
                        if ri == 0 {
                            r.mu_acc0 = ef_to_array(a0);
                            r.mu_acc1 = ef_to_array(a1);
                            r.mu_acc2 = ef_to_array(a2);
                            r.cw_val = ef_to_array(a0 + a1 + a2);
                        } else {
                            r.cw_val = ef_to_array(a0);
                        }
                        rows.push(r);
                        tw *= omega4;
                    }
                    push_z_sq(
                        &mut rows,
                        false,
                        q_idx,
                        EF::from(zi),
                        claim,
                        gamma_pow,
                        tidx,
                    );
                    gamma_pow *= nf.gamma;
                }

                // Mode 6: m_round_gamma (1 row)
                let mut rg = base_row(ri);
                rg.m_round_gamma = F::ONE;
                rg.is_cont_proof = F::ONE;
                rg.tidx = F::from_usize(tidx);
                rg.log_rs = F::from_usize(log_rs);
                rg.omega_rs = omega_rs;
                rg.inv_2k_rem = inv_2k_rem;
                rg.tx_en = [F::ONE; D_EF];
                rg.tx_sample = F::ONE;
                rg.tx_val = ef_to_array(nf.gamma);
                rg.round_gamma = ef_to_array(nf.gamma);
                rg.gamma_pow = ef_to_array(gamma_pow);
                rg.query_idx = F::from_usize(t_r);
                rg.prev_claim = ef_to_array(claim);
                rg.claim = ef_to_array(claim);
                rg.extra_target_acc = ef_to_array(extra_target);
                rg.bp = ef_to_array(bp);
                rows.push(rg);

                tidx += 4;
                log_rs -= 1;
                omega_rs = omega_rs.square();
                inv_2k_rem *= F::from_usize(two_k);
            } else {
                ensure!(is_last_r, "missing non_final on non-last round {ri}");
            }
        }

        // =====================================================================
        // Mode 7: m_base_hdr (9 rows, steps 0..=8)
        // =====================================================================
        let last_ri = num_whir_rounds - 1;
        let bpow_en = base_pow_bits > 0;
        let bpow_hi = if bpow_en {
            let raw = w.base_pow_sample.as_canonical_u32();
            ensure!((raw & ((1u32 << base_pow_bits) - 1)) == 0, "bad base PoW");
            F::from_u32(raw >> base_pow_bits)
        } else {
            F::ZERO
        };
        let bpow2 = if bpow_en {
            F::from_u64(1u64 << base_pow_bits)
        } else {
            F::ZERO
        };
        for st in 0..9usize {
            let mut r = base_row(last_ri);
            r.m_base_hdr = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(st);
            r.step_oh[st] = F::ONE;
            r.base_hdr_6 = F::from_bool(st == 6);
            r.is_mode_last = F::from_bool(st == 8);
            r.tidx = F::from_usize(tidx);
            r.log_rs = F::from_usize(log_rs);
            r.omega_rs = omega_rs;
            r.inv_2k_rem = inv_2k_rem;
            r.prev_claim = ef_to_array(claim);
            r.claim = ef_to_array(claim);
            r.extra_target_acc = ef_to_array(extra_target);
            r.bp = ef_to_array(bp);
            match st {
                0 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.beta_base);
                    tidx += 4;
                }
                1 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.fresh_main_commit[0..4]);
                    r.cw_commit_buf[0..4].copy_from_slice(&w.fresh_main_commit[0..4]);
                    tidx += 4;
                }
                2 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.fresh_main_commit[4..8]);
                    r.cw_commit_buf[0..4].copy_from_slice(&w.fresh_main_commit[0..4]);
                    r.commit_serve_en = F::ONE;
                    r.cm_major = F::from_u32(3);
                    r.cm_minor = F::ZERO;
                    r.cm_tree_k = F::from_usize(w.fresh_main_desc.0);
                    r.cm_has_salt = F::from_bool(w.fresh_main_desc.1);
                    r.cm_leaf_w = F::from_usize(w.fresh_main_desc.2);
                    r.cm_depth = F::from_usize(w.fresh_main_desc.3);
                    r.cm_root = w.fresh_main_commit;
                    r.cm_lookups = F::from_usize(w.fresh_main_desc.4);
                    tidx += 4;
                }
                3 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.fresh_masks_commit[0..4]);
                    r.cw_commit_buf[0..4].copy_from_slice(&w.fresh_masks_commit[0..4]);
                    tidx += 4;
                }
                4 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val.copy_from_slice(&w.fresh_masks_commit[4..8]);
                    r.cw_commit_buf[0..4].copy_from_slice(&w.fresh_masks_commit[0..4]);
                    r.commit_serve_en = F::ONE;
                    r.cm_major = F::from_u32(4);
                    r.cm_minor = F::ONE;
                    r.cm_tree_k = F::from_usize(w.fresh_masks_desc.0);
                    r.cm_has_salt = F::from_bool(w.fresh_masks_desc.1);
                    r.cm_leaf_w = F::from_usize(w.fresh_masks_desc.2);
                    r.cm_depth = F::from_usize(w.fresh_masks_desc.3);
                    r.cm_root = w.fresh_masks_commit;
                    r.cm_lookups = F::from_usize(w.fresh_masks_desc.4);
                    tidx += 4;
                }
                5 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_val = ef_to_array(w.mu_g);
                    tidx += 4;
                }
                6 => {
                    r.tx_en = [F::ONE; D_EF];
                    r.tx_sample = F::ONE;
                    r.tx_val = ef_to_array(w.gamma_fin);
                    r.eq_suffix_rot_unused = ef_to_array(w.prefix_rot_unused);
                    tidx += 4 + 4 * total_blinded_coeffs;
                }
                7 => {
                    r.is_pow_obs = F::ONE;
                    r.pow_active = F::from_bool(bpow_en);
                    r.tx_en[0] = F::from_bool(bpow_en);
                    r.tx_val[0] = if bpow_en { w.base_pow_witness } else { F::ZERO };
                    tidx += usize::from(bpow_en);
                }
                8 => {
                    let shift = 27 - log_mask_domain;
                    let exp_val = F::from_u64(1u64 << shift);
                    r.is_pow_smp = F::ONE;
                    r.pow_active = F::from_bool(bpow_en);
                    r.pow_check_en = F::from_bool(bpow_en);
                    r.pow_bits = F::from_usize(base_pow_bits);
                    r.pow_hi = bpow_hi;
                    r.pow2_bits = bpow2;
                    r.tx_en[0] = F::from_bool(bpow_en);
                    r.tx_sample = F::ONE;
                    r.tx_val[0] = if bpow_en { w.base_pow_sample } else { F::ZERO };
                    r.pow_lkp_en = F::ONE;
                    r.pow_lkp_log = F::from_usize(shift);
                    r.pow_lkp_exp = exp_val;
                    r.exp_omega_en = F::ONE;
                    r.exp_lkp_en = F::ONE;
                    r.exp_base = gen27;
                    r.exp_bit_src = exp_val;
                    r.exp_num_bits = F::from_u32(27);
                    r.exp_result = omega_mask;
                    out.pow_logs.push(shift);
                    out.exp_requests.push((gen27, exp_val, 27));
                    if bpow_en {
                        out.pow_logs.push(base_pow_bits);
                        out.shift_requests.push((w.base_pow_sample, base_pow_bits));
                    }
                    tidx += usize::from(bpow_en);
                }
                _ => unreachable!(),
            }
            rows.push(r);
        }

        // =====================================================================
        // Mode 8: m_eq_suffix (`final_len` rows)
        // =====================================================================
        for (c, &(eq_v, rot_u)) in w.eq_suffix_vals.iter().enumerate() {
            let tval = w.prefix * eq_v;
            let mut r = base_row(last_ri);
            r.m_eq_suffix = F::ONE;
            r.is_cont_proof = F::ONE;
            r.step = F::from_usize(c);
            r.is_mode_last = F::from_bool(c + 1 == final_len);
            r.tidx = F::from_usize(tidx);
            r.log_rs = F::from_usize(log_rs);
            r.omega_rs = omega_rs;
            r.c_shifted = F::from_usize(c * pow2_t);
            r.eq_suffix_val = ef_to_array(eq_v);
            r.eq_suffix_rot_unused = ef_to_array(rot_u);
            r.term_send_en = F::ONE;
            r.term_poly_id = F::ZERO;
            r.term_coeff_idx = F::from_usize(c);
            r.term_val = ef_to_array(tval);
            out.direct_target_terms
                .push(crate::base_case_cov::CovectorTerm {
                    proof_idx: w.proof_idx,
                    poly_id: 0,
                    coeff_idx: c,
                    cov_val: tval,
                });
            rows.push(r);
        }

        // =====================================================================
        // Mode 5 (BaseCase source spot checks, `t_fin * 16` rows)
        // =====================================================================
        let t_fin = w.hdr_p[18 + last_ri].as_canonical_u32() as usize;
        ensure!(w.source_spots.len() == t_fin, "source_spots len != t_fin");
        for (q_idx, &(bit_src, zi_root, zi, f_val, g_val, ref coset_vals)) in
            w.source_spots.iter().enumerate()
        {
            ensure!(coset_vals.len() == two_k, "bad source spot coset len");
            let is_last_q = q_idx + 1 == t_fin;
            let mut tw = F::ONE;
            for c_row in 0..two_k {
                let is_first_c = c_row == 0;
                let is_last_c = c_row + 1 == two_k;
                let mut r = base_row(last_ri);
                r.m_round_q = F::ONE;
                r.is_cont_proof = F::ONE;
                r.q_is_base_src = F::ONE;
                r.is_coset_first = F::from_bool(is_first_c);
                r.is_coset_last = F::from_bool(is_last_c);
                r.q_draw_en = F::from_bool(is_first_c);
                r.is_mode_last = F::from_bool(is_last_q && is_last_c);
                r.tidx = F::from_usize(tidx);
                r.log_rs = F::from_usize(log_rs);
                r.omega_rs = omega_rs;
                r.query_idx = F::from_usize(q_idx);
                r.coset_row = F::from_usize(c_row);
                r.q_bit_src = bit_src;
                r.q_zi_root = zi_root;
                r.q_zi = zi;
                r.q_tw = tw;
                r.q_yi = ef_to_array(f_val);
                r.cw_val = ef_to_array(coset_vals[c_row]);
                if is_last_c {
                    r.g_val = ef_to_array(g_val);
                }
                r.tx_sample = F::ONE;
                if is_first_c {
                    r.tx_en[0] = F::ONE;
                    r.tx_val[0] = bit_src;
                    r.exp_lkp_en = F::ONE;
                    r.exp_base = omega_rs;
                    r.exp_bit_src = bit_src;
                    r.exp_num_bits = F::from_usize(log_rs - k_whir);
                    r.exp_result = zi_root;
                    out.exp_requests.push((omega_rs, bit_src, log_rs - k_whir));
                    tidx += 1;
                }
                rows.push(r);
                tw *= omega4;
            }
        }

        // =====================================================================
        // Mode 9: m_mask_spot (`mask_queries * total_masks` rows)
        // =====================================================================
        ensure!(
            w.mask_spots.len() == mask_queries,
            "mask_spots len mismatch"
        );
        let num_sc_masks = 2 + num_whir_rounds;
        for (q_idx, &(bit_src, w_pt, ref mask_pairs)) in w.mask_spots.iter().enumerate() {
            ensure!(mask_pairs.len() == total_masks, "mask_pairs len mismatch");
            let is_last_q = q_idx + 1 == mask_queries;
            for (mid, &(fresh_val, carried_val)) in mask_pairs.iter().enumerate() {
                let is_sc = mid < num_sc_masks;
                let cs_r = if is_sc { 0 } else { mid - num_sc_masks };
                let poly_len = if mid == 0 {
                    8 * n_max + mask_queries
                } else if mid == 1 {
                    3 * m_stack + mask_queries
                } else if is_sc {
                    3 * k_whir + mask_queries
                } else {
                    (w.hdr_p[18 + cs_r].as_canonical_u32() as usize) + 1 + mask_queries
                };
                let is_last_m = mid + 1 == total_masks;
                let is_final_row = is_last_q && is_last_m;
                let mut r = base_row(cs_r);
                r.m_mask_spot = F::ONE;
                r.is_cont_proof = F::ONE;
                r.is_deg_last = F::from_bool(is_last_m);
                r.is_mode_last = F::from_bool(is_final_row);
                r.is_proof_last = F::from_bool(is_final_row);
                r.tidx = F::from_usize(tidx);
                r.query_idx = F::from_usize(q_idx);
                r.mask_id = F::from_usize(mid);
                r.mask_oh[mid] = F::ONE;
                r.mask_is_sc = F::from_bool(is_sc);
                r.mask_poly_len = F::from_usize(poly_len);
                r.carried_major = F::from_usize(if is_sc { 4 } else { 2 });
                r.carried_minor = F::from_usize(cs_r);
                r.carried_ef_idx = F::from_usize(if is_sc { mid } else { 0 });
                r.q_bit_src = bit_src;
                r.q_zi = w_pt;
                r.g_val = ef_to_array(fresh_val);
                r.cw_val = ef_to_array(carried_val);
                r.tx_sample = F::ONE;
                if mid == 0 {
                    r.tx_en[0] = F::ONE;
                    r.tx_val[0] = bit_src;
                    r.exp_lkp_en = F::ONE;
                    r.exp_base = omega_mask;
                    r.exp_bit_src = bit_src;
                    r.exp_num_bits = F::from_usize(log_mask_domain);
                    r.exp_result = w_pt;
                    out.exp_requests
                        .push((omega_mask, bit_src, log_mask_domain));
                    tidx += 1;
                }
                rows.push(r);
            }
        }
    }

    let height = rows.len().max(min_height).next_power_of_two();
    let pad = ZkWhirDriverCols {
        slot1_en: slot1_f,
        ..Default::default()
    };
    rows.resize(height, pad);
    let width = ZkWhirDriverCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        let slice = flat.len();
        flat.resize(slice + width, F::ZERO);
        let dst: &mut ZkWhirDriverCols<F> =
            core::borrow::BorrowMut::borrow_mut(&mut flat[slice..slice + width]);
        *dst = r;
    }
    Ok((RowMajorMatrix::new(flat, width), out))
}
