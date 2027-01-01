//! Full 34-AIR 2-slot recursive ZK-SWIRL frame builder, exact fixed-point key generator,
//! deterministic 2-child preflight + multiplicity aggregator, and narrow `release = 2`
//! recursive prover/verifier API (`prove_z1`, `prove_z`, `verify_z`).
//!
//! Zero patches to `openvm-stark-backend`, `openvm-recursion-circuit`, or `openvm-poseidon2-air`.

use std::{collections::BTreeMap, sync::Arc};

use eyre::{ensure, Result};
use openvm_poseidon2_air::{Poseidon2Config, Poseidon2SubChip, POSEIDON2_WIDTH};
use openvm_recursion_circuit::{
    bus::{Poseidon2CompressBus, Poseidon2PermuteBus, TranscriptBus},
    primitives::{
        bus::{ExpBitsLenBus, PowerCheckerBus, RangeCheckerBus, RightShiftBus},
        exp_bits_len::ExpBitsLenAir,
        pow::PowerCheckerAir,
        range::RangeCheckerAir,
    },
    transcript::{poseidon2::Poseidon2Air, transcript::TranscriptAir},
};
use openvm_stark_backend::{
    prover::{AirProvingContext, ProvingContext},
    AirRef, BaseAirWithPublicValues, PartitionedBaseAir,
};
use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32, TwoAdicField};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_prove::{Circuit, Engine, ZkProvingKey, ZkSwirlEngine};
use vlean_zk_verify::{
    air::{eval_dag_ef, eval_group_rg, eval_interaction_denom_num},
    params::{
        binary_k_fold, eval_eq_index, eval_eq_rot_cube, eval_mobius_eq_mle, eval_poly_horner,
        interpolate_at_0_to_d, interpolate_quadratic_at_012, precompute_inv_fact,
    },
    transcript::{
        public_stmt_trailer_pad, Digest, DuplexTranscript, Poseidon2MerkleHasher, DIGEST_SIZE,
        DOM_STMT, D_EF, EF, F,
    },
    verify_and_decode,
    vk::release_key_pvs,
    ZkVerifyingKey,
};

use crate::{
    base_case_cov::{generate_covector_trace, BaseCaseCovectorAir, CovectorStartBus},
    base_case_spot::{
        generate_spot_check_trace, BaseCaseSpotCheckAir, BaseCaseSpotResultBus, SpotCheckWitness,
    },
    base_case_target::{
        generate_base_case_target_trace, BaseCaseTargetAir, BaseCaseTargetResultBus,
        BaseCaseTargetTermBus, BaseCaseTargetWitness, BlindedCoeffLookupBus,
    },
    blinded_coeff::{
        generate_blinded_coeff_trace, BlindedCoeffTableAir, BlindedTranscriptBus, ProofBlindedPolys,
    },
    eq_eval::{
        generate_eq_poly_trace, ChallengeVecLookupBus, EqPolyAir, EqPolyLookupBus, EqPolyResultBus,
        EqPolyWitness, VEC_R, VEC_U, VEC_WHIR_ALPHA, VEC_XI,
    },
    leaf_sponge::{
        generate_leaf_sponge_trace, LeafMuBatchBus, LeafSpongeAir, LeafSpongeWitness, OpenedEfBus,
    },
    libra_zerocheck::{
        generate_libra_zerocheck_trace, LibraZeroCheckAir, LibraZeroCheckEndBus,
        LibraZeroCheckWitness, S_DEG,
    },
    logup_group::{
        generate_logup_group_trace, AirLogUpWitness, CommittedLogUpGroupAir, LogUpAirOutputBus,
        LogUpFractionInputBus, LogUpInteractionInputBus,
    },
    primitives_gen::{
        generate_exp_bits_len_trace, generate_poseidon2_trace,
        generate_poseidon2_trace_with_constants, generate_power_checker_trace,
        generate_range_checker_trace, generate_transcript_trace, generate_whir_folding_trace,
        poseidon2_salt_constants, poseidon2_tx_constants, RecordedTranscript, WhirFoldQueryWitness,
    },
    salted_merkle::{
        generate_salted_merkle_trace, CommitmentDescriptor, SaltedCommitmentsBus, SaltedMerkleBus,
        SaltedMerkleOpeningWitness, SaltedMerkleVerifyAir,
    },
    schedule_dag::{
        encode_schedule, frame_without_pre_commit, generate_schedule_dag_trace,
        CachedScheduleDagAir, ChildDagEvalWitness, ChildEnableBus, ChildPvLookupBus,
        ColumnOpeningLookupBus, DagCstrOutputBus, DagNodeLookupBus, LayerFlagBus,
        ScheduleAirMetaBus, ScheduleCommitDescBus, ScheduleHeaderBus, ScheduleLogUpItemBus,
        ScheduleLogUpMsgBus, ScheduleSliceBus, MAX_WHIR_ROUNDS_ENCODED, OPEN_KIND_MAIN,
        OPEN_KIND_PRE, SCHEDULE_HEADER_LEN,
    },
    stacking_wrap::{
        generate_eq_wrap_trace, generate_stacking_sumcheck_trace, EqWrapBaseAir, EqWrapDeltaBus,
        ProofEqWrapWitness, StackingEndBus, StackingMaskedSumcheckAir, StackingSumcheckWitness,
    },
    vlean_ops::{
        compute_axiom_sets, generate_rearrange_traces, generate_weaken_traces, RearrangeTree,
        WeakenItem, ZBranchAir, ZCopyAir, ZEntryAir, ZItemAir, ZItemBus, ZPathAir, ZPathBus,
        AXIOMS,
    },
    whir_rounds::{
        generate_whir_sumcheck_trace, WhirAlphaStreamBus, WhirSumcheckEndBus,
        WhirSumcheckRoundWitness, ZkWhirAlphaBus, ZkWhirFoldingAir, ZkWhirFoldingBus,
        ZkWhirSumcheckAir,
    },
    z_frame::{
        ChildKeyBus, ChildKind, RearrangeBus, StatementBinaryBus, WeakenPairBus, ZKeyAir, ZOp,
        ZStatementAir, Z_KEY_PV_LEN,
    },
    zk_header_openings::{
        generate_header_openings_trace, HeaderAirWitness, Phase3To4Bus, ProofHeaderOpeningsWitness,
        ZkHeaderAndOpeningsAir,
    },
    zk_phase1::{
        generate_air_claim_fold_trace, generate_logup_msg_eval_trace, AirClaimFoldEntry,
        LogUpChallengesBus, LogUpMsgEvalWitness, ProofClaimFoldWitness, ZeroCheckFAtRBus,
        ZkAirClaimFoldAir, ZkLogUpMsgEvalAir, EQ_TAG_ZEROCHECK,
    },
    zk_stacking_q::{
        generate_stacking_q_trace, ProofStackingQWitness, StackingQOutputBus, StackingSliceWitness,
        ZkStackingQAir, EQ_TAG_STACK_HI, EQ_TAG_STACK_LO_ROT,
    },
    zk_whir_driver::{
        generate_whir_driver_trace, ProofWhirDriverWitness, WhirDriverNonFinalWitness,
        WhirDriverRoundWitness, ZkWhirDriverAir, EQ_TAG_WHIR_PREFIX, EQ_TAG_WHIR_SUFFIX,
        MAX_MASKS_OH,
    },
};

/// Index of `CachedScheduleDagAir` (matching `Z0::JOIN_AIR = 3`).
pub const SCHEDULE_DAG_AIR_IDX: usize = 3;
/// Total number of AIRs in the complete Option 2 recursive frame (`0..32`).
pub const NUM_Z_REC_AIRS: usize = 34;

/// Minimal 1-column placeholder at AIR 2 (keeps `CachedScheduleDagAir` at index 3, matching `Z0`).
#[derive(Clone, Copy, Debug)]
pub struct UnsetPvsAir;
impl BaseAir<F> for UnsetPvsAir {
    fn width(&self) -> usize {
        1
    }
}
impl BaseAirWithPublicValues<F> for UnsetPvsAir {}
impl PartitionedBaseAir<F> for UnsetPvsAir {}
impl<AB: AirBuilder<F = F>> Air<AB> for UnsetPvsAir {
    fn eval(&self, builder: &mut AB) {
        let v = {
            let main = builder.main();
            let x = main.row_slice(0).expect("local row")[0].clone();
            x
        };
        builder.assert_zero(v);
    }
}

/// Complete typed bus registry for the 34-AIR Option 2 recursive circuit (`bus IDs 0..56`,
/// with `54` active buses `{0..=52, 55}` and `{53, 54}` isolated unused Poseidon2 ports).
#[derive(Clone, Copy, Debug)]
pub struct ZkRecBuses {
    pub poseidon2_permute: Poseidon2PermuteBus,
    pub poseidon2_compress: Poseidon2CompressBus,
    pub transcript: TranscriptBus,
    pub exp_bits_len: ExpBitsLenBus,
    pub right_shift: RightShiftBus,
    pub pow: PowerCheckerBus,
    pub range: RangeCheckerBus,
    pub whir_alpha: ZkWhirAlphaBus,
    pub whir_folding: ZkWhirFoldingBus,

    pub layer_flag: LayerFlagBus,
    pub stmt_binary: StatementBinaryBus,
    pub child_enable: ChildEnableBus,
    pub child_key: ChildKeyBus,
    pub rearrange: RearrangeBus,
    pub weaken_pair: WeakenPairBus,

    pub sched_header: ScheduleHeaderBus,
    pub sched_air_meta: ScheduleAirMetaBus,
    pub sched_slice: ScheduleSliceBus,
    pub sched_commit_desc: ScheduleCommitDescBus,
    pub sched_logup_item: ScheduleLogUpItemBus,
    pub sched_logup_msg: ScheduleLogUpMsgBus,
    pub dag_node_lookup: DagNodeLookupBus,
    pub col_open_lookup: ColumnOpeningLookupBus,
    pub child_pv_lookup: ChildPvLookupBus,
    pub dag_cstr_out: DagCstrOutputBus,

    pub salted_merkle: SaltedMerkleBus,
    pub salted_commitments: SaltedCommitmentsBus,
    pub leaf_mu_batch: LeafMuBatchBus,
    pub opened_ef: OpenedEfBus,

    pub logup_challenges: LogUpChallengesBus,
    pub logup_in: LogUpInteractionInputBus,
    pub logup_fr: LogUpFractionInputBus,
    pub logup_out: LogUpAirOutputBus,
    pub zc_f_at_r: ZeroCheckFAtRBus,
    pub libra_end: LibraZeroCheckEndBus,

    pub stacking_end: StackingEndBus,
    pub eq_wrap_delta: EqWrapDeltaBus,
    pub eq_poly_result: EqPolyResultBus,
    pub eq_poly_lookup: EqPolyLookupBus,
    pub challenge_vec: ChallengeVecLookupBus,
    pub phase3_to_4: Phase3To4Bus,
    pub stacking_q_out: StackingQOutputBus,

    pub blinded_lookup: BlindedCoeffLookupBus,
    pub blinded_tx: BlindedTranscriptBus,
    pub base_target_term: BaseCaseTargetTermBus,
    pub base_target_result: BaseCaseTargetResultBus,
    pub base_spot_result: BaseCaseSpotResultBus,

    pub whir_alpha_stream: WhirAlphaStreamBus,
    pub whir_sc_end: WhirSumcheckEndBus,
    pub covector_start: CovectorStartBus,
    pub z_path: ZPathBus,
    pub z_item: ZItemBus,

    /// Dedicated `P_tx` permute bus (active, wired to `TranscriptAir`) and isolated unused compress port.
    pub poseidon2_tx_permute: Poseidon2PermuteBus,
    pub poseidon2_tx_compress: Poseidon2CompressBus,
    /// Dedicated `P_salt` isolated unused permute port and active compress bus (wired to `SaltedMerkleVerifyAir`).
    pub poseidon2_salt_permute: Poseidon2PermuteBus,
    pub poseidon2_salt_compress: Poseidon2CompressBus,
}

impl Default for ZkRecBuses {
    fn default() -> Self {
        Self {
            poseidon2_permute: Poseidon2PermuteBus::new(0),
            poseidon2_compress: Poseidon2CompressBus::new(1),
            transcript: TranscriptBus::new(2),
            exp_bits_len: ExpBitsLenBus::new(3),
            right_shift: RightShiftBus::new(4),
            pow: PowerCheckerBus::new(5),
            range: RangeCheckerBus::new(6),
            whir_alpha: ZkWhirAlphaBus::new(7),
            whir_folding: ZkWhirFoldingBus::new(8),

            layer_flag: LayerFlagBus::new(9),
            stmt_binary: StatementBinaryBus::new(10),
            child_enable: ChildEnableBus::new(11),
            child_key: ChildKeyBus::new(12),
            rearrange: RearrangeBus::new(13),
            weaken_pair: WeakenPairBus::new(14),

            sched_header: ScheduleHeaderBus::new(15),
            sched_air_meta: ScheduleAirMetaBus::new(16),
            sched_slice: ScheduleSliceBus::new(17),
            sched_commit_desc: ScheduleCommitDescBus::new(18),
            sched_logup_item: ScheduleLogUpItemBus::new(19),
            sched_logup_msg: ScheduleLogUpMsgBus::new(20),
            dag_node_lookup: DagNodeLookupBus::new(21),
            col_open_lookup: ColumnOpeningLookupBus::new(22),
            child_pv_lookup: ChildPvLookupBus::new(23),
            dag_cstr_out: DagCstrOutputBus::new(24),

            salted_merkle: SaltedMerkleBus::new(25),
            salted_commitments: SaltedCommitmentsBus::new(26),
            leaf_mu_batch: LeafMuBatchBus::new(27),
            opened_ef: OpenedEfBus::new(28),

            logup_challenges: LogUpChallengesBus::new(29),
            logup_in: LogUpInteractionInputBus::new(30),
            logup_fr: LogUpFractionInputBus::new(31),
            logup_out: LogUpAirOutputBus::new(32),
            zc_f_at_r: ZeroCheckFAtRBus::new(33),
            libra_end: LibraZeroCheckEndBus::new(34),

            stacking_end: StackingEndBus::new(35),
            eq_wrap_delta: EqWrapDeltaBus::new(36),
            eq_poly_result: EqPolyResultBus::new(37),
            eq_poly_lookup: EqPolyLookupBus::new(38),
            challenge_vec: ChallengeVecLookupBus::new(39),
            phase3_to_4: Phase3To4Bus::new(40),
            stacking_q_out: StackingQOutputBus::new(41),

            blinded_lookup: BlindedCoeffLookupBus::new(42),
            blinded_tx: BlindedTranscriptBus::new(43),
            base_target_term: BaseCaseTargetTermBus::new(44),
            base_target_result: BaseCaseTargetResultBus::new(45),
            base_spot_result: BaseCaseSpotResultBus::new(46),

            whir_alpha_stream: WhirAlphaStreamBus::new(47),
            whir_sc_end: WhirSumcheckEndBus::new(48),
            covector_start: CovectorStartBus::new(49),
            z_path: ZPathBus::new(50),
            z_item: ZItemBus::new(51),

            poseidon2_tx_permute: Poseidon2PermuteBus::new(52),
            poseidon2_tx_compress: Poseidon2CompressBus::new(53),
            poseidon2_salt_permute: Poseidon2PermuteBus::new(54),
            poseidon2_salt_compress: Poseidon2CompressBus::new(55),
        }
    }
}

/// Build the complete 34-AIR 2-slot recursive frame (100% parameter-independent of child VK shape!).
pub fn build_z_rec_airs(k_whir: usize, axiom_sets: [Digest; 1 << AXIOMS]) -> Vec<AirRef<SC>> {
    let b = ZkRecBuses::default();
    let p2_subair = Poseidon2SubChip::<F, 1>::new(Poseidon2Config::default().constants).air;
    let p2_tx_subair = Poseidon2SubChip::<F, 1>::new(poseidon2_tx_constants()).air;
    let p2_salt_subair = Poseidon2SubChip::<F, 1>::new(poseidon2_salt_constants()).air;
    let airs: Vec<AirRef<SC>> = vec![
        // 0: ZKeyAir (48 PVs)
        Arc::new(ZKeyAir {
            layer_flag_bus: b.layer_flag,
            stmt_binary_bus: b.stmt_binary,
            child_enable_bus: b.child_enable,
            child_key_bus: b.child_key,
            child_pv_bus: b.child_pv_lookup,
        }),
        // 1: ZStatementAir (16 PVs)
        Arc::new(ZStatementAir {
            layer_flag_bus: b.layer_flag,
            stmt_binary_bus: b.stmt_binary,
            child_pv_bus: b.child_pv_lookup,
            poseidon2_compress_bus: b.poseidon2_compress,
            rearrange_bus: b.rearrange,
            weaken_pair_bus: b.weaken_pair,
        }),
        // 2: UnsetPvsAir (keeps CachedScheduleDagAir at index 3)
        Arc::new(UnsetPvsAir),
        // 3: CachedScheduleDagAir (`cached_main = E(child_frame, layer_is_z1)`)
        Arc::new(CachedScheduleDagAir {
            layer_flag_bus: b.layer_flag,
            child_enable_bus: b.child_enable,
            header_bus: b.sched_header,
            air_meta_bus: b.sched_air_meta,
            slice_bus: b.sched_slice,
            commit_desc_bus: b.sched_commit_desc,
            logup_item_bus: b.sched_logup_item,
            logup_msg_bus: b.sched_logup_msg,
            node_lookup_bus: b.dag_node_lookup,
            col_open_bus: b.col_open_lookup,
            child_pv_bus: b.child_pv_lookup,
            cstr_out_bus: b.dag_cstr_out,
        }),
        // 4..9: Public OpenVM primitives & WHIR folding
        Arc::new(Poseidon2Air::<F, 1> {
            subair: p2_subair,
            poseidon2_permute_bus: b.poseidon2_permute,
            poseidon2_compress_bus: b.poseidon2_compress,
        }),
        Arc::new(TranscriptAir {
            transcript_bus: b.transcript,
            poseidon2_permute_bus: b.poseidon2_tx_permute,
            final_state_bus: None,
        }),
        Arc::new(ExpBitsLenAir::new(b.exp_bits_len, b.right_shift)),
        Arc::new(PowerCheckerAir::<2, 32> {
            pow_bus: b.pow,
            range_bus: b.range,
        }),
        Arc::new(RangeCheckerAir::<8> { bus: b.range }),
        Arc::new(ZkWhirFoldingAir {
            alpha_bus: b.whir_alpha,
            folding_bus: b.whir_folding,
            k: k_whir,
        }),
        // 10..24: ZK-SWIRL verifier AIRs
        Arc::new(SaltedMerkleVerifyAir {
            poseidon2_compress_bus: b.poseidon2_compress,
            poseidon2_salt_compress_bus: b.poseidon2_salt_compress,
            merkle_verify_bus: b.salted_merkle,
            commitments_bus: b.salted_commitments,
            right_shift_bus: b.right_shift,
            k: k_whir,
        }),
        Arc::new(LeafSpongeAir {
            poseidon2_permute_bus: b.poseidon2_permute,
            merkle_verify_bus: b.salted_merkle,
            mu_batch_bus: b.leaf_mu_batch,
            opened_ef_bus: b.opened_ef,
        }),
        Arc::new(CommittedLogUpGroupAir {
            input_bus: b.logup_in,
            fraction_bus: b.logup_fr,
            output_bus: b.logup_out,
        }),
        Arc::new(ZkLogUpMsgEvalAir {
            challenges_bus: b.logup_challenges,
            item_sched_bus: b.sched_logup_item,
            msg_sched_bus: b.sched_logup_msg,
            node_lookup_bus: b.dag_node_lookup,
            logup_in_bus: b.logup_in,
        }),
        Arc::new(ZkAirClaimFoldAir {
            air_meta_bus: b.sched_air_meta,
            cstr_out_bus: b.dag_cstr_out,
            logup_out_bus: b.logup_out,
            eq_bus: b.eq_poly_result,
            col_open_bus: b.col_open_lookup,
            pow_bus: b.pow,
            f_at_r_bus: b.zc_f_at_r,
        }),
        Arc::new(LibraZeroCheckAir {
            transcript_bus: b.transcript,
            challenge_bus: b.challenge_vec,
            end_bus: b.libra_end,
        }),
        Arc::new(StackingMaskedSumcheckAir {
            transcript_bus: b.transcript,
            challenge_bus: b.challenge_vec,
            end_bus: b.stacking_end,
        }),
        Arc::new(EqWrapBaseAir {
            challenge_bus: b.challenge_vec,
            delta_bus: b.eq_wrap_delta,
        }),
        Arc::new(EqPolyAir {
            challenge_bus: b.challenge_vec,
            pow_bus: b.pow,
            result_bus: b.eq_poly_result,
            lookup_bus: b.eq_poly_lookup,
        }),
        Arc::new(ZkStackingQAir {
            slice_sched_bus: b.sched_slice,
            eq_lookup_bus: b.eq_poly_lookup,
            wrap_delta_bus: b.eq_wrap_delta,
            transcript_bus: b.transcript,
            output_bus: b.stacking_q_out,
        }),
        Arc::new(BlindedCoeffTableAir {
            lookup_bus: b.blinded_lookup,
            raw_transcript_bus: b.transcript,
            transcript_bus: b.blinded_tx,
        }),
        Arc::new(BaseCaseCovectorAir {
            start_bus: b.covector_start,
            term_bus: b.base_target_term,
        }),
        Arc::new(BaseCaseTargetAir {
            coeff_lookup_bus: b.blinded_lookup,
            term_bus: b.base_target_term,
            result_bus: b.base_target_result,
        }),
        Arc::new(BaseCaseSpotCheckAir {
            coeff_lookup_bus: b.blinded_lookup,
            result_bus: b.base_spot_result,
        }),
        Arc::new(ZkWhirSumcheckAir {
            transcript_bus: b.transcript,
            pow_bus: b.pow,
            exp_bits_len_bus: b.exp_bits_len,
            right_shift_bus: b.right_shift,
            alpha_bus: b.whir_alpha,
            challenge_bus: b.challenge_vec,
            alpha_stream_bus: b.whir_alpha_stream,
            end_bus: b.whir_sc_end,
            k_whir,
        }),
        // 25..26: Cross-phase conductor AIRs
        Arc::new(ZkHeaderAndOpeningsAir {
            child_enable_bus: b.child_enable,
            header_bus: b.sched_header,
            air_meta_bus: b.sched_air_meta,
            child_key_bus: b.child_key,
            transcript_bus: b.transcript,
            pow_bus: b.pow,
            exp_bits_len_bus: b.exp_bits_len,
            right_shift_bus: b.right_shift,
            child_pv_bus: b.child_pv_lookup,
            logup_challenges_bus: b.logup_challenges,
            challenge_vec_bus: b.challenge_vec,
            col_open_bus: b.col_open_lookup,
            logup_fr_bus: b.logup_fr,
            zc_f_at_r_bus: b.zc_f_at_r,
            libra_end_bus: b.libra_end,
            stacking_end_bus: b.stacking_end,
            stacking_q_out_bus: b.stacking_q_out,
            phase3_to_4_bus: b.phase3_to_4,
        }),
        Arc::new(ZkWhirDriverAir {
            child_enable_bus: b.child_enable,
            header_bus: b.sched_header,
            commit_desc_bus: b.sched_commit_desc,
            phase3_to_4_bus: b.phase3_to_4,
            transcript_bus: b.transcript,
            pow_bus: b.pow,
            right_shift_bus: b.right_shift,
            exp_bits_len_bus: b.exp_bits_len,
            salted_commitments_bus: b.salted_commitments,
            leaf_mu_batch_bus: b.leaf_mu_batch,
            opened_ef_bus: b.opened_ef,
            whir_folding_bus: b.whir_folding,
            whir_alpha_stream_bus: b.whir_alpha_stream,
            whir_sc_end_bus: b.whir_sc_end,
            challenge_vec_bus: b.challenge_vec,
            eq_poly_result_bus: b.eq_poly_result,
            blinded_tx_bus: b.blinded_tx,
            covector_start_bus: b.covector_start,
            base_target_term_bus: b.base_target_term,
            base_target_result_bus: b.base_target_result,
            base_spot_result_bus: b.base_spot_result,
            k_whir,
        }),
        // 27..31: vlean statement-transition AIRs (`OpenWeaken` & `Rearrange`)
        Arc::new(ZBranchAir {
            poseidon2_compress_bus: b.poseidon2_compress,
            pair_bus: b.weaken_pair,
        }),
        Arc::new(ZEntryAir {
            poseidon2_compress_bus: b.poseidon2_compress,
            pair_bus: b.weaken_pair,
            axiom_sets,
        }),
        Arc::new(ZCopyAir {
            pair_bus: b.weaken_pair,
        }),
        Arc::new(ZItemAir {
            poseidon2_compress_bus: b.poseidon2_compress,
            rearrange_bus: b.rearrange,
            path_bus: b.z_path,
            item_bus: b.z_item,
            range_bus: b.range,
        }),
        Arc::new(ZPathAir {
            poseidon2_compress_bus: b.poseidon2_compress,
            path_bus: b.z_path,
            range_bus: b.range,
        }),
        // 32..33: Dedicated domain-separated Poseidon2 AIRs (`P_tx` for transcript, `P_salt` for leaf salting)
        Arc::new(Poseidon2Air::<F, 1> {
            subair: p2_tx_subair,
            poseidon2_permute_bus: b.poseidon2_tx_permute,
            poseidon2_compress_bus: b.poseidon2_tx_compress,
        }),
        Arc::new(Poseidon2Air::<F, 1> {
            subair: p2_salt_subair,
            poseidon2_permute_bus: b.poseidon2_salt_permute,
            poseidon2_compress_bus: b.poseidon2_salt_compress,
        }),
    ];
    debug_assert_eq!(airs.len(), NUM_Z_REC_AIRS);
    airs
}

/// Default final polynomial log-length for the 34-AIR production recursive profile (`2^8 = 256`).
pub const DEFAULT_Z_REC_LOG_FINAL: usize = 8;

/// Default 2-child fixed-point log heights for the 34-AIR production recursive profile (`vlean-z0-2`).
pub const DEFAULT_Z_REC_LOG_HEIGHTS: [usize; NUM_Z_REC_AIRS] = [
    0,  // 0: ZKeyAir (1 -> padded 128)
    0,  // 1: ZStatementAir (1)
    0,  // 2: UnsetPvsAir (1)
    16, // 3: CachedScheduleDagAir (65,536 — 34-AIR schedule > 32,768)
    17, // 4: Poseidon2Air<F, 1> P_std (131,072)
    14, // 5: TranscriptAir P_tx (16,384 — ~8,064 rows for 2x Z)
    15, // 6: ExpBitsLenAir (32,768)
    5,  // 7: PowerCheckerAir<2, 32> (32)
    8,  // 8: RangeCheckerAir<8> (256)
    13, // 9: ZkWhirFoldingAir (8,192)
    16, // 10: SaltedMerkleVerifyAir (65,536 — 45,164 rows for 2x Z)
    17, // 11: LeafSpongeAir (131,072)
    12, // 12: CommittedLogUpGroupAir (4,096)
    13, // 13: ZkLogUpMsgEvalAir (8,192)
    14, // 14: ZkAirClaimFoldAir (16,384 — 8,756+ rows for 2x Z)
    6,  // 15: LibraZeroCheckAir (64)
    6,  // 16: StackingMaskedSumcheckAir (64)
    10, // 17: EqWrapBaseAir (1,024)
    16, // 18: EqPolyAir (65,536 — holds eq_r + eq_hi + eq_lo + prefix + eq_suffix for 2 children)
    13, // 19: ZkStackingQAir (8,192)
    12, // 20: BlindedCoeffTableAir (4,096)
    17, // 21: BaseCaseCovectorAir (131,072)
    17, // 22: BaseCaseTargetAir (131,072)
    16, // 23: BaseCaseSpotCheckAir (65,536)
    5,  // 24: ZkWhirSumcheckAir (32)
    14, // 25: ZkHeaderAndOpeningsAir (16,384)
    14, // 26: ZkWhirDriverAir (16,384 — 15,690 rows for 2x Z)
    6,  // 27: ZBranchAir (64)
    6,  // 28: ZEntryAir (64)
    6,  // 29: ZCopyAir (64)
    8,  // 30: ZItemAir (256 — 129 rows for 64 assumptions + EMPTY)
    12, // 31: ZPathAir (4,096 — 2,112 rows for 64 openings at depth 32 + done rows)
    13, // 32: Poseidon2Air<F, 1> P_tx (8,192 — ~7,934 perms for 2x Z)
    11, // 33: Poseidon2Air<F, 1> P_salt (2,048 — 1,548 salt compressions for 2x Z)
];

/// Paired `(Z1, Z)` keys plus exact fixed-point witness and pinned 48-limb release vector.
pub struct ZFrameKeys {
    pub pk_z1: ZkProvingKey,
    pub vk_z1: ZkVerifyingKey,
    pub cached_z1: RowMajorMatrix<F>,
    pub pk_z: ZkProvingKey,
    pub vk_z: ZkVerifyingKey,
    pub cached_z: RowMajorMatrix<F>,
    pub axiom_sets: [Digest; 1 << AXIOMS],
    pub log_heights: [usize; NUM_Z_REC_AIRS],
    /// Ordered 48-limb key vector `[z0_vk, z0_pre, z1_vk, z1_pre, z_vk, z_pre]`.
    pub release_pvs: [F; Z_KEY_PV_LEN],
    /// Ordered 48-limb key vector for `Z1`: `[z0_vk, z0_pre, 0..0]`.
    pub z1_pvs: [F; Z_KEY_PV_LEN],
}

/// Validate that a child VK satisfies all profile invariants supported by the recursive verifier.
pub fn validate_supported_child_vk(vk: &ZkVerifyingKey, expected_k_whir: usize) -> Result<()> {
    vk.validate()?;
    let p = &vk.params;
    ensure!(
        p.s_deg() == S_DEG,
        "unsupported child ZeroCheck degree {} (expected {S_DEG})",
        p.s_deg()
    );
    ensure!(
        p.k_whir == expected_k_whir,
        "child k_whir {} != recursive k_whir {expected_k_whir}",
        p.k_whir
    );
    let num_rounds = p.num_whir_rounds();
    ensure!(
        num_rounds <= MAX_WHIR_ROUNDS_ENCODED,
        "child num_whir_rounds {num_rounds} exceeds {MAX_WHIR_ROUNDS_ENCODED}"
    );
    let total_masks = p.sumcheck_mask_lens().len() + (num_rounds - 1);
    ensure!(
        total_masks <= MAX_MASKS_OH,
        "child total_masks {total_masks} exceeds {MAX_MASKS_OH}"
    );
    ensure!(
        vk.airs.len() >= 2 && vk.airs[1].num_public_values == 16,
        "child AIR 1 must expose 16 statement public values"
    );
    Ok(())
}

impl ZFrameKeys {
    /// Generate paired `(Z1, Z)` keys from `z0_vk` and standard axioms, enforcing ALL exact
    /// fixed-point invariants:
    /// 1. `frame(Z1) == frame(Z)` (entire validated VK equal with ONLY `pre_commit` normalized)
    /// 2. `E(frame(Z1), 0) == E(frame(Z), 0)` (byte-for-byte identical cached AIR 3 matrix)
    /// 3. `bincode::serialize(&vk(Z)) == bincode::serialize(&vk(Z_rebuilt))` (exact full Z VK bytes)
    /// 4. Distinct `(vk_digest, pre_commit)` across `Z0`, `Z1`, and `Z`.
    pub fn generate(
        z0_vk: &ZkVerifyingKey,
        axioms: &[Digest; AXIOMS],
        log_heights: &[usize; NUM_Z_REC_AIRS],
        log_final: usize,
    ) -> Result<Self> {
        let k_whir = z0_vk.params.k_whir;
        validate_supported_child_vk(z0_vk, k_whir)?;
        for (i, &lh) in log_heights.iter().enumerate() {
            ensure!(lh <= 26, "AIR {i} log_height {lh} out of range 0..=26");
        }
        let axiom_sets = compute_axiom_sets(axioms)?;
        let dag_log_h = log_heights[SCHEDULE_DAG_AIR_IDX];

        let build_layer = |child_vk: &ZkVerifyingKey,
                           layer_is_z1: bool|
         -> Result<(ZkProvingKey, ZkVerifyingKey, RowMajorMatrix<F>)> {
            let cached = encode_schedule(child_vk, layer_is_z1, dag_log_h)?;
            let circuit = Circuit {
                airs: build_z_rec_airs(k_whir, axiom_sets),
                log_heights: log_heights.to_vec(),
                cached: vec![(SCHEDULE_DAG_AIR_IDX, cached.clone())],
            };
            let (pk, vk) = ZkSwirlEngine::keygen_with_log_final(&circuit, log_final)?;
            Ok((pk, vk, cached))
        };

        // 1. Z1 (verifies Z0, layer_is_z1 = 1)
        let (pk_z1, vk_z1, cached_z1) = build_layer(z0_vk, true)?;
        validate_supported_child_vk(&vk_z1, k_whir)?;
        // 2. Z (verifies Z1 or Z, layer_is_z1 = 0)
        let (pk_z, vk_z, cached_z) = build_layer(&vk_z1, false)?;
        validate_supported_child_vk(&vk_z, k_whir)?;
        // 3. Z_rebuilt (verifies Z, layer_is_z1 = 0)
        let (_, vk_z_rebuilt, cached_z_rebuilt) = build_layer(&vk_z, false)?;

        // Invariant 1: full validated VK identical once ONLY pre_commit is normalized!
        ensure!(
            frame_without_pre_commit(&vk_z1) == frame_without_pre_commit(&vk_z),
            "fixed-point violation: frame(Z1) != frame(Z)"
        );
        // Invariant 2: exact child schedule encoding at bit 0 identical!
        ensure!(
            cached_z.values == cached_z_rebuilt.values,
            "fixed-point violation: E(frame(Z1), 0) != E(frame(Z), 0)"
        );
        // Invariant 3: exact full serialized Z VK bytes identical (including pre_commit & digest)!
        let z_bytes = bincode::serialize(&vk_z)?;
        let rebuilt_bytes = bincode::serialize(&vk_z_rebuilt)?;
        ensure!(
            z_bytes == rebuilt_bytes,
            "fixed-point violation: serialized vk(Z) != vk(Z_rebuilt)"
        );
        ensure!(
            vk_z.compute_digest() == vk_z_rebuilt.compute_digest(),
            "fixed-point violation: digest(Z) != digest(Z_rebuilt)"
        );

        // Invariant 4: distinct (vk_digest, pre_commit) across all 3 layers!
        let release_pvs = release_key_pvs(z0_vk, &vk_z1, &vk_z)?;
        ensure!(
            release_pvs[0..8] != release_pvs[16..24]
                && release_pvs[16..24] != release_pvs[32..40]
                && release_pvs[0..8] != release_pvs[32..40],
            "vk digest collision"
        );
        ensure!(
            release_pvs[8..16] != release_pvs[24..32]
                && release_pvs[24..32] != release_pvs[40..48]
                && release_pvs[8..16] != release_pvs[40..48],
            "pre_commit collision"
        );

        let mut z1_pvs = [F::ZERO; Z_KEY_PV_LEN];
        z1_pvs[0..16].copy_from_slice(&release_pvs[0..16]);

        Ok(Self {
            pk_z1,
            vk_z1,
            cached_z1,
            pk_z,
            vk_z,
            cached_z,
            axiom_sets,
            log_heights: *log_heights,
            release_pvs,
            z1_pvs,
        })
    }
}

/// Complete deterministic preflight trace bundle for one verified `vlean-z0-2` child proof.
pub struct ChildPreflightWitness {
    pub proof_idx: usize,
    pub vk_digest: Digest,
    pub pre_commit: Digest,
    pub before_root: Digest,
    pub after_root: Digest,
    pub public_values: Vec<Vec<F>>,
    pub transcript: RecordedTranscript,
    pub merkle_openings: Vec<SaltedMerkleOpeningWitness>,
    pub leaf_sponges: Vec<LeafSpongeWitness>,
    pub fold_queries: Vec<WhirFoldQueryWitness>,
    pub exp_requests: Vec<(F, F, usize, usize, u32)>,
    pub pow_logs: Vec<usize>,
    pub logup_groups: Vec<AirLogUpWitness>,
    pub logup_msgs: Vec<LogUpMsgEvalWitness>,
    pub air_claim_fold: ProofClaimFoldWitness,
    pub libra_zc: LibraZeroCheckWitness,
    pub stacking_sc: StackingSumcheckWitness,
    pub eq_wrap: ProofEqWrapWitness,
    pub eq_polys: Vec<EqPolyWitness>,
    pub stacking_q: ProofStackingQWitness,
    pub blinded_polys: ProofBlindedPolys,
    pub base_target_mu_g: EF,
    pub base_target_gamma_fin: EF,
    pub base_target_joint_target: EF,
    pub blinded_full_polys: Vec<Vec<EF>>,
    pub spot_checks: Vec<SpotCheckWitness>,
    pub whir_sumchecks: Vec<WhirSumcheckRoundWitness>,
    pub header_openings: ProofHeaderOpeningsWitness,
    pub whir_driver: ProofWhirDriverWitness,
    pub column_openings: Vec<(Vec<EF>, Vec<EF>, Vec<EF>)>,
    pub extra_node_lookups: Vec<Vec<usize>>,
    pub p2_compress_inputs: Vec<[F; POSEIDON2_WIDTH]>,
    pub p2_salt_compress_inputs: Vec<[F; POSEIDON2_WIDTH]>,
}

/// Run full deterministic preflight over a verified `vlean-z0-2` child proof, recording every
/// transcript event, opening, folding query, bus multiplicity, and AIR witness matching `verify_decoded`.
pub fn preflight_child_proof(
    proof_idx: usize,
    vk: &ZkVerifyingKey,
    layer_is_z1: bool,
    public_values: &[Vec<F>],
    proof_bytes: &[u8],
) -> Result<ChildPreflightWitness> {
    validate_supported_child_vk(vk, vk.params.k_whir)?;
    let proof = verify_and_decode(vk, public_values, proof_bytes)?;
    let p = &vk.params;
    let hasher = Poseidon2MerkleHasher::new();
    let mut tx = DuplexTranscript::new();
    let mut rec = RecordedTranscript::default();

    let obs = |tx: &mut DuplexTranscript, rec: &mut RecordedTranscript, v: F| {
        tx.observe(v);
        rec.observe(v);
    };
    let obs_slice = |tx: &mut DuplexTranscript, rec: &mut RecordedTranscript, vs: &[F]| {
        for &v in vs {
            tx.observe(v);
            rec.observe(v);
        }
    };
    let obs_ext = |tx: &mut DuplexTranscript, rec: &mut RecordedTranscript, e: EF| {
        tx.observe_ext(e);
        rec.observe_ext(e);
    };
    let smp = |tx: &mut DuplexTranscript, rec: &mut RecordedTranscript| -> F {
        let v = tx.sample();
        rec.sample(v);
        v
    };
    let smp_ext = |tx: &mut DuplexTranscript, rec: &mut RecordedTranscript| -> EF {
        let e = tx.sample_ext();
        rec.sample_ext(e);
        e
    };

    let mut exp_requests: Vec<(F, F, usize, usize, u32)> = Vec::new();
    let mut pow_logs: Vec<usize> = Vec::new();
    let check_pow = |tx: &mut DuplexTranscript,
                     rec: &mut RecordedTranscript,
                     exps: &mut Vec<(F, F, usize, usize, u32)>,
                     pows: &mut Vec<usize>,
                     bits: usize,
                     witness: F|
     -> Result<(F, F)> {
        if bits == 0 {
            ensure!(witness == F::ZERO, "non-zero witness at pow_bits=0");
            return Ok((F::ZERO, F::ZERO));
        }
        obs(tx, rec, witness);
        let sample = smp(tx, rec);
        let raw = sample.as_canonical_u32();
        ensure!((raw & ((1u32 << bits) - 1)) == 0, "invalid PoW sample");
        exps.push((F::ONE, sample, 0, bits, 1));
        pows.push(bits);
        Ok((witness, sample))
    };

    // Build exact hdr_p matching encode_schedule row 0
    let num_rounds = p.num_whir_rounds();
    let total_masks = p.sumcheck_mask_lens().len() + (num_rounds - 1);
    let pub_pv_limbs = vk.public_pv_limb_count();
    let pub_pad_len = public_stmt_trailer_pad(pub_pv_limbs);
    let mut hdr_p = [F::ZERO; SCHEDULE_HEADER_LEN];
    hdr_p[0] = F::from_bool(layer_is_z1);
    hdr_p[1] = F::from_usize(p.n_max);
    hdr_p[2] = F::from_usize(p.m_stack);
    hdr_p[3] = F::from_usize(p.log_final);
    hdr_p[4] = F::from_usize(p.k_whir);
    hdr_p[5] = F::from_usize(p.log_blowup);
    hdr_p[6] = F::from_usize(num_rounds);
    hdr_p[7] = F::from_usize(vk.airs.len());
    hdr_p[8] = F::from_usize(p.mask_queries);
    hdr_p[9] = F::from_usize(p.log_mask_domain);
    hdr_p[10] = F::from_usize(p.logup_pow_bits);
    hdr_p[11] = F::from_usize(p.mu_pow_bits);
    hdr_p[12] = F::from_usize(p.folding_pow_bits);
    hdr_p[13] = F::from_usize(p.query_pow_bits);
    hdr_p[14] = F::from_usize(p.base_pow_bits);
    hdr_p[15] = F::from_usize(vk.main_layout.width);
    hdr_p[16] = F::from_usize(vk.pre_layout.width);
    hdr_p[17] = F::from_usize(vk.fr_layout.width);
    for r in 0..num_rounds {
        hdr_p[18 + r] = F::from_usize(p.round_queries[r]);
    }
    hdr_p[22] = F::from_usize(total_masks);
    hdr_p[23] = F::from_usize(pub_pv_limbs);
    hdr_p[24] = F::from_usize(pub_pad_len);

    // 0. Bind full public statement (vk_digest, pre_commit, sorted per-AIR heights + PVs,
    // aligned trailer), then wire transcript_salt, then common_main_commit.
    let vk_digest = vk.compute_digest();
    let pre_commit = vk.pre_commit_digest()?;
    let mut before_root = [F::ZERO; DIGEST_SIZE];
    let mut after_root = [F::ZERO; DIGEST_SIZE];
    before_root.copy_from_slice(&public_values[1][0..DIGEST_SIZE]);
    after_root.copy_from_slice(&public_values[1][DIGEST_SIZE..2 * DIGEST_SIZE]);

    obs_slice(&mut tx, &mut rec, &vk_digest);
    obs_slice(&mut tx, &mut rec, &pre_commit);

    for &i in &vk.sorted_order {
        obs(&mut tx, &mut rec, F::from_usize(vk.airs[i].log_height));
        for &pv in &public_values[i] {
            obs(&mut tx, &mut rec, pv);
        }
    }
    obs(&mut tx, &mut rec, F::from_u32(DOM_STMT));
    obs(&mut tx, &mut rec, F::from_usize(pub_pv_limbs));
    for _ in 0..pub_pad_len {
        obs(&mut tx, &mut rec, F::ZERO);
    }
    obs_slice(&mut tx, &mut rec, &proof.transcript_salt);
    obs_slice(&mut tx, &mut rec, &proof.common_main_commit);

    // 1. Committed LogUp challenges
    let (logup_pow_witness, logup_pow_sample) = check_pow(
        &mut tx,
        &mut rec,
        &mut exp_requests,
        &mut pow_logs,
        p.logup_pow_bits,
        proof.logup_pow_witness,
    )?;
    let alpha = smp_ext(&mut tx, &mut rec);
    let beta = smp_ext(&mut tx, &mut rec);
    let max_msg_len = vk
        .airs
        .iter()
        .flat_map(|a| a.interactions.iter().map(|it| it.message.len()))
        .max()
        .unwrap_or(0);
    let beta_pows: Vec<EF> = beta.powers().take(max_msg_len + 2).collect();

    obs_slice(&mut tx, &mut rec, &proof.fraction_commit);
    obs_slice(&mut tx, &mut rec, &proof.sumcheck_masks_commit);

    // 2. Libra ZeroCheck
    let n_max = p.n_max;
    let s_deg = p.s_deg();
    let xi: Vec<EF> = (0..n_max).map(|_| smp_ext(&mut tx, &mut rec)).collect();
    let gamma_cstr = smp_ext(&mut tx, &mut rec);
    let gamma_rg = smp_ext(&mut tx, &mut rec);
    let lambda_logup = smp_ext(&mut tx, &mut rec);
    let mu_air = smp_ext(&mut tx, &mut rec);

    obs_ext(&mut tx, &mut rec, proof.zerocheck_libra_g);
    let lambda_g = smp_ext(&mut tx, &mut rec);
    ensure!(lambda_g != EF::ZERO, "degenerate lambda_g");

    let libra_tidx_start = rec.ops.len();
    let inv_fact = precompute_inv_fact(s_deg);
    let mut cur_sum = lambda_g * proof.zerocheck_libra_g;
    let mut rs = Vec::with_capacity(n_max);
    let mut round_evals = Vec::with_capacity(n_max);
    for round in 0..n_max {
        ensure!(
            proof.zerocheck_polys[round].len() == S_DEG,
            "zerocheck round {round} len != {S_DEG}"
        );
        let mut ev = [EF::ZERO; S_DEG];
        ev.copy_from_slice(&proof.zerocheck_polys[round]);
        for &e in &ev {
            obs_ext(&mut tx, &mut rec, e);
        }
        let r_j = smp_ext(&mut tx, &mut rec);
        rs.push(r_j);
        round_evals.push(ev);
        let s0 = cur_sum - ev[0];
        let mut all = [EF::ZERO; S_DEG + 1];
        all[0] = s0;
        all[1..].copy_from_slice(&ev);
        cur_sum = interpolate_at_0_to_d(&all, r_j, &inv_fact);
    }

    for (m, pr, fr) in &proof.column_openings {
        for &v in m.iter().chain(pr.iter()).chain(fr.iter()) {
            obs_ext(&mut tx, &mut rec, v);
        }
    }

    let two_inv = F::TWO.inverse();
    let basis = [
        EF::from_basis_coefficients_slice(&[F::ONE, F::ZERO, F::ZERO, F::ZERO]).unwrap(),
        EF::from_basis_coefficients_slice(&[F::ZERO, F::ONE, F::ZERO, F::ZERO]).unwrap(),
        EF::from_basis_coefficients_slice(&[F::ZERO, F::ZERO, F::ONE, F::ZERO]).unwrap(),
        EF::from_basis_coefficients_slice(&[F::ZERO, F::ZERO, F::ZERO, F::ONE]).unwrap(),
    ];
    let max_cstrs = vk
        .airs
        .iter()
        .map(|a| a.constraints.len())
        .max()
        .unwrap_or(0);
    let max_groups = vk
        .airs
        .iter()
        .map(|a| a.logup_groups.len())
        .max()
        .unwrap_or(0);
    let gamma_cstr_pows: Vec<EF> = gamma_cstr.powers().take(max_cstrs + 1).collect();
    let gamma_rg_pows: Vec<EF> = gamma_rg.powers().take(max_groups + 1).collect();
    let mu_air_pows: Vec<EF> = mu_air.powers().take(vk.airs.len()).collect();

    let mut eq_polys: Vec<EqPolyWitness> = Vec::new();
    let mut logup_groups: Vec<AirLogUpWitness> = Vec::new();
    let mut logup_msgs: Vec<LogUpMsgEvalWitness> = Vec::new();
    let mut air_fold_entries: Vec<AirClaimFoldEntry> = Vec::new();
    let mut header_airs: Vec<HeaderAirWitness> = Vec::with_capacity(vk.airs.len());
    let mut extra_node_lookups: Vec<Vec<usize>> = Vec::with_capacity(vk.airs.len());

    // Exact ChallengeVecLookupBus read counters for VEC_XI, VEC_R, VEC_U, VEC_WHIR_ALPHA
    let mut xi_lookups = vec![0usize; n_max];
    let mut r_lookups = vec![0usize; n_max];
    let mut u_lookups = vec![0usize; p.m_stack];
    let mut alpha_vec_lookups = vec![0usize; num_rounds * p.k_whir];

    let mut f_at_r = EF::ZERO;

    for (sidx, &air_idx) in vk.sorted_order.iter().enumerate() {
        let a = &vk.airs[air_idx];
        let n_a = a.log_height;
        let cached_len = a.total_cached_width();
        let num_cached_parts = a.cached_widths.len();
        let (ref mo, ref po, ref fro) = proof.column_openings[sidx];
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
            &public_values[air_idx],
            cached_len,
            num_cached_parts,
            &pc,
            &pn,
            &mc,
            &mn,
            &mut nvals,
        );

        // Count exact ColumnOpeningLookupBus and ChildPvLookupBus reads made by AIR 3 + AIR 14
        let mut mo_lookups = vec![0usize; mo.len()];
        let mut po_lookups = vec![0usize; po.len()];
        let mut pv_lookups = vec![0usize; public_values[air_idx].len()];
        let add_open = |kind: usize,
                        col: usize,
                        is_next: bool,
                        need_rot: bool,
                        mo_l: &mut [usize],
                        po_l: &mut [usize]| {
            let idx = if need_rot {
                2 * col + usize::from(is_next)
            } else {
                col
            };
            if kind == OPEN_KIND_MAIN {
                mo_l[idx] += 1;
            } else {
                po_l[idx] += 1;
            }
        };
        for &node in &a.nodes {
            match node {
                vlean_zk_verify::air::DagNode::Main { part, is_next, col } => {
                    let kind = if part < num_cached_parts {
                        OPEN_KIND_PRE
                    } else {
                        OPEN_KIND_MAIN
                    };
                    add_open(
                        kind,
                        col,
                        is_next,
                        a.need_rot,
                        &mut mo_lookups,
                        &mut po_lookups,
                    );
                }
                vlean_zk_verify::air::DagNode::First => {
                    add_open(
                        OPEN_KIND_PRE,
                        cached_len + 1,
                        false,
                        a.need_rot,
                        &mut mo_lookups,
                        &mut po_lookups,
                    );
                }
                vlean_zk_verify::air::DagNode::Last => {
                    add_open(
                        OPEN_KIND_PRE,
                        cached_len + 2,
                        false,
                        a.need_rot,
                        &mut mo_lookups,
                        &mut po_lookups,
                    );
                }
                vlean_zk_verify::air::DagNode::Trans => {
                    add_open(
                        OPEN_KIND_PRE,
                        cached_len,
                        false,
                        a.need_rot,
                        &mut mo_lookups,
                        &mut po_lookups,
                    );
                    add_open(
                        OPEN_KIND_PRE,
                        cached_len + 2,
                        false,
                        a.need_rot,
                        &mut mo_lookups,
                        &mut po_lookups,
                    );
                }
                vlean_zk_verify::air::DagNode::Public(idx) => {
                    pv_lookups[idx] += 1;
                }
                _ => {}
            }
        }
        // AIR 14 (`ZkAirClaimFoldAir`) looks up `sel_r = (PRE, cached_len, is_next = false)` once!
        add_open(
            OPEN_KIND_PRE,
            cached_len,
            false,
            a.need_rot,
            &mut mo_lookups,
            &mut po_lookups,
        );
        // AIR 0 (`ZKeyAir`) reads child AIR 0's 48 PVs when `!layer_is_z1`!
        if !layer_is_z1 && air_idx == 0 {
            for l in &mut pv_lookups {
                *l += 1;
            }
        }
        // AIR 1 (`ZStatementAir`) reads child AIR 1's 16 PVs!
        if air_idx == 1 {
            for l in &mut pv_lookups {
                *l += 1;
            }
        }

        // AIR 14 (`ZkAirClaimFoldAir`) looks up 2^{n_max - n_a} on PowerCheckerBus!
        pow_logs.push(n_max - n_a);

        let sel_r = pc[cached_len];
        let (eq_r, rot_unused) = eval_eq_rot_cube(&xi[..n_a], &rs[..n_a]);
        for j in 0..n_a {
            xi_lookups[j] += 1;
            r_lookups[j] += 1;
        }
        eq_polys.push(EqPolyWitness {
            proof_idx,
            tag: EQ_TAG_ZEROCHECK,
            eval_id: sidx,
            is_mobius: false,
            u_vec_id: VEC_XI,
            r_vec_id: VEC_R,
            u_offset: 0,
            r_is_bits: false,
            lookup_mult: None,
            u: xi[..n_a].to_vec(),
            r: rs[..n_a].to_vec(),
        });

        let cstr_vals: Vec<EF> = a.constraints.iter().map(|&cid| nvals[cid]).collect();
        let c_sum: EF = cstr_vals
            .iter()
            .enumerate()
            .fold(EF::ZERO, |acc, (ci, &v)| acc + gamma_cstr_pows[ci] * v);

        let mut air_extra_nodes = vec![0usize; a.nodes.len()];
        let mut grp_entries = Vec::with_capacity(a.logup_groups.len());
        let mut rg_sum = EF::ZERO;
        let mut fr_sum = EF::ZERO;
        for (gi, grp) in a.logup_groups.iter().enumerate() {
            let fr_r = fro[4 * gi] * basis[0]
                + fro[4 * gi + 1] * basis[1]
                + fro[4 * gi + 2] * basis[2]
                + fro[4 * gi + 3] * basis[3];
            fr_sum += fr_r;
            let rg = eval_group_rg(grp, &a.interactions, &nvals, fr_r, alpha, &beta_pows);
            rg_sum += gamma_rg_pows[gi] * rg;

            let mut items = Vec::with_capacity(grp.interaction_indices.len());
            let gl = grp.interaction_indices.len();
            for (pos, &ii) in grp.interaction_indices.iter().enumerate() {
                let it = &a.interactions[ii];
                let (d, nu) = eval_interaction_denom_num(it, &nvals, alpha, &beta_pows);
                items.push((d, nu));
                air_extra_nodes[it.count] += 1;
                for &m in &it.message {
                    air_extra_nodes[m] += 1;
                }
                logup_msgs.push(LogUpMsgEvalWitness {
                    proof_idx,
                    sidx,
                    air_idx,
                    group_idx: gi,
                    pos_in_group: pos,
                    bus_id: it.bus,
                    count_node_idx: it.count,
                    is_last_in_group: pos + 1 == gl,
                    alpha,
                    beta,
                    msg_nodes: it.message.iter().map(|&m| (m, nvals[m])).collect(),
                    nu,
                });
            }
            grp_entries.push((fr_r, items));
        }
        extra_node_lookups.push(air_extra_nodes);
        logup_groups.push(AirLogUpWitness {
            proof_idx,
            air_idx,
            gamma_rg,
            groups: grp_entries,
        });

        let cstr_shift = gamma_cstr_pows[a.constraints.len()];
        let val = mu_air_pows[sidx] * eq_r * sel_r * (c_sum + cstr_shift * rg_sum)
            + lambda_logup * sel_r * fr_sum;
        f_at_r += val * two_inv.exp_u64((n_max - n_a) as u64);

        air_fold_entries.push(AirClaimFoldEntry {
            sidx,
            air_idx,
            log_h: n_a,
            h_eff: a.effective_live_height,
            need_rot: a.need_rot,
            num_pvs: a.num_public_values,
            common_w: a.common_width,
            cached_w: cached_len,
            pre_w: a.pre_width(),
            num_groups: a.logup_groups.len(),
            num_nodes: a.nodes.len(),
            num_interactions: a.interactions.len(),
            cstr_vals,
            rg_sum,
            fr_sum,
            eq_r,
            rot_r_unused: rot_unused,
            sel_r,
        });

        header_airs.push(HeaderAirWitness {
            sidx,
            air_idx,
            log_h: n_a,
            h_eff: a.effective_live_height,
            need_rot: a.need_rot,
            common_w: a.common_width,
            cached_w: cached_len,
            pre_w: a.pre_width(),
            num_cstrs: a.constraints.len(),
            num_groups: a.logup_groups.len(),
            num_nodes: a.nodes.len(),
            num_interactions: a.interactions.len(),
            public_values: public_values[air_idx].clone(),
            pv_lookups,
            mo: mo.clone(),
            po: po.clone(),
            fro: fro.clone(),
            mo_lookups,
            po_lookups,
        });
    }

    let g_r_target = (cur_sum - f_at_r) * lambda_g.inverse();

    // 3. Masked Stacking Reduction + W_wrap
    let lambda_stack = smp_ext(&mut tx, &mut rec);
    let gamma_wrap = smp_ext(&mut tx, &mut rec);
    let lambda_wrap = smp_ext(&mut tx, &mut rec);
    obs_ext(&mut tx, &mut rec, proof.stacking_mu_tilde);
    let eps_stack = smp_ext(&mut tx, &mut rec);
    ensure!(eps_stack != EF::ZERO, "degenerate eps_stack");

    let need_rot_sorted: Vec<bool> = vk
        .sorted_order
        .iter()
        .map(|&i| vk.airs[i].need_rot)
        .collect();
    let mut t_claims = Vec::new();
    for (sidx, (mo, _, _)) in proof.column_openings.iter().enumerate() {
        if need_rot_sorted[sidx] {
            t_claims.extend(mo.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])));
        } else {
            t_claims.extend(mo.iter().map(|&v| (v, EF::ZERO)));
        }
    }
    for (sidx, (_, po, _)) in proof.column_openings.iter().enumerate() {
        if need_rot_sorted[sidx] {
            t_claims.extend(po.as_chunks::<2>().0.iter().map(|c| (c[0], c[1])));
        } else {
            t_claims.extend(po.iter().map(|&v| (v, EF::ZERO)));
        }
    }
    for (_, _, fro) in &proof.column_openings {
        t_claims.extend(fro.iter().map(|&v| (v, EF::ZERO)));
    }
    let lam_sq_pows: Vec<EF> = (lambda_stack * lambda_stack)
        .powers()
        .take(t_claims.len())
        .collect();
    let raw_stack_target: EF = t_claims
        .iter()
        .zip(lam_sq_pows.iter())
        .map(|(&(pl, rt), &l)| (pl + rt * lambda_stack) * l)
        .sum();

    let stacking_tidx = rec.ops.len();
    let m_stack = p.m_stack;
    let mut stack_claim = eps_stack * raw_stack_target + proof.stacking_mu_tilde;
    let mut u = Vec::with_capacity(m_stack);
    for round in 0..m_stack {
        let [s1, s2] = proof.stacking_polys[round];
        obs_ext(&mut tx, &mut rec, s1);
        obs_ext(&mut tx, &mut rec, s2);
        let u_j = smp_ext(&mut tx, &mut rec);
        u.push(u_j);
        let s0 = stack_claim - s1;
        stack_claim = interpolate_quadratic_at_012(&[s0, s1, s2], u_j);
    }

    let wrap_deltas: Vec<EF> = vk
        .sorted_order
        .iter()
        .map(|&air_idx| {
            let a = &vk.airs[air_idx];
            if a.need_rot {
                let n = a.log_height;
                eval_eq_index(&u[..n], a.effective_live_height) - eval_eq_index(&u[..n], 0)
            } else {
                EF::ZERO
            }
        })
        .collect();

    let layouts = [&vk.main_layout, &vk.pre_layout, &vk.fr_layout];
    let mut slice_witnesses = Vec::new();
    let mut q_coeffs: Vec<Vec<EF>> = layouts.iter().map(|l| vec![EF::ZERO; l.width]).collect();
    let mut global_t_idx = 0usize;
    let mut wrap_idx = 0usize;
    let mut wrap_pow = gamma_wrap;

    // Deduplicated lookup tables for EqPolyLookupBus (eq_hi & eq_lo/rot_lo) and EqWrapDeltaBus!
    let mut eq_hi_counts: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut eq_lo_counts: BTreeMap<usize, usize> = BTreeMap::new();
    let mut wrap_counts: BTreeMap<(usize, usize), usize> = BTreeMap::new();

    for (c_idx, layout) in layouts.iter().enumerate() {
        for &(mat_idx, col_in_air, slice) in &layout.sorted_cols {
            let a = &vk.airs[vk.sorted_order[mat_idx]];
            let n = slice.log_height;
            let (eq_hi, eq_hi_rot_unused) = if n < m_stack {
                let b: Vec<EF> = (n..m_stack)
                    .map(|j| EF::from_bool((slice.row_idx >> j) & 1 == 1))
                    .collect();
                *eq_hi_counts.entry((n, slice.row_idx)).or_insert(0) += 1;
                eval_eq_rot_cube(&u[n..], &b)
            } else {
                (EF::ONE, EF::ZERO)
            };
            *eq_lo_counts.entry(n).or_insert(0) += 1;
            let (eq_lo, rot_lo) = eval_eq_rot_cube(&u[..n], &rs[..n]);
            let use_rot = c_idx < 2 && a.need_rot;
            let use_wrap = c_idx == 0 && a.need_rot;
            let mut w = lam_sq_pows[global_t_idx] * eq_lo;
            if use_rot {
                w += lam_sq_pows[global_t_idx] * lambda_stack * rot_lo;
            }
            let cur_widx = if use_wrap {
                *wrap_counts.entry((n, a.effective_live_height)).or_insert(0) += 1;
                w += wrap_pow * wrap_deltas[mat_idx];
                wrap_pow *= lambda_wrap;
                let wi = wrap_idx;
                wrap_idx += 1;
                wi
            } else {
                0
            };
            q_coeffs[c_idx][slice.col_idx] += eq_hi * w;
            slice_witnesses.push(StackingSliceWitness {
                commit_idx: c_idx,
                global_t_idx,
                sidx: mat_idx,
                col_in_air,
                slice_col: slice.col_idx,
                slice_row: slice.row_idx,
                slice_log_h: n,
                need_rot: a.need_rot,
                h_eff: a.effective_live_height,
                wrap_idx: cur_widx,
                eq_hi,
                eq_hi_rot_unused,
                eq_lo,
                rot_lo,
                wrap_delta: wrap_deltas[mat_idx],
            });
            global_t_idx += 1;
        }
    }

    // Populate deduplicated EqPolyWitness entries for eq_hi & eq_lo/rot_lo and EqWrapBase specs
    for ((n, slice_row), mult) in eq_hi_counts {
        let bits: Vec<EF> = (n..m_stack)
            .map(|j| EF::from_bool((slice_row >> j) & 1 == 1))
            .collect();
        pow_logs.push(n);
        for j in n..m_stack {
            u_lookups[j] += 1;
        }
        eq_polys.push(EqPolyWitness {
            proof_idx,
            tag: EQ_TAG_STACK_HI,
            eval_id: slice_row,
            is_mobius: false,
            u_vec_id: VEC_U,
            r_vec_id: 0,
            u_offset: n,
            r_is_bits: true,
            lookup_mult: Some(mult),
            u: u[n..].to_vec(),
            r: bits,
        });
    }
    for (n, mult) in eq_lo_counts {
        for j in 0..n {
            u_lookups[j] += 1;
            r_lookups[j] += 1;
        }
        eq_polys.push(EqPolyWitness {
            proof_idx,
            tag: EQ_TAG_STACK_LO_ROT,
            eval_id: n,
            is_mobius: false,
            u_vec_id: VEC_U,
            r_vec_id: VEC_R,
            u_offset: 0,
            r_is_bits: false,
            lookup_mult: Some(mult),
            u: u[..n].to_vec(),
            r: rs[..n].to_vec(),
        });
    }
    let eq_wrap_specs: Vec<(usize, usize, usize)> = wrap_counts
        .into_iter()
        .map(|((n, h_eff), mult)| {
            for j in 0..n {
                u_lookups[j] += 1;
            }
            (n, h_eff, mult)
        })
        .collect();

    let tidx_open_start = rec.ops.len();
    let mut qw_at_u = EF::ZERO;
    let mut flat_openings = Vec::new();
    for (qc, qo) in q_coeffs.iter().zip(proof.stacking_openings.iter()) {
        for (&c, &v) in qc.iter().zip(qo.iter()) {
            obs_ext(&mut tx, &mut rec, v);
            qw_at_u += c * v;
            flat_openings.push(v);
        }
    }
    let h_u_target = stack_claim - eps_stack * qw_at_u;

    // 4. HVZK-WHIR + BaseCaseZkProof
    let wp = &proof.whir_proof;
    let (mu_pow_witness, mu_pow_sample) = check_pow(
        &mut tx,
        &mut rec,
        &mut exp_requests,
        &mut pow_logs,
        p.mu_pow_bits,
        wp.mu_pow_witness,
    )?;
    let mu = smp_ext(&mut tx, &mut rec);
    let tidx_whir_start = rec.ops.len();
    let widths = [
        vk.main_layout.width,
        vk.pre_layout.width,
        vk.fr_layout.width,
    ];
    let total_width: usize = widths.iter().sum();
    let mu_pows: Vec<EF> = mu.powers().take(total_width).collect();
    let mu_pow_pre = mu.exp_u64(widths[0] as u64);
    let mu_pow_fr = mu.exp_u64((widths[0] + widths[1]) as u64);

    let initial_whir_claim: EF = flat_openings
        .iter()
        .zip(mu_pows.iter())
        .fold(EF::ZERO, |acc, (&op, &mp)| acc + mp * op);
    let mut claim = initial_whir_claim;

    let k_whir = p.k_whir;
    let sumcheck_mask_lens = p.sumcheck_mask_lens();
    let mut log_rs_domain_size = m_stack + p.log_blowup;
    let initial_depth = log_rs_domain_size - k_whir;
    let mut sc_poly_iter = wp.whir_sumcheck_polys.iter();
    let mut fold_pow_iter = wp.folding_pow_witnesses.iter();

    let mut all_alphas = Vec::with_capacity(num_rounds * k_whir);
    let mut last_alphas_round = Vec::new();
    let commitments = [proof.common_main_commit, pre_commit, proof.fraction_commit];
    let initial_salted = [true, false, true];

    let mut merkle_openings = Vec::new();
    let mut leaf_sponges = Vec::new();
    let mut fold_queries = Vec::new();
    let mut whir_sumchecks = Vec::new();
    let mut driver_rounds = Vec::with_capacity(num_rounds);
    let mut p2_compress_inputs = Vec::new();
    let mut p2_salt_compress_inputs = Vec::new();

    // Count commitment lookups on SaltedCommitmentsBus
    let init_r0_q = p.round_queries[0];
    let init_commit_descs = [
        (k_whir, true, widths[0], initial_depth, init_r0_q),
        (k_whir, false, widths[1], initial_depth, init_r0_q),
        (k_whir, true, widths[2], initial_depth, init_r0_q),
        (
            0,
            true,
            D_EF * sumcheck_mask_lens.len(),
            p.log_mask_domain,
            p.mask_queries,
        ),
    ];

    for r in 0..num_rounds {
        let is_last = r == num_rounds - 1;
        let mu_tilde_r = wp.whir_sumcheck_mu_tildes[r];
        obs_ext(&mut tx, &mut rec, mu_tilde_r);
        let eps_r = smp_ext(&mut tx, &mut rec);
        ensure!(eps_r != EF::ZERO, "degenerate WHIR eps_r");
        let sc_tidx_start = rec.ops.len();
        let claim_in_r = claim;
        let mut sc_claim = eps_r * claim + mu_tilde_r;
        let mut alphas_round = Vec::with_capacity(k_whir);
        let mut sc_steps = Vec::with_capacity(k_whir);
        let t_r = p.round_queries[r];

        for si in 0..k_whir {
            let &[s1, s2] = sc_poly_iter.next().unwrap();
            obs_ext(&mut tx, &mut rec, s1);
            obs_ext(&mut tx, &mut rec, s2);
            let fp = *fold_pow_iter.next().unwrap();
            let (pw, ps) = check_pow(
                &mut tx,
                &mut rec,
                &mut exp_requests,
                &mut pow_logs,
                p.folding_pow_bits,
                fp,
            )?;
            let alpha_step = smp_ext(&mut tx, &mut rec);
            alphas_round.push(alpha_step);
            let s0 = sc_claim - s1;
            sc_claim = interpolate_quadratic_at_012(&[s0, s1, s2], alpha_step);
            let lookups = t_r * (1usize << (k_whir - 1 - si));
            // vec_alpha_lookups filled in once driver trace reports exact reads!
            sc_steps.push((s1, s2, pw, ps, alpha_step, lookups, 0usize));
        }
        let tidx_sc_end = rec.ops.len();
        whir_sumchecks.push(WhirSumcheckRoundWitness {
            proof_idx,
            whir_round: r,
            tidx_start: sc_tidx_start,
            pow_bits: p.folding_pow_bits,
            claim_in: claim_in_r,
            mu_tilde_r,
            eps_r,
            steps: sc_steps,
        });

        claim = eps_r.inverse() * sc_claim;
        let claim_out_r = claim;
        all_alphas.extend_from_slice(&alphas_round);

        if !is_last {
            obs_slice(&mut tx, &mut rec, &wp.codeword_commits[r]);
            obs_slice(&mut tx, &mut rec, &wp.cs_mask_commits[r]);
            let z0 = smp_ext(&mut tx, &mut rec);
            ensure!(z0 != EF::ZERO, "degenerate WHIR OOD point z0 == 0");
            let y0 = wp.ood_values[r];
            obs_ext(&mut tx, &mut rec, y0);

            let (qpow_w, qpow_s) = check_pow(
                &mut tx,
                &mut rec,
                &mut exp_requests,
                &mut pow_logs,
                p.query_pow_bits,
                wp.query_phase_pow_witnesses[r],
            )?;

            let query_bits = log_rs_domain_size - k_whir;
            let omega = F::two_adic_generator(log_rs_domain_size);
            let mut driver_queries = Vec::with_capacity(t_r);
            let mut ys_round = Vec::with_capacity(t_r);

            for q_idx in 0..t_r {
                let bit_src = smp(&mut tx, &mut rec);
                let bit_src_u = bit_src.as_canonical_u32() as usize;
                let index = bit_src_u & ((1usize << query_bits) - 1);
                let zi_root = omega.exp_u64(index as u64);
                let zi = zi_root.exp_power_of_2(k_whir);
                let shift_mult = if r == 0 { 3u32 } else { 1u32 };
                exp_requests.push((omega, bit_src, query_bits, query_bits, shift_mult));

                let mut coset_leaves = vec![[EF::ZERO; 3]; 1 << k_whir];
                let yi = if r == 0 {
                    let mut cw_vals = vec![EF::ZERO; 1 << k_whir];
                    let mut col_offset = 0usize;
                    for c_idx in 0..3 {
                        let op = &wp.initial_round_openings[c_idx][q_idx];
                        let desc = CommitmentDescriptor {
                            commit_major: 0,
                            commit_minor: c_idx,
                            tree_k: k_whir,
                            has_salt: initial_salted[c_idx],
                            leaf_width: widths[c_idx],
                            path_depth: query_bits,
                        };
                        let mu_start = mu_pows[col_offset];
                        let mut leaf_digests = Vec::with_capacity(1 << k_whir);
                        for (row_j, row_vals) in op.rows.iter().enumerate() {
                            leaf_digests.push(hasher.hash_leaf(row_vals));
                            leaf_sponges.push(LeafSpongeWitness {
                                proof_idx,
                                query_idx: q_idx,
                                merkle_idx_bit_src: bit_src,
                                coset_row: row_j,
                                desc,
                                vals: row_vals.clone(),
                                mu_batch: Some((mu, mu_start)),
                                emit_ef: false,
                            });
                            let mut part_acc = EF::ZERO;
                            for (c, &v) in row_vals.iter().enumerate() {
                                part_acc += mu_pows[col_offset + c] * v;
                            }
                            coset_leaves[row_j][c_idx] = part_acc;
                            cw_vals[row_j] += part_acc;
                        }
                        col_offset += widths[c_idx];
                        // Full canonical `bit_src_u` preserves nonzero high bits on bus 25 & RightShiftBus!
                        merkle_openings.push(SaltedMerkleOpeningWitness {
                            proof_idx,
                            query_idx: q_idx,
                            merkle_idx: bit_src_u,
                            desc,
                            leaf_digests,
                            salt: if initial_salted[c_idx] { op.salt } else { None },
                            merkle_proof: op.merkle_proof.clone(),
                            expected_root: commitments[c_idx],
                        });
                    }
                    let y = binary_k_fold(cw_vals.clone(), &alphas_round, zi_root);
                    fold_queries.push(WhirFoldQueryWitness {
                        proof_idx,
                        whir_round: r,
                        query_idx: q_idx,
                        coset_shift: zi_root,
                        leaves: cw_vals,
                        alphas: alphas_round.clone(),
                    });
                    y
                } else {
                    let op = &wp.intermediate_round_openings[r - 1][q_idx];
                    let desc = CommitmentDescriptor {
                        commit_major: 1,
                        commit_minor: r - 1,
                        tree_k: k_whir,
                        has_salt: true,
                        leaf_width: D_EF,
                        path_depth: query_bits,
                    };
                    let mut leaf_digests = Vec::with_capacity(1 << k_whir);
                    let mut vals = Vec::with_capacity(1 << k_whir);
                    for (row_j, row_ef) in op.rows.iter().enumerate() {
                        let limbs =
                            <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&row_ef[0])
                                .to_vec();
                        leaf_digests.push(hasher.hash_leaf(&limbs));
                        leaf_sponges.push(LeafSpongeWitness {
                            proof_idx,
                            query_idx: q_idx,
                            merkle_idx_bit_src: bit_src,
                            coset_row: row_j,
                            desc,
                            vals: limbs,
                            mu_batch: None,
                            emit_ef: true,
                        });
                        coset_leaves[row_j][0] = row_ef[0];
                        vals.push(row_ef[0]);
                    }
                    merkle_openings.push(SaltedMerkleOpeningWitness {
                        proof_idx,
                        query_idx: q_idx,
                        merkle_idx: bit_src_u,
                        desc,
                        leaf_digests,
                        salt: Some(op.salt),
                        merkle_proof: op.merkle_proof.clone(),
                        expected_root: wp.codeword_commits[r - 1],
                    });
                    let y = binary_k_fold(vals.clone(), &alphas_round, zi_root);
                    fold_queries.push(WhirFoldQueryWitness {
                        proof_idx,
                        whir_round: r,
                        query_idx: q_idx,
                        coset_shift: zi_root,
                        leaves: vals,
                        alphas: alphas_round.clone(),
                    });
                    y
                };
                ys_round.push(yi);
                driver_queries.push((bit_src, zi_root, zi, yi, coset_leaves));
            }

            let gamma = smp_ext(&mut tx, &mut rec);
            claim += gamma * y0;
            for (&yi, gp) in ys_round.iter().zip(gamma.powers().skip(2)) {
                claim += gp * yi;
            }
            let next_log_rs = log_rs_domain_size - 1;
            let cw_depth = next_log_rs - k_whir;
            let cw_lookups = p.round_queries[r + 1];
            driver_rounds.push(WhirDriverRoundWitness {
                mu_tilde_r,
                eps_r,
                tidx_sc_end,
                claim_out: claim_out_r,
                alphas: alphas_round,
                non_final: Some(WhirDriverNonFinalWitness {
                    codeword_commit: wp.codeword_commits[r],
                    cw_desc: (k_whir, true, D_EF, cw_depth),
                    cw_lookups,
                    cs_mask_commit: wp.cs_mask_commits[r],
                    cs_desc: (0, true, D_EF, p.log_mask_domain),
                    cs_lookups: p.mask_queries,
                    z0,
                    y0,
                    query_pow_witness: qpow_w,
                    query_pow_sample: qpow_s,
                    gamma,
                    queries: driver_queries,
                }),
            });
            log_rs_domain_size = next_log_rs;
        } else {
            last_alphas_round = alphas_round.clone();
            driver_rounds.push(WhirDriverRoundWitness {
                mu_tilde_r,
                eps_r,
                tidx_sc_end,
                claim_out: claim_out_r,
                alphas: alphas_round,
                non_final: None,
            });
        }
    }

    // 5. Construction 7.2 Masked Base Case
    let bc = &wp.base_case;
    let final_len = 1usize << p.log_final;
    let t_fin = p.round_queries[num_rounds - 1];
    let t = num_rounds * k_whir;

    let beta_base = smp_ext(&mut tx, &mut rec);
    obs_slice(&mut tx, &mut rec, &bc.fresh_main_commit);
    obs_slice(&mut tx, &mut rec, &bc.fresh_masks_commit);
    obs_ext(&mut tx, &mut rec, bc.mu_g);
    let gamma_fin = smp_ext(&mut tx, &mut rec);
    let blinded_tidx_start = rec.ops.len();

    for &v in &bc.blinded_message {
        obs_ext(&mut tx, &mut rec, v);
    }
    for &v in &bc.blinded_randomness {
        obs_ext(&mut tx, &mut rec, v);
    }
    for (xm, xr) in &bc.blinded_masks {
        for &v in xm.iter().chain(xr.iter()) {
            obs_ext(&mut tx, &mut rec, v);
        }
    }

    // EqPolyAir entries for prefix (`tag = 3`, is_mobius = 1) & eq_suffix[0..final_len] (`tag = 4`, r_is_bits = 1)
    let prefix = eval_mobius_eq_mle(&u[..t], &all_alphas[..t]);
    // Compute exact rot_unused produced by EqPolyAir when is_mobius = 1:
    let mut eq_m = EF::ONE;
    let mut rot_m = EF::ZERO;
    let mut carry_m = EF::ONE;
    for k in 0..t {
        let uk = u[k];
        let rk = all_alphas[k];
        let urk = uk * rk;
        let step_k = EF::ONE - uk - rk + urk.double() + urk - uk;
        eq_m *= step_k;
        rot_m = rot_m * step_k + carry_m * (uk - urk);
        carry_m *= rk - urk;
        u_lookups[k] += 1;
        alpha_vec_lookups[k] += 1;
    }
    ensure!(eq_m == prefix, "mobius prefix mismatch");
    let prefix_rot_unused = rot_m + carry_m;
    eq_polys.push(EqPolyWitness {
        proof_idx,
        tag: EQ_TAG_WHIR_PREFIX,
        eval_id: 0,
        is_mobius: true,
        u_vec_id: VEC_U,
        r_vec_id: VEC_WHIR_ALPHA,
        u_offset: 0,
        r_is_bits: false,
        lookup_mult: None,
        u: u[..t].to_vec(),
        r: all_alphas[..t].to_vec(),
    });

    let mut eq_suffix_vals = Vec::with_capacity(final_len);
    for c in 0..final_len {
        let bits: Vec<EF> = (0..p.log_final)
            .map(|b| EF::from_bool(((c >> b) & 1) == 1))
            .collect();
        let (ev, ru) = eval_eq_rot_cube(&u[t..], &bits);
        eq_suffix_vals.push((ev, ru));
        pow_logs.push(t);
        for j in t..m_stack {
            u_lookups[j] += 1;
        }
        eq_polys.push(EqPolyWitness {
            proof_idx,
            tag: EQ_TAG_WHIR_SUFFIX,
            eval_id: c << t,
            is_mobius: false,
            u_vec_id: VEC_U,
            r_vec_id: 0,
            u_offset: t,
            r_is_bits: true,
            lookup_mult: None,
            u: u[t..].to_vec(),
            r: bits,
        });
    }

    let (base_pow_w, base_pow_s) = check_pow(
        &mut tx,
        &mut rec,
        &mut exp_requests,
        &mut pow_logs,
        p.base_pow_bits,
        bc.base_pow_witness,
    )?;

    let log_final_dom = log_rs_domain_size - k_whir;
    let omega_pre_fold = F::two_adic_generator(log_rs_domain_size);
    let last_cw_commit = *wp.codeword_commits.last().unwrap();
    let mut f_star_full = Vec::with_capacity(final_len + t_fin);
    f_star_full.extend_from_slice(&bc.blinded_message);
    f_star_full.extend_from_slice(&bc.blinded_randomness);

    let mut spot_checks = Vec::new();
    let mut source_spots = Vec::with_capacity(t_fin);
    for q_idx in 0..t_fin {
        let bit_src = smp(&mut tx, &mut rec);
        let bit_src_u = bit_src.as_canonical_u32() as usize;
        let idx = bit_src_u & ((1usize << log_final_dom) - 1);
        let zi_root = omega_pre_fold.exp_u64(idx as u64);
        let zi = zi_root.exp_power_of_2(k_whir);
        exp_requests.push((omega_pre_fold, bit_src, log_final_dom, log_final_dom, 2));

        let src_op = &bc.source_openings[q_idx];
        let src_desc = CommitmentDescriptor {
            commit_major: 1,
            commit_minor: num_rounds - 2,
            tree_k: k_whir,
            has_salt: true,
            leaf_width: D_EF,
            path_depth: log_final_dom,
        };
        let mut src_digs = Vec::with_capacity(1 << k_whir);
        let mut src_vals = Vec::with_capacity(1 << k_whir);
        for (row_j, row_ef) in src_op.rows.iter().enumerate() {
            let limbs =
                <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&row_ef[0]).to_vec();
            src_digs.push(hasher.hash_leaf(&limbs));
            leaf_sponges.push(LeafSpongeWitness {
                proof_idx,
                query_idx: q_idx,
                merkle_idx_bit_src: bit_src,
                coset_row: row_j,
                desc: src_desc,
                vals: limbs,
                mu_batch: None,
                emit_ef: true,
            });
            src_vals.push(row_ef[0]);
        }
        merkle_openings.push(SaltedMerkleOpeningWitness {
            proof_idx,
            query_idx: q_idx,
            merkle_idx: bit_src_u,
            desc: src_desc,
            leaf_digests: src_digs,
            salt: Some(src_op.salt),
            merkle_proof: src_op.merkle_proof.clone(),
            expected_root: last_cw_commit,
        });
        let f_val = binary_k_fold(src_vals.clone(), &last_alphas_round, zi_root);
        fold_queries.push(WhirFoldQueryWitness {
            proof_idx,
            whir_round: num_rounds - 1,
            query_idx: q_idx,
            coset_shift: zi_root,
            leaves: src_vals.clone(),
            alphas: last_alphas_round.clone(),
        });

        let fresh_op = &bc.fresh_main_openings[q_idx];
        let fresh_desc = CommitmentDescriptor {
            commit_major: 3,
            commit_minor: 0,
            tree_k: 0,
            has_salt: true,
            leaf_width: D_EF,
            path_depth: log_final_dom,
        };
        let fresh_limbs =
            <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&fresh_op.rows[0][0]).to_vec();
        let fresh_dig = hasher.hash_leaf(&fresh_limbs);
        leaf_sponges.push(LeafSpongeWitness {
            proof_idx,
            query_idx: q_idx,
            merkle_idx_bit_src: bit_src,
            coset_row: 0,
            desc: fresh_desc,
            vals: fresh_limbs,
            mu_batch: None,
            emit_ef: true,
        });
        merkle_openings.push(SaltedMerkleOpeningWitness {
            proof_idx,
            query_idx: q_idx,
            merkle_idx: bit_src_u,
            desc: fresh_desc,
            leaf_digests: vec![fresh_dig],
            salt: Some(fresh_op.salt),
            merkle_proof: fresh_op.merkle_proof.clone(),
            expected_root: bc.fresh_main_commit,
        });
        let g_val = fresh_op.rows[0][0];
        source_spots.push((bit_src, zi_root, zi, f_val, g_val, src_vals));
        spot_checks.push(SpotCheckWitness {
            proof_idx,
            poly_id: 0,
            query_idx: q_idx,
            coeffs: f_star_full.clone(),
            w: zi,
            fresh_val: g_val,
            carried_val: f_val,
            gamma_fin,
        });
    }

    let mut tree_commits = Vec::with_capacity(1 + wp.cs_mask_commits.len());
    tree_commits.push(proof.sumcheck_masks_commit);
    tree_commits.extend_from_slice(&wp.cs_mask_commits);
    let mut tree_widths = vec![sumcheck_mask_lens.len()];
    tree_widths.extend(core::iter::repeat_n(1usize, wp.cs_mask_commits.len()));

    let mask_full_polys: Vec<Vec<EF>> = bc
        .blinded_masks
        .iter()
        .map(|(xm, xr)| {
            let mut v = Vec::with_capacity(xm.len() + xr.len());
            v.extend_from_slice(xm);
            v.extend_from_slice(xr);
            v
        })
        .collect();

    let omega_mask = F::two_adic_generator(p.log_mask_domain);
    let mut mask_spots = Vec::with_capacity(p.mask_queries);
    for q_idx in 0..p.mask_queries {
        let bit_src = smp(&mut tx, &mut rec);
        let bit_src_u = bit_src.as_canonical_u32() as usize;
        let idx = bit_src_u & ((1usize << p.log_mask_domain) - 1);
        let w_pt = omega_mask.exp_u64(idx as u64);
        exp_requests.push((
            omega_mask,
            bit_src,
            p.log_mask_domain,
            p.log_mask_domain,
            (1 + tree_commits.len()) as u32,
        ));

        let fresh_op = &bc.fresh_mask_openings[q_idx];
        let fm_desc = CommitmentDescriptor {
            commit_major: 4,
            commit_minor: 1,
            tree_k: 0,
            has_salt: true,
            leaf_width: D_EF * total_masks,
            path_depth: p.log_mask_domain,
        };
        let mut fm_limbs = Vec::with_capacity(D_EF * total_masks);
        for val in &fresh_op.rows[0] {
            fm_limbs.extend_from_slice(<EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(
                val,
            ));
        }
        let fm_dig = hasher.hash_leaf(&fm_limbs);
        leaf_sponges.push(LeafSpongeWitness {
            proof_idx,
            query_idx: q_idx,
            merkle_idx_bit_src: bit_src,
            coset_row: 0,
            desc: fm_desc,
            vals: fm_limbs,
            mu_batch: None,
            emit_ef: true,
        });
        merkle_openings.push(SaltedMerkleOpeningWitness {
            proof_idx,
            query_idx: q_idx,
            merkle_idx: bit_src_u,
            desc: fm_desc,
            leaf_digests: vec![fm_dig],
            salt: Some(fresh_op.salt),
            merkle_proof: fresh_op.merkle_proof.clone(),
            expected_root: bc.fresh_masks_commit,
        });

        let mut mask_pairs = Vec::with_capacity(total_masks);
        let mut mask_id = 0usize;
        for (t_idx, (&t_commit, &t_width)) in
            tree_commits.iter().zip(tree_widths.iter()).enumerate()
        {
            let op = &bc.carried_mask_openings[t_idx][q_idx];
            let (cmaj, cmin) = if t_idx == 0 { (4, 0) } else { (2, t_idx - 1) };
            let cdesc = CommitmentDescriptor {
                commit_major: cmaj,
                commit_minor: cmin,
                tree_k: 0,
                has_salt: true,
                leaf_width: D_EF * t_width,
                path_depth: p.log_mask_domain,
            };
            let mut cm_limbs = Vec::with_capacity(D_EF * t_width);
            for val in &op.rows[0] {
                cm_limbs.extend_from_slice(
                    <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(val),
                );
            }
            let cm_dig = hasher.hash_leaf(&cm_limbs);
            leaf_sponges.push(LeafSpongeWitness {
                proof_idx,
                query_idx: q_idx,
                merkle_idx_bit_src: bit_src,
                coset_row: 0,
                desc: cdesc,
                vals: cm_limbs,
                mu_batch: None,
                emit_ef: true,
            });
            merkle_openings.push(SaltedMerkleOpeningWitness {
                proof_idx,
                query_idx: q_idx,
                merkle_idx: bit_src_u,
                desc: cdesc,
                leaf_digests: vec![cm_dig],
                salt: Some(op.salt),
                merkle_proof: op.merkle_proof.clone(),
                expected_root: t_commit,
            });
            for c in 0..t_width {
                let carried_val = op.rows[0][c];
                let fresh_val = fresh_op.rows[0][mask_id];
                debug_assert_eq!(
                    eval_poly_horner(&mask_full_polys[mask_id], w_pt),
                    fresh_val + gamma_fin * carried_val
                );
                mask_pairs.push((fresh_val, carried_val));
                spot_checks.push(SpotCheckWitness {
                    proof_idx,
                    poly_id: 1 + mask_id,
                    query_idx: q_idx,
                    coeffs: mask_full_polys[mask_id].clone(),
                    w: w_pt,
                    fresh_val,
                    carried_val,
                    gamma_fin,
                });
                mask_id += 1;
            }
        }
        mask_spots.push((bit_src, w_pt, mask_pairs));
    }

    // Collect every Merkle Poseidon2 compression input (using low `path_depth` bits for orientation!)
    for op in &merkle_openings {
        let mut level = op.leaf_digests.clone();
        for _ in 0..op.desc.tree_k {
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.as_chunks::<2>().0 {
                let mut inp = [F::ZERO; POSEIDON2_WIDTH];
                inp[..8].copy_from_slice(&pair[0]);
                inp[8..].copy_from_slice(&pair[1]);
                p2_compress_inputs.push(inp);
                next.push(hasher.compress(pair[0], pair[1]));
            }
            level = next;
        }
        let mut cur = level[0];
        if let Some(s) = op.salt {
            let mut inp = [F::ZERO; POSEIDON2_WIDTH];
            inp[..8].copy_from_slice(&cur);
            inp[8..].copy_from_slice(&s);
            p2_salt_compress_inputs.push(inp);
            cur = hasher.salt_compress(cur, s);
        }
        let mut idx = op.merkle_idx;
        for &sib in &op.merkle_proof {
            let (l, r) = if idx & 1 == 0 { (cur, sib) } else { (sib, cur) };
            idx >>= 1;
            let mut inp = [F::ZERO; POSEIDON2_WIDTH];
            inp[..8].copy_from_slice(&l);
            inp[8..].copy_from_slice(&r);
            p2_compress_inputs.push(inp);
            cur = hasher.compress(l, r);
        }
    }

    let mut blinded_full_polys = Vec::with_capacity(1 + total_masks);
    blinded_full_polys.push(f_star_full);
    blinded_full_polys.extend(mask_full_polys);

    // Exact blinded_polys placeholder (multiplicities filled in `generate_all_rec_traces` once
    // `ZkWhirDriverAir` + `BaseCaseCovectorAir` produce the exact expanded bus-44 term multiset!)
    let blinded_polys = ProofBlindedPolys {
        proof_idx,
        tidx_start: blinded_tidx_start,
        polys: blinded_full_polys
            .iter()
            .map(|p| p.iter().map(|&c| (c, 0usize)).collect())
            .collect(),
    };

    // Add `ZkWhirDriverAir`'s reads of VEC_R (n_max), VEC_U (m_stack), and VEC_WHIR_ALPHA (from m_z_sq)
    for j in 0..n_max {
        r_lookups[j] += 1;
    }
    for j in 0..m_stack {
        u_lookups[j] += 1;
    }
    for ri in 0..(num_rounds - 1) {
        let j_off = (ri + 1) * k_whir;
        let q_cnt = 1 + p.round_queries[ri];
        for idx in j_off..t {
            alpha_vec_lookups[idx] += q_cnt;
        }
    }
    // Fill `vec_alpha_lookups` into `whir_sumchecks`
    for (ri, wsc) in whir_sumchecks.iter_mut().enumerate() {
        for (si, step) in wsc.steps.iter_mut().enumerate() {
            step.6 = alpha_vec_lookups[ri * k_whir + si];
        }
    }

    let header_openings = ProofHeaderOpeningsWitness {
        proof_idx,
        hdr_p,
        vk_digest,
        pre_commit,
        transcript_salt: proof.transcript_salt,
        common_main_commit: proof.common_main_commit,
        fraction_commit: proof.fraction_commit,
        sumcheck_masks_commit: proof.sumcheck_masks_commit,
        airs: header_airs,
        logup_pow_bits: p.logup_pow_bits,
        logup_pow_witness,
        logup_pow_sample,
        alpha,
        beta,
        logup_chal_lookups: logup_msgs.len(),
        xi,
        xi_lookups,
        gamma_cstr,
        gamma_rg,
        lambda_logup,
        mu_air,
        f_at_r,
        libra_g: proof.zerocheck_libra_g,
        lambda_g,
        g_r_target,
        lambda_stack,
        gamma_wrap,
        lambda_wrap,
        stacking_mu_tilde: proof.stacking_mu_tilde,
        eps_stack,
        qw_at_u,
        h_u_target,
        mu_pow_bits: p.mu_pow_bits,
        mu_pow_witness,
        mu_pow_sample,
        mu,
        mu_pow_pre,
        mu_pow_fr,
        whir_claim: initial_whir_claim,
    };

    let whir_driver = ProofWhirDriverWitness {
        proof_idx,
        tidx_start: tidx_whir_start,
        hdr_p,
        common_main_commit: proof.common_main_commit,
        pre_commit,
        fraction_commit: proof.fraction_commit,
        sumcheck_masks_commit: proof.sumcheck_masks_commit,
        init_commit_descs,
        initial_whir_claim,
        mu,
        mu_pow_pre,
        mu_pow_fr,
        libra_g: proof.zerocheck_libra_g,
        g_r_target,
        stacking_mu_tilde: proof.stacking_mu_tilde,
        h_u_target,
        rs: rs.clone(),
        us: u.clone(),
        rounds: driver_rounds,
        beta_base,
        fresh_main_commit: bc.fresh_main_commit,
        fresh_main_desc: (0, true, D_EF, log_final_dom, t_fin),
        fresh_masks_commit: bc.fresh_masks_commit,
        fresh_masks_desc: (
            0,
            true,
            D_EF * total_masks,
            p.log_mask_domain,
            p.mask_queries,
        ),
        mu_g: bc.mu_g,
        gamma_fin,
        base_pow_witness: base_pow_w,
        base_pow_sample: base_pow_s,
        prefix,
        prefix_rot_unused,
        eq_suffix_vals,
        source_spots,
        mask_spots,
    };

    Ok(ChildPreflightWitness {
        proof_idx,
        vk_digest,
        pre_commit,
        before_root,
        after_root,
        public_values: public_values.to_vec(),
        transcript: rec,
        merkle_openings,
        leaf_sponges,
        fold_queries,
        exp_requests,
        pow_logs,
        logup_groups,
        logup_msgs,
        air_claim_fold: ProofClaimFoldWitness {
            proof_idx,
            n_max,
            gamma_cstr,
            gamma_rg,
            lambda_logup,
            mu_air,
            airs: air_fold_entries,
        },
        libra_zc: LibraZeroCheckWitness {
            proof_idx,
            tidx_start: libra_tidx_start,
            lambda_g,
            libra_g: proof.zerocheck_libra_g,
            round_evals,
            rs,
            r_lookups,
            f_at_r,
        },
        stacking_sc: StackingSumcheckWitness {
            proof_idx,
            tidx_start: stacking_tidx,
            eps_stack,
            raw_stack_target,
            stacking_mu_tilde: proof.stacking_mu_tilde,
            polys: proof.stacking_polys.clone(),
            us: u.clone(),
            u_lookups,
            qw_at_u,
        },
        eq_wrap: ProofEqWrapWitness {
            proof_idx,
            u,
            specs: eq_wrap_specs,
        },
        eq_polys,
        stacking_q: ProofStackingQWitness {
            proof_idx,
            m_stack,
            tidx_open_start,
            lambda_stack,
            gamma_wrap,
            lambda_wrap,
            mu,
            slices: slice_witnesses,
            stacking_openings: flat_openings,
        },
        blinded_polys,
        base_target_mu_g: bc.mu_g,
        base_target_gamma_fin: gamma_fin,
        base_target_joint_target: EF::ZERO, // populated from WhirDriverOutputs
        blinded_full_polys,
        spot_checks,
        whir_sumchecks,
        header_openings,
        whir_driver,
        column_openings: proof.column_openings.clone(),
        extra_node_lookups,
        p2_compress_inputs,
        p2_salt_compress_inputs,
    })
}

/// Typed operation witness supplied for `ZStatementAir` + `vlean_ops` AIRs (27..31).
#[derive(Clone, Debug)]
pub enum ZOpWitness {
    Identity,
    JoinEmpty,
    Replace,
    Rearrange(RearrangeTree),
    OpenWeaken(Vec<WeakenItem>),
}

impl ZOpWitness {
    pub fn op(&self) -> ZOp {
        match self {
            Self::Identity => ZOp::Identity,
            Self::JoinEmpty => ZOp::JoinEmpty,
            Self::Replace => ZOp::Replace,
            Self::Rearrange(_) => ZOp::Rearrange,
            Self::OpenWeaken(_) => ZOp::OpenWeaken,
        }
    }
}

/// Typed input for one verified child slot (`Z0`, `Z1`, or `Z`).
pub struct ChildSlotInput<'a> {
    pub kind: ChildKind,
    pub vk: &'a ZkVerifyingKey,
    pub preflight: ChildPreflightWitness,
}

/// Generate ALL 34 AIR traces for a `Z1` or `Z` verification over 1 or 2 typed child slots,
/// aggregating EVERY bus multiplicity across all 34 AIRs and asserting exact keyed dimensions.
pub fn generate_all_rec_traces(
    parent_vk: &ZkVerifyingKey,
    cached_sched: &RowMajorMatrix<F>,
    axiom_sets: &[Digest; 1 << AXIOMS],
    layer_is_z1: bool,
    key_pvs: &[F; Z_KEY_PV_LEN],
    child0: &ChildSlotInput<'_>,
    child1: Option<&ChildSlotInput<'_>>,
    op_witness: &ZOpWitness,
    log_heights: &[usize; NUM_Z_REC_AIRS],
) -> Result<(Vec<RowMajorMatrix<F>>, [F; 16])> {
    let op = op_witness.op();
    ensure!(
        parent_vk.airs.len() == NUM_Z_REC_AIRS,
        "parent_vk AIR count {} != {NUM_Z_REC_AIRS}",
        parent_vk.airs.len()
    );
    if layer_is_z1 {
        ensure!(
            op == ZOp::Identity && child0.kind == ChildKind::Z0 && child1.is_none(),
            "Z1 accepts unary Identity over a Z0 child only"
        );
    } else {
        ensure!(
            child0.kind != ChildKind::Z0,
            "Z accepts Z1/Z children only in slot 0"
        );
        if let Some(c1) = child1 {
            ensure!(
                c1.kind != ChildKind::Z0,
                "Z accepts Z1/Z children only in slot 1"
            );
            ensure!(
                frame_without_pre_commit(child0.vk) == frame_without_pre_commit(c1.vk),
                "child0 and child1 frames must match"
            );
        }
        ensure!(
            op.is_binary() == child1.is_some(),
            "operation {op:?} arity mismatch with child1 presence"
        );
    }

    let hasher = Poseidon2MerkleHasher::new();
    let k_whir = child0.vk.params.k_whir;
    let h = |idx: usize| -> Result<usize> {
        ensure!(log_heights[idx] <= 26, "AIR {idx} log_height out of range");
        Ok(1usize << log_heights[idx])
    };
    let slot1_en = child1.is_some();
    let num_children = 1 + usize::from(slot1_en);

    // 1. Statement-transition AIRs (27..31): OpenWeaken / Rearrange
    let mut p2_compress_inputs: Vec<[F; POSEIDON2_WIDTH]> = Vec::new();
    let mut range8_mults = [0usize; 256];
    let mut range5_mults = [0usize; 32];

    let (t27_branch, t28_entry, t29_copy, weaken_after) = match op_witness {
        ZOpWitness::OpenWeaken(items) => {
            let (b, e, c, pair) = generate_weaken_traces(
                axiom_sets,
                items,
                h(27)?,
                h(28)?,
                h(29)?,
                &mut p2_compress_inputs,
            )?;
            let (old_r, new_r) =
                pair.ok_or_else(|| eyre::eyre!("OpenWeaken witness produced no root pair"))?;
            ensure!(
                old_r == child0.preflight.after_root,
                "OpenWeaken old root does not match child0 after_root"
            );
            (b, e, c, Some(new_r))
        }
        _ => {
            let (b, e, c, _) = generate_weaken_traces(
                axiom_sets,
                &[],
                h(27)?,
                h(28)?,
                h(29)?,
                &mut p2_compress_inputs,
            )?;
            (b, e, c, None)
        }
    };

    let (t30_item, t31_path, rearrange_after) = match op_witness {
        ZOpWitness::Rearrange(tree) => {
            let (it, pa, new_r) = generate_rearrange_traces(
                child0.preflight.after_root,
                Some(tree),
                h(30)?,
                h(31)?,
                &mut p2_compress_inputs,
                &mut range8_mults,
                &mut range5_mults,
            )?;
            let new_r =
                new_r.ok_or_else(|| eyre::eyre!("Rearrange witness produced no output root"))?;
            (it, pa, Some(new_r))
        }
        _ => {
            let (it, pa, _) = generate_rearrange_traces(
                child0.preflight.after_root,
                None,
                h(30)?,
                h(31)?,
                &mut p2_compress_inputs,
                &mut range8_mults,
                &mut range5_mults,
            )?;
            (it, pa, None)
        }
    };
    let transformed_after = weaken_after.or(rearrange_after);

    // 2. AIRs 0, 1, 2 (`ZKeyAir`, `ZStatementAir`, `UnsetPvsAir`)
    let t0_key = crate::z_frame::generate_z_key_trace(
        layer_is_z1,
        op,
        child0.kind,
        child1.map(|c| c.kind),
        key_pvs,
        h(0)?,
    )?;
    let (t1_stmt, stmt_pvs) = crate::z_frame::generate_z_statement_trace(
        layer_is_z1,
        op,
        (child0.preflight.before_root, child0.preflight.after_root),
        child1.map(|c| (c.preflight.before_root, c.preflight.after_root)),
        transformed_after,
        Some(&mut p2_compress_inputs),
        h(1)?,
    )?;
    let t2_unset = RowMajorMatrix::new(vec![F::ZERO; h(2)?], 1);

    // 3. AIR 3 (`CachedScheduleDagAir`) with exact static schedule multiplicities!
    // Compute exact meta_mults per row of `cached_sched`:
    //   - Header row (`is_header`): 2 per active child (AIR 25 + AIR 26)
    //   - AirMeta rows (`is_air_meta`): 3 per active child (AIR 14 once + AIR 25 twice: m_pv & m_open)
    //   - Slice rows (`is_slice`): 1 per active child (AIR 19)
    //   - CommitDesc rows (`is_commit_desc`): 1 per active child (AIR 26)
    //   - LogUpItem rows (`is_logup_item`): 1 per active child (AIR 13)
    //   - LogUpMsg rows (`is_logup_msg`): 1 per active child (AIR 13)
    let sched_h = cached_sched.height();
    let sched_w = cached_sched.width();
    let mut meta_mults = vec![0usize; sched_h];
    for r in 0..sched_h {
        let row = &cached_sched.values[r * sched_w..(r + 1) * sched_w];
        if row[0] == F::ONE {
            // is_header: looked up by AIR 25 + AIR 26 for each child
            meta_mults[r] = 2 * num_children;
        } else if row[1] == F::ONE {
            // is_air_meta: looked up by AIR 14 (1) + AIR 25 (2: m_pv & m_open) per child
            meta_mults[r] = 3 * num_children;
        } else if row[3] == F::ONE || row[4] == F::ONE || row[5] == F::ONE || row[6] == F::ONE {
            // is_slice, is_commit_desc, is_logup_item, is_logup_msg: 1 per child
            meta_mults[r] = num_children;
        }
    }
    let dag_w0 = ChildDagEvalWitness {
        public_values: &child0.preflight.public_values,
        column_openings: &child0.preflight.column_openings,
        extra_node_lookups: &child0.preflight.extra_node_lookups,
    };
    let dag_w1 = child1.map(|c1| ChildDagEvalWitness {
        public_values: &c1.preflight.public_values,
        column_openings: &c1.preflight.column_openings,
        extra_node_lookups: &c1.preflight.extra_node_lookups,
    });
    // LayerFlagBus: looked up by ZKeyAir (1) + ZStatementAir (1) = 2!
    let (t3_dag, _) = generate_schedule_dag_trace(
        child0.vk,
        cached_sched,
        &dag_w0,
        dag_w1.as_ref(),
        2,
        &meta_mults,
    )?;

    // Collect combined 1- or 2-child witness slices
    let pfs: Vec<&ChildPreflightWitness> = match child1 {
        Some(c1) => vec![&child0.preflight, &c1.preflight],
        None => vec![&child0.preflight],
    };

    // 4. Conductor AIRs 25 & 26 (`ZkHeaderAndOpeningsAir` & `ZkWhirDriverAir`)
    let header_ws: Vec<ProofHeaderOpeningsWitness> =
        pfs.iter().map(|pf| pf.header_openings.clone()).collect();
    let (t25_header, _) = generate_header_openings_trace(&header_ws, slot1_en, h(25)?)?;

    let driver_ws: Vec<ProofWhirDriverWitness> =
        pfs.iter().map(|pf| pf.whir_driver.clone()).collect();
    let (t26_driver, driver_out) =
        generate_whir_driver_trace(&driver_ws, slot1_en, k_whir, h(26)?)?;

    // 5. BaseCase Covector (AIR 21) -> expanded 1-to-1 BaseCase Target (AIR 22) -> exact BlindedCoeffTable (AIR 20)!
    let (t21_cov, cov_terms) = generate_covector_trace(&driver_out.covector_streams, h(21)?)?;

    // Group ALL bus-44 terms (from BaseCaseCovectorAir + ZkWhirDriverAir) by proof_idx!
    let mut terms_by_proof: Vec<Vec<(usize, usize, EF, EF)>> = vec![Vec::new(); num_children];
    let mut poly_mults_by_proof: Vec<Vec<Vec<usize>>> = pfs
        .iter()
        .map(|pf| {
            pf.blinded_full_polys
                .iter()
                .map(|p| vec![0usize; p.len()])
                .collect()
        })
        .collect();
    for term in cov_terms
        .iter()
        .chain(driver_out.direct_target_terms.iter())
    {
        let pf = pfs[term.proof_idx];
        let coeff_val = pf.blinded_full_polys[term.poly_id][term.coeff_idx];
        terms_by_proof[term.proof_idx].push((
            term.poly_id,
            term.coeff_idx,
            coeff_val,
            term.cov_val,
        ));
        poly_mults_by_proof[term.proof_idx][term.poly_id][term.coeff_idx] += 1;
    }
    let mut spot_all = Vec::new();
    for pf in &pfs {
        for sc in &pf.spot_checks {
            for c_idx in 0..sc.coeffs.len() {
                poly_mults_by_proof[sc.proof_idx][sc.poly_id][c_idx] += 1;
            }
            spot_all.push(sc.clone());
        }
    }

    let blinded_ws: Vec<ProofBlindedPolys> = pfs
        .iter()
        .enumerate()
        .map(|(pi, pf)| ProofBlindedPolys {
            proof_idx: pi,
            tidx_start: pf.blinded_polys.tidx_start,
            polys: pf
                .blinded_full_polys
                .iter()
                .zip(poly_mults_by_proof[pi].iter())
                .map(|(coeffs, mults)| coeffs.iter().copied().zip(mults.iter().copied()).collect())
                .collect(),
        })
        .collect();
    let t20_blinded = generate_blinded_coeff_trace(&blinded_ws, h(20)?)?;

    let target_ws: Vec<BaseCaseTargetWitness> = pfs
        .iter()
        .enumerate()
        .map(|(pi, pf)| BaseCaseTargetWitness {
            proof_idx: pi,
            terms: core::mem::take(&mut terms_by_proof[pi]),
            mu_g: pf.base_target_mu_g,
            gamma_fin: pf.base_target_gamma_fin,
            joint_target: driver_out.joint_targets[pi],
        })
        .collect();
    let t22_target = generate_base_case_target_trace(&target_ws, h(22)?)?;
    let t23_spot = generate_spot_check_trace(&spot_all, h(23)?)?;

    // 6. Transcript, ExpBitsLen, PowerChecker, RangeChecker, WhirFolding, Merkle, LeafSponge, Poseidon2 (P_std, P_tx, P_salt)
    let transcripts: Vec<RecordedTranscript> = pfs.iter().map(|pf| pf.transcript.clone()).collect();
    let (t5_tx, tx_perm_inputs) = generate_transcript_trace(&transcripts, h(5)?)?;

    let mut all_exp_requests = Vec::new();
    for pf in &pfs {
        all_exp_requests.extend_from_slice(&pf.exp_requests);
    }
    // Add ZkWhirDriverAir's omega_rs & omega_mask ExpBitsLenBus requests (shift_mult = 0)
    for &(base, bit_src, num_bits) in &driver_out.exp_requests {
        // Query draws are ALREADY in pf.exp_requests with their shift_mult; omega lookups have base == TWO_ADIC_GEN_27!
        if base == crate::zk_whir_driver::babybear_two_adic_gen_27() && num_bits == 27 {
            all_exp_requests.push((base, bit_src, num_bits, 0, 0));
        }
    }
    let t6_exp = generate_exp_bits_len_trace(&all_exp_requests, h(6)?)?;

    let mut pow_mults = [0usize; 32];
    for pf in &pfs {
        for &lg in &pf.pow_logs {
            ensure!(lg < 32, "PowerChecker log {lg} >= 32");
            pow_mults[lg] += 1;
        }
    }
    for &lg in &driver_out.pow_logs {
        ensure!(lg < 32, "PowerChecker log {lg} >= 32");
        pow_mults[lg] += 1;
    }
    // Note: query_pow and base_pow were pushed to BOTH pf.pow_logs and driver_out.pow_logs -> deduplicate!
    for pf in &pfs {
        for r in &pf.whir_driver.rounds {
            if r.non_final.is_some() && child0.vk.params.query_pow_bits > 0 {
                pow_mults[child0.vk.params.query_pow_bits] -= 1;
            }
        }
        if child0.vk.params.base_pow_bits > 0 {
            pow_mults[child0.vk.params.base_pow_bits] -= 1;
        }
    }
    let t7_pow = generate_power_checker_trace(&pow_mults, &range5_mults);
    let t8_rng = generate_range_checker_trace(&range8_mults);

    let fold_all: Vec<WhirFoldQueryWitness> = pfs
        .iter()
        .flat_map(|pf| pf.fold_queries.iter().cloned())
        .collect();
    let (t9_fold, _) = generate_whir_folding_trace(&fold_all, k_whir, h(9)?)?;

    let merkle_all: Vec<SaltedMerkleOpeningWitness> = pfs
        .iter()
        .flat_map(|pf| pf.merkle_openings.iter().cloned())
        .collect();
    let t10_merkle = generate_salted_merkle_trace(&hasher, &merkle_all, h(10)?)?;

    let sponge_all: Vec<LeafSpongeWitness> = pfs
        .iter()
        .flat_map(|pf| pf.leaf_sponges.iter().cloned())
        .collect();
    let (t11_sponge, sponge_perms, _, _) = generate_leaf_sponge_trace(&sponge_all, h(11)?)?;
    let mut p2_salt_compress_inputs = Vec::new();
    for pf in &pfs {
        p2_compress_inputs.extend_from_slice(&pf.p2_compress_inputs);
        p2_salt_compress_inputs.extend_from_slice(&pf.p2_salt_compress_inputs);
    }
    let t4_p2 = generate_poseidon2_trace(&sponge_perms, &p2_compress_inputs, h(4)?)?;
    let t32_p2_tx = generate_poseidon2_trace_with_constants(
        poseidon2_tx_constants(),
        &tx_perm_inputs,
        &[],
        h(32)?,
    )?;
    let t33_p2_salt = generate_poseidon2_trace_with_constants(
        poseidon2_salt_constants(),
        &[],
        &p2_salt_compress_inputs,
        h(33)?,
    )?;

    // 7. Phase 1–4 AIRs (12..19, 24)
    let lg_all: Vec<AirLogUpWitness> = pfs
        .iter()
        .flat_map(|pf| pf.logup_groups.iter().cloned())
        .collect();
    let (t12_lg, _) = generate_logup_group_trace(&lg_all, h(12)?)?;

    let lg_msg_all: Vec<LogUpMsgEvalWitness> = pfs
        .iter()
        .flat_map(|pf| pf.logup_msgs.iter().cloned())
        .collect();
    let (t13_lg_msg, _) = generate_logup_msg_eval_trace(&lg_msg_all, h(13)?)?;

    let fold_air_all: Vec<ProofClaimFoldWitness> =
        pfs.iter().map(|pf| pf.air_claim_fold.clone()).collect();
    let (t14_fold_air, _) = generate_air_claim_fold_trace(&fold_air_all, h(14)?)?;

    let libra_all: Vec<LibraZeroCheckWitness> = pfs.iter().map(|pf| pf.libra_zc.clone()).collect();
    let (t15_libra, _) = generate_libra_zerocheck_trace(&libra_all, h(15)?)?;

    let stack_sc_all: Vec<StackingSumcheckWitness> =
        pfs.iter().map(|pf| pf.stacking_sc.clone()).collect();
    let (t16_stack_sc, _) = generate_stacking_sumcheck_trace(&stack_sc_all, h(16)?)?;

    let eq_wrap_all: Vec<ProofEqWrapWitness> = pfs.iter().map(|pf| pf.eq_wrap.clone()).collect();
    let (t17_wrap, _) = generate_eq_wrap_trace(&eq_wrap_all, h(17)?)?;

    let eq_poly_all: Vec<EqPolyWitness> = pfs
        .iter()
        .flat_map(|pf| pf.eq_polys.iter().cloned())
        .collect();
    let (t18_eq, _) = generate_eq_poly_trace(&eq_poly_all, h(18)?)?;

    let stack_q_all: Vec<ProofStackingQWitness> =
        pfs.iter().map(|pf| pf.stacking_q.clone()).collect();
    let (t19_stack_q, _) = generate_stacking_q_trace(&stack_q_all, h(19)?)?;

    let whir_sc_all: Vec<WhirSumcheckRoundWitness> = pfs
        .iter()
        .flat_map(|pf| pf.whir_sumchecks.iter().cloned())
        .collect();
    let (t24_whir_sc, _) = generate_whir_sumcheck_trace(&whir_sc_all, k_whir, h(24)?)?;

    let traces = vec![
        t0_key,
        t1_stmt,
        t2_unset,
        t3_dag,
        t4_p2,
        t5_tx,
        t6_exp,
        t7_pow,
        t8_rng,
        t9_fold,
        t10_merkle,
        t11_sponge,
        t12_lg,
        t13_lg_msg,
        t14_fold_air,
        t15_libra,
        t16_stack_sc,
        t17_wrap,
        t18_eq,
        t19_stack_q,
        t20_blinded,
        t21_cov,
        t22_target,
        t23_spot,
        t24_whir_sc,
        t25_header,
        t26_driver,
        t27_branch,
        t28_entry,
        t29_copy,
        t30_item,
        t31_path,
        t32_p2_tx,
        t33_p2_salt,
    ];
    ensure!(traces.len() == NUM_Z_REC_AIRS, "trace count mismatch");

    // Strictly verify EVERY emitted matrix matches its keyed live_height and common_width!
    let mut dim_errs = Vec::new();
    for (i, tr) in traces.iter().enumerate() {
        let air_vk = &parent_vk.airs[i];
        if tr.height() != air_vk.live_height {
            dim_errs.push(format!(
                "AIR {i} emitted height {} != keyed live_height {}",
                tr.height(),
                air_vk.live_height
            ));
        }
        if tr.width() != air_vk.common_width {
            dim_errs.push(format!(
                "AIR {i} emitted width {} != keyed common_width {}",
                tr.width(),
                air_vk.common_width
            ));
        }
    }
    ensure!(
        dim_errs.is_empty(),
        "trace dimension mismatch: {}",
        dim_errs.join("; ")
    );

    Ok((traces, stmt_pvs))
}

/// Evaluate every constraint and every bus multiset across all 34 AIRs on the concrete witness,
/// returning a detailed error if any local constraint is non-zero or any bus multiset fails to sum
/// to zero. Used as a fast pre-prover sanity oracle in tests.
pub fn check_all_constraints_and_buses(
    vk: &ZkVerifyingKey,
    cached_sched: &RowMajorMatrix<F>,
    traces: &[RowMajorMatrix<F>],
    public_values: &[Vec<F>],
) -> Result<std::collections::BTreeSet<u16>> {
    ensure!(
        traces.len() == vk.airs.len() && public_values.len() == vk.airs.len(),
        "AIR count mismatch"
    );
    let mut buses: BTreeMap<(u16, Vec<u32>), i128> = BTreeMap::new();
    let mut active_buses: std::collections::BTreeSet<u16> = std::collections::BTreeSet::new();
    let mut cstr_failures: Vec<String> = Vec::new();
    let mut seen_cstr: std::collections::BTreeSet<(usize, usize)> =
        std::collections::BTreeSet::new();

    for (i, a) in vk.airs.iter().enumerate() {
        let tr = &traces[i];
        let h = tr.height();
        let cached: &[F] = if i == SCHEDULE_DAG_AIR_IDX {
            &cached_sched.values
        } else {
            &[]
        };
        for r in 0..h {
            let vals = vlean_zk_prove::extract::eval_row_base_raw(
                a,
                cached,
                &tr.values,
                &public_values[i],
                r,
                (r + 1) % h,
                F::from_bool(r == 0),
                F::from_bool(r + 1 == h),
                F::from_bool(r + 1 < h),
            );
            for (ci, &cid) in a.constraints.iter().enumerate() {
                if vals[cid] != F::ZERO && seen_cstr.insert((i, ci)) && cstr_failures.len() < 20 {
                    let row_hdr: Vec<u32> = tr.values
                        [r * a.common_width..r * a.common_width + a.common_width.min(18)]
                        .iter()
                        .map(|x| x.as_canonical_u32())
                        .collect();
                    cstr_failures.push(format!(
                        "AIR {i} cstr {ci} (node {cid}={:?}) row {r} val={:?} hdr={row_hdr:?}",
                        a.nodes[cid], vals[cid]
                    ));
                }
            }
            for it in &a.interactions {
                let cnt_raw = vals[it.count].as_canonical_u32();
                if cnt_raw == 0 {
                    continue;
                }
                active_buses.insert(it.bus);
                let p = vlean_zk_verify::transcript::BABYBEAR_MODULUS;
                let signed: i128 = if cnt_raw <= p / 2 {
                    cnt_raw as i128
                } else {
                    -((p - cnt_raw) as i128)
                };
                let key: Vec<u32> = it
                    .message
                    .iter()
                    .map(|&m| vals[m].as_canonical_u32())
                    .collect();
                *buses.entry((it.bus, key)).or_insert(0) += signed;
            }
        }
    }

    let mut unbalanced: Vec<(u16, Vec<u32>, i128)> = buses
        .into_iter()
        .filter(|(_, sum)| *sum != 0)
        .map(|((bus, key), sum)| (bus, key, sum))
        .collect();
    if !cstr_failures.is_empty() || !unbalanced.is_empty() {
        unbalanced.sort_by_key(|(b, _, _)| *b);
        let mut bus_counts: BTreeMap<u16, usize> = BTreeMap::new();
        for (b, _, _) in &unbalanced {
            *bus_counts.entry(*b).or_insert(0) += 1;
        }
        let preview: Vec<String> = unbalanced
            .iter()
            .take(15)
            .map(|(b, k, s)| format!("bus={b} sum={s} msg={k:?}"))
            .collect();
        eyre::bail!(
            "cstr_failures({}): [{}] | unbalanced_buses(total={}, by_bus={bus_counts:?}): [{}]",
            cstr_failures.len(),
            cstr_failures.join(" | "),
            unbalanced.len(),
            preview.join("; ")
        );
    }
    Ok(active_buses)
}

/// Serialized child proof input for `prove_z`.
pub struct ChildProofInput<'a> {
    pub kind: ChildKind,
    pub before: Digest,
    pub after: Digest,
    pub proof_bytes: &'a [u8],
}

/// Build the full 34-AIR public-value matrix for `Z1` or `Z`.
pub fn build_rec_public_values(key_pvs: &[F; Z_KEY_PV_LEN], stmt_pvs: &[F; 16]) -> Vec<Vec<F>> {
    let mut pvs = vec![Vec::new(); NUM_Z_REC_AIRS];
    pvs[0] = key_pvs.to_vec();
    pvs[1] = stmt_pvs.to_vec();
    pvs
}

/// Prove a `Z1` unary lift (`Z0 -> Z1`, `Identity`) from serialized `Z0` proof bytes, returning
/// `(z1_proof_bytes, [before, after])`. Uses OS randomness inside `ZkSwirlEngine::prove`.
pub fn prove_z1(
    keys: &ZFrameKeys,
    z0_vk: &ZkVerifyingKey,
    z0_before: Digest,
    z0_after: Digest,
    z0_proof_bytes: &[u8],
) -> Result<(Vec<u8>, [F; 16])> {
    validate_supported_child_vk(z0_vk, keys.vk_z1.params.k_whir)?;
    for (i, a) in z0_vk.airs.iter().enumerate() {
        let expected_pvs = if i == 1 { 16 } else { 0 };
        ensure!(
            a.num_public_values == expected_pvs,
            "Z0 AIR {i} has {} public values (expected {expected_pvs})",
            a.num_public_values
        );
    }
    let z0_digest = z0_vk.compute_digest();
    let z0_pre = z0_vk.pre_commit_digest()?;
    ensure!(
        z0_digest == keys.z1_pvs[0..DIGEST_SIZE]
            && z0_pre == keys.z1_pvs[DIGEST_SIZE..2 * DIGEST_SIZE],
        "supplied z0_vk does not match keys.z1_pvs"
    );

    let mut z0_pvs = vec![Vec::new(); z0_vk.airs.len()];
    let mut st = Vec::with_capacity(16);
    st.extend_from_slice(&z0_before);
    st.extend_from_slice(&z0_after);
    z0_pvs[1] = st;

    let pf = preflight_child_proof(0, z0_vk, true, &z0_pvs, z0_proof_bytes)?;
    let slot0 = ChildSlotInput {
        kind: ChildKind::Z0,
        vk: z0_vk,
        preflight: pf,
    };
    let (traces, stmt_pvs) = generate_all_rec_traces(
        &keys.vk_z1,
        &keys.cached_z1,
        &keys.axiom_sets,
        true,
        &keys.z1_pvs,
        &slot0,
        None,
        &ZOpWitness::Identity,
        &keys.log_heights,
    )?;
    let pvs = build_rec_public_values(&keys.z1_pvs, &stmt_pvs);
    let per_trace: Vec<(usize, AirProvingContext<vlean_zk_prove::Backend>)> = traces
        .into_iter()
        .enumerate()
        .map(|(i, m)| (i, AirProvingContext::new(vec![], m, pvs[i].clone())))
        .collect();
    let proof_bytes = ZkSwirlEngine::prove(&keys.pk_z1, ProvingContext::new(per_trace))?;
    Ok((proof_bytes, stmt_pvs))
}

/// Prove a recursive `Z` transition (`Identity`, `JoinEmpty`, `Replace`, `Rearrange`, or
/// `OpenWeaken`) over 1 or 2 serialized `Z1`/`Z` child proofs, returning
/// `(z_proof_bytes, [before, after])`.
pub fn prove_z(
    keys: &ZFrameKeys,
    child0: &ChildProofInput<'_>,
    child1: Option<&ChildProofInput<'_>>,
    op_witness: &ZOpWitness,
) -> Result<(Vec<u8>, [F; 16])> {
    let build_slot = |idx: usize, inp: &ChildProofInput<'_>| -> Result<ChildSlotInput<'_>> {
        let (vk, key_pvs) = match inp.kind {
            ChildKind::Z1 => (&keys.vk_z1, &keys.z1_pvs),
            ChildKind::Z => (&keys.vk_z, &keys.release_pvs),
            ChildKind::Z0 => eyre::bail!("Z cannot directly verify Z0; lift to Z1 first"),
        };
        let mut st = [F::ZERO; 16];
        st[0..8].copy_from_slice(&inp.before);
        st[8..16].copy_from_slice(&inp.after);
        let pvs = build_rec_public_values(key_pvs, &st);
        let pf = preflight_child_proof(idx, vk, false, &pvs, inp.proof_bytes)?;
        Ok(ChildSlotInput {
            kind: inp.kind,
            vk,
            preflight: pf,
        })
    };

    let slot0 = build_slot(0, child0)?;
    let slot1 = match child1 {
        Some(c1) => Some(build_slot(1, c1)?),
        None => None,
    };
    let (traces, stmt_pvs) = generate_all_rec_traces(
        &keys.vk_z,
        &keys.cached_z,
        &keys.axiom_sets,
        false,
        &keys.release_pvs,
        &slot0,
        slot1.as_ref(),
        op_witness,
        &keys.log_heights,
    )?;
    let pvs = build_rec_public_values(&keys.release_pvs, &stmt_pvs);
    let per_trace: Vec<(usize, AirProvingContext<vlean_zk_prove::Backend>)> = traces
        .into_iter()
        .enumerate()
        .map(|(i, m)| (i, AirProvingContext::new(vec![], m, pvs[i].clone())))
        .collect();
    let proof_bytes = ZkSwirlEngine::prove(&keys.pk_z, ProvingContext::new(per_trace))?;
    Ok((proof_bytes, stmt_pvs))
}

/// Verify a `release = 2` recursive `Z` proof against pinned `vk_z`, compiled 48-limb
/// `release_pvs` (`[z0_vk, z0_pre, z1_vk, z1_pre, z_vk, z_pre]`), and statement `[before, after]`.
pub fn verify_z(
    vk_z: &ZkVerifyingKey,
    release_pvs: &[F; Z_KEY_PV_LEN],
    before: Digest,
    after: Digest,
    proof_bytes: &[u8],
) -> Result<()> {
    let mut stmt = [F::ZERO; 16];
    stmt[0..8].copy_from_slice(&before);
    stmt[8..16].copy_from_slice(&after);
    let pvs = build_rec_public_values(release_pvs, &stmt);
    ZkSwirlEngine::verify(vk_z, &pvs, proof_bytes)
}

#[cfg(test)]
mod tests {
    use std::{path::PathBuf, time::Instant};

    use openvm_stark_backend::{
        air_builders::PartitionedAirBuilder,
        interaction::{BusIndex, InteractionBuilder},
    };
    use p3_air::AirBuilderWithPublicValues;
    use vlean_hash::tag;
    use vlean_zk_prove::salted_merkle::{os_rng, random_f};
    use vlean_zk_verify::expected_proof_bytes;

    use super::*;
    use crate::vlean_ops::{WeakenItem, WeakenTheorem};

    fn read_vm_hwm_kib() -> Option<u64> {
        let s = std::fs::read_to_string("/proc/self/status").ok()?;
        for line in s.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                return rest.split_whitespace().next()?.parse::<u64>().ok();
            }
        }
        None
    }

    fn test_standard_axioms() -> [Digest; AXIOMS] {
        [
            vlean_hash::hash_tagged(tag::ADDR_AXIOM, &[101], &[]).unwrap(),
            vlean_hash::hash_tagged(tag::ADDR_AXIOM, &[202], &[]).unwrap(),
            vlean_hash::hash_tagged(tag::ADDR_AXIOM, &[303], &[]).unwrap(),
        ]
    }

    /// Real `Z0`-shaped child circuit: AIR 0 empty PVs, AIR 1 exposes 16 statement PVs `[before, after]`,
    /// cyclic `W_wrap` constraint (`row[h_eff] == row[0]`), and balanced bus interactions.
    struct ChildKeyEmptyAir;
    impl BaseAir<F> for ChildKeyEmptyAir {
        fn width(&self) -> usize {
            1
        }
    }
    impl BaseAirWithPublicValues<F> for ChildKeyEmptyAir {}
    impl PartitionedBaseAir<F> for ChildKeyEmptyAir {}
    impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ChildKeyEmptyAir {
        fn eval(&self, b: &mut AB) {
            let v = {
                let main = b.main();
                let x = main.row_slice(0).unwrap()[0];
                x
            };
            b.assert_bool(v);
        }
    }

    struct ChildStatementWrapAir;
    impl BaseAir<F> for ChildStatementWrapAir {
        fn width(&self) -> usize {
            2
        }
    }
    impl BaseAirWithPublicValues<F> for ChildStatementWrapAir {
        fn num_public_values(&self) -> usize {
            16
        }
    }
    impl PartitionedBaseAir<F> for ChildStatementWrapAir {}
    impl<
            AB: AirBuilder<F = F>
                + AirBuilderWithPublicValues
                + InteractionBuilder
                + PartitionedAirBuilder,
        > Air<AB> for ChildStatementWrapAir
    {
        fn eval(&self, b: &mut AB) {
            let (a, c, na) = {
                let main = b.common_main();
                let loc = main.row_slice(0).unwrap();
                let nxt = main.row_slice(1).unwrap();
                (loc[0], loc[1], nxt[0])
            };
            b.when_transition().assert_eq(na, a);
            let pvs: Vec<AB::Expr> = b.public_values().iter().map(|&p| p.into()).collect();
            let sum: AB::Expr = pvs.into_iter().fold(AB::Expr::ZERO, |acc, x| acc + x);
            b.when_first_row().assert_eq(c, sum);
            let bus: BusIndex = 7;
            b.push_interaction(bus, [a.into()], AB::Expr::ONE, 1);
            b.push_interaction(bus, [a.into()], -AB::Expr::ONE, 1);
        }
    }

    fn prove_small_z0(
        pk: &ZkProvingKey,
        before: Digest,
        after: Digest,
    ) -> Result<(Vec<u8>, Vec<Vec<F>>)> {
        let mut st_pv = Vec::with_capacity(16);
        st_pv.extend_from_slice(&before);
        st_pv.extend_from_slice(&after);
        let pv_sum: F = st_pv.iter().copied().sum();
        let t0 = RowMajorMatrix::new(vec![F::ONE; 4], 1);
        let t1 = RowMajorMatrix::new(
            vec![
                F::from_u32(7),
                pv_sum,
                F::from_u32(7),
                F::ZERO,
                F::from_u32(7),
                F::ZERO,
                F::from_u32(7),
                F::ZERO,
            ],
            2,
        );
        let pvs = vec![vec![], st_pv.clone()];
        let proof = ZkSwirlEngine::prove(
            pk,
            ProvingContext::new(vec![
                (0, AirProvingContext::new(vec![], t0, vec![])),
                (1, AirProvingContext::new(vec![], t1, st_pv)),
            ]),
        )?;
        Ok((proof, pvs))
    }

    #[test]
    fn test_real_embedded_z0_key_34air_exact_fixed_point() {
        let key_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../vlean-verify/src/release/z0_key.bin");
        let bytes = std::fs::read(&key_path).expect("read embedded z0_key.bin");
        let mut z0_vk: ZkVerifyingKey =
            bincode::deserialize(&bytes).expect("deserialize z0_key.bin");
        // Z0's 45-AIR circuit is unchanged in vlean-z0-2; allow validating against the
        // pre-regeneration z0_key.bin fixture until release 1 key regeneration lands.
        z0_vk.codec_version = vlean_zk_verify::CODEC_VERSION;
        let axioms = test_standard_axioms();

        let keys = ZFrameKeys::generate(
            &z0_vk,
            &axioms,
            &DEFAULT_Z_REC_LOG_HEIGHTS,
            DEFAULT_Z_REC_LOG_FINAL,
        )
        .expect("fixed point");

        let count_active = |m: &RowMajorMatrix<F>| -> usize {
            let w = m.width();
            (0..m.height())
                .filter(|&r| m.values[r * w..r * w + 7].iter().any(|&v| v != F::ZERO))
                .count()
        };
        let z1_sched_rows = count_active(&keys.cached_z1);
        let z_sched_rows = count_active(&keys.cached_z);
        let z_proof_bytes = expected_proof_bytes(&keys.vk_z).expect("proof bytes");
        let z_live_interactions: u128 = keys
            .vk_z
            .airs
            .iter()
            .map(|a| (a.live_height as u128) * (a.interactions.len() as u128))
            .sum();
        let sched_cap = 1usize << DEFAULT_Z_REC_LOG_HEIGHTS[SCHEDULE_DAG_AIR_IDX];
        eprintln!(
            "[V2 34-AIR FIXED POINT] Z0(45 AIRs)->Z1 schedule={z1_sched_rows}/{sched_cap}, \
             Z1/Z(34 AIRs)->Z schedule={z_sched_rows}/{sched_cap}, \
             m_stack={} log_final={} queries={:?}, \
             widths=({},{},{}), proof_bytes={z_proof_bytes} ({:.3} MiB), \
             z_live_interactions={z_live_interactions}",
            keys.vk_z.params.m_stack,
            keys.vk_z.params.log_final,
            keys.vk_z.params.round_queries,
            keys.vk_z.main_layout.width,
            keys.vk_z.pre_layout.width,
            keys.vk_z.fr_layout.width,
            z_proof_bytes as f64 / (1024.0 * 1024.0),
        );
        assert_eq!(keys.vk_z.airs.len(), NUM_Z_REC_AIRS);
        assert!(z1_sched_rows <= sched_cap && z_sched_rows <= sched_cap);

        // Compute exact worst-case working row budgets for ALL 34 AIRs on BOTH 1 real Z0 child
        // AND 2 real 100-bit Z children so DEFAULT_Z_REC_LOG_HEIGHTS is verified capacity-safe!
        let check_capacity = |label: &str,
                              child_vk: &ZkVerifyingKey,
                              count: usize,
                              sched_rows: usize| {
            let p = &child_vk.params;
            let num_r = p.num_whir_rounds();
            let k = p.k_whir;
            let final_len = 1usize << p.log_final;
            let t = num_r * k;
            let total_masks = p.sumcheck_mask_lens().len() + (num_r - 1);
            let main_w = child_vk.main_layout.width;
            let pre_w = child_vk.pre_layout.width;
            let fr_w = child_vk.fr_layout.width;

            let logup_groups_rows: usize = child_vk
                .airs
                .iter()
                .map(|a| {
                    if a.logup_groups.is_empty() {
                        1
                    } else {
                        a.logup_groups
                            .iter()
                            .map(|g| g.interaction_indices.len())
                            .sum::<usize>()
                    }
                })
                .sum();
            let logup_msg_rows: usize = child_vk
                .airs
                .iter()
                .flat_map(|a| a.interactions.iter().map(|it| it.message.len().max(1)))
                .sum();
            let air_fold_rows: usize = child_vk
                .airs
                .iter()
                .map(|a| a.constraints.len().max(1))
                .sum();
            let wrap_dedup_rows: usize = {
                let mut set = std::collections::BTreeSet::new();
                for a in &child_vk.airs {
                    if a.need_rot {
                        set.insert((a.log_height, a.effective_live_height));
                    }
                }
                set.into_iter().map(|(lh, _)| lh).sum()
            };
            let eq_poly_rows: usize = {
                let eq_r: usize = child_vk.airs.iter().map(|a| a.log_height).sum();
                let mut hi_set = std::collections::BTreeSet::new();
                let mut lo_set = std::collections::BTreeSet::new();
                for l in [
                    &child_vk.main_layout,
                    &child_vk.pre_layout,
                    &child_vk.fr_layout,
                ] {
                    for &(_, _, s) in &l.sorted_cols {
                        lo_set.insert(s.log_height);
                        if s.log_height < p.m_stack {
                            hi_set.insert((s.log_height, s.row_idx));
                        }
                    }
                }
                let eq_hi: usize = hi_set.into_iter().map(|(lh, _)| p.m_stack - lh).sum();
                let eq_lo: usize = lo_set.into_iter().sum();
                let eq_suf = final_len * p.log_final;
                eq_r + eq_hi + eq_lo + t + eq_suf
            };
            let stack_q_rows = child_vk.main_layout.sorted_cols.len()
                + child_vk.pre_layout.sorted_cols.len()
                + child_vk.fr_layout.sorted_cols.len();
            let blinded_rows: usize = final_len
                + p.round_queries.iter().sum::<usize>()
                + 8 * p.n_max
                + 3 * p.m_stack
                + 3 * t
                + (num_r - 1)
                + total_masks * p.mask_queries;
            let mut cov_rows = 8 * p.n_max + 3 * p.m_stack + 3 * t;
            for r in 0..(num_r - 1) {
                let q = p.round_queries[r];
                cov_rows += (1 + q) * final_len; // W_final
                cov_rows += (q + 1) + q * q; // switch_mask
            }
            let target_rows = cov_rows + final_len + 8 * p.n_max + 3 * p.m_stack + 3 * t;
            let spot_rows: usize = {
                let src = p.round_queries[num_r - 1]
                    * (final_len + p.round_queries[num_r - 1]).div_ceil(4);
                let mut m = 0usize;
                for &ml in &p.sumcheck_mask_lens() {
                    m += (ml + p.mask_queries).div_ceil(4);
                }
                for r in 0..(num_r - 1) {
                    m += (p.round_queries[r] + 1 + p.mask_queries).div_ceil(4);
                }
                src + p.mask_queries * m
            };
            let fold_rows: usize = p.round_queries.iter().sum::<usize>() * ((1 << k) - 1);
            let mut merkle_rows = 0usize;
            let mut merkle_std_compressions = 0usize;
            let mut merkle_salt_compressions = 0usize;
            let mut sponge_rows = 0usize;
            let mut log_rs = p.m_stack + p.log_blowup;
            // Round 0: 3 commits (main salted, pre unsalted, fr salted)
            let d0 = log_rs - k;
            let r0_std = ((1 << k) - 1 + d0) + ((1 << k) - 1 + d0) + ((1 << k) - 1 + d0);
            let r0_salt = 2usize;
            merkle_std_compressions += p.round_queries[0] * r0_std;
            merkle_salt_compressions += p.round_queries[0] * r0_salt;
            merkle_rows += p.round_queries[0] * (r0_std + r0_salt + 3);
            sponge_rows += p.round_queries[0]
                * (1 << k)
                * (main_w.div_ceil(8) + pre_w.div_ceil(8) + fr_w.div_ceil(8));
            for r in 1..num_r {
                log_rs -= 1;
                let dr = log_rs - k;
                let rc_std = (1 << k) - 1 + dr;
                merkle_std_compressions += p.round_queries[r] * rc_std;
                merkle_salt_compressions += p.round_queries[r];
                merkle_rows += p.round_queries[r] * (rc_std + 2);
                sponge_rows += p.round_queries[r] * (1 << k);
            }
            // BaseCase fresh_main + fresh_masks + carried_masks
            let dfin = log_rs - k;
            merkle_std_compressions += p.round_queries[num_r - 1] * dfin;
            merkle_salt_compressions += p.round_queries[num_r - 1];
            merkle_rows += p.round_queries[num_r - 1] * (1 + dfin + 1);
            sponge_rows += p.round_queries[num_r - 1];
            let num_mask_trees = 1 + (num_r - 1);
            merkle_std_compressions += p.mask_queries * (1 + num_mask_trees) * p.log_mask_domain;
            merkle_salt_compressions += p.mask_queries * (1 + num_mask_trees);
            merkle_rows += p.mask_queries * (1 + num_mask_trees) * (1 + p.log_mask_domain + 1);
            sponge_rows += p.mask_queries
                * ((D_EF * total_masks).div_ceil(8)
                    + (D_EF * p.sumcheck_mask_lens().len()).div_ceil(8)
                    + (num_r - 1));
            // Exact deterministic upper-level Merkle dedup: level j from root has <= 2^j nodes.
            let tree_dedup = |q: usize, depth: usize| -> usize {
                (0..depth)
                    .map(|j| {
                        if j < 30 {
                            q.saturating_sub(1usize << j)
                        } else {
                            0
                        }
                    })
                    .sum()
            };
            let mut merkle_dedup = 3 * tree_dedup(p.round_queries[0], d0);
            let mut d_cur = d0;
            for r in 1..num_r {
                d_cur -= 1;
                merkle_dedup += tree_dedup(p.round_queries[r], d_cur);
            }
            merkle_dedup += tree_dedup(p.round_queries[num_r - 1], dfin);
            merkle_dedup += (1 + num_mask_trees) * tree_dedup(p.mask_queries, p.log_mask_domain);

            let open_rows: usize = child_vk
                .airs
                .iter()
                .map(|a| {
                    let rm = if a.need_rot { 2 } else { 1 };
                    a.common_width * rm + a.pre_width() * rm + 4 * a.logup_groups.len()
                })
                .sum();
            let pub_pv_limbs = child_vk.public_pv_limb_count();
            let pub_pad_len = public_stmt_trailer_pad(pub_pv_limbs);
            let pad_rows = (2 + pub_pad_len).div_ceil(D_EF);
            let header_rows = 4 + pub_pv_limbs + pad_rows + 4 + 8 + p.n_max + 6 + open_rows + 8;

            // Exact TranscriptAir row & permutation count matching `preflight_child_proof` (v2)!
            let (tx_rows, tx_perms) = {
                let mut ops: Vec<bool> = Vec::new();
                let obs_n =
                    |ops: &mut Vec<bool>, n: usize| ops.extend(std::iter::repeat_n(false, n));
                let smp_n =
                    |ops: &mut Vec<bool>, n: usize| ops.extend(std::iter::repeat_n(true, n));
                let pow_n = |ops: &mut Vec<bool>, bits: usize| {
                    if bits > 0 {
                        ops.push(false);
                        ops.push(true);
                    }
                };
                // Phase 0: PublicStmt (16 + L_pv + 2 + pad) + transcript_salt (8) + common_main_commit (8)
                obs_n(&mut ops, 16 + pub_pv_limbs + 2 + pub_pad_len + 16);
                // Phase 1: LogUp PoW, alpha, beta, fraction_commit, sumcheck_masks_commit
                pow_n(&mut ops, p.logup_pow_bits);
                smp_n(&mut ops, 2 * D_EF);
                obs_n(&mut ops, 16);
                // Phase 2: Libra ZeroCheck
                smp_n(&mut ops, (p.n_max + 4) * D_EF);
                obs_n(&mut ops, D_EF);
                smp_n(&mut ops, D_EF);
                for _ in 0..p.n_max {
                    obs_n(&mut ops, S_DEG * D_EF);
                    smp_n(&mut ops, D_EF);
                }
                obs_n(&mut ops, open_rows * D_EF);
                // Phase 3: Stacking sumcheck & openings
                smp_n(&mut ops, 3 * D_EF);
                obs_n(&mut ops, D_EF);
                smp_n(&mut ops, D_EF);
                for _ in 0..p.m_stack {
                    obs_n(&mut ops, 2 * D_EF);
                    smp_n(&mut ops, D_EF);
                }
                obs_n(&mut ops, (main_w + pre_w + fr_w) * D_EF);
                pow_n(&mut ops, p.mu_pow_bits);
                smp_n(&mut ops, D_EF);
                // Phase 4: WHIR rounds
                for r in 0..num_r {
                    obs_n(&mut ops, D_EF);
                    smp_n(&mut ops, D_EF);
                    for _ in 0..k {
                        obs_n(&mut ops, 2 * D_EF);
                        pow_n(&mut ops, p.folding_pow_bits);
                        smp_n(&mut ops, D_EF);
                    }
                    if r + 1 < num_r {
                        obs_n(&mut ops, 16);
                        smp_n(&mut ops, D_EF);
                        obs_n(&mut ops, D_EF);
                        pow_n(&mut ops, p.query_pow_bits);
                        smp_n(&mut ops, p.round_queries[r]);
                        smp_n(&mut ops, D_EF);
                    }
                }
                // Phase 5: BaseCase
                smp_n(&mut ops, D_EF);
                obs_n(&mut ops, 16 + D_EF);
                smp_n(&mut ops, D_EF);
                obs_n(&mut ops, blinded_rows * D_EF);
                pow_n(&mut ops, p.base_pow_bits);
                smp_n(&mut ops, p.round_queries[num_r - 1]);
                smp_n(&mut ops, p.mask_queries);

                // Count rate-8 same-direction segments and permutations exactly as TranscriptAir does
                let mut seg_dirs: Vec<bool> = Vec::new();
                let mut i = 0usize;
                while i < ops.len() {
                    let dir = ops[i];
                    let mut len = 0usize;
                    while i < ops.len() && ops[i] == dir && len < 8 {
                        i += 1;
                        len += 1;
                    }
                    seg_dirs.push(dir);
                }
                let perms = seg_dirs.windows(2).filter(|w| !(w[0] && !w[1])).count();
                (seg_dirs.len(), perms)
            };
            let stmt_p2_extra = match (count, label.contains("Rearrange")) {
                (2, _) => 2,
                (1, true) => 2 * (64 * 32 + 64), // 64 depth-32 paths + 64 branches = 4,224 compressions
                _ => 0,
            };
            let p2_std_upper =
                count * (sponge_rows + merkle_std_compressions - merkle_dedup) + stmt_p2_extra;
            let p2_tx_upper = count * tx_perms;
            let p2_salt_upper = count * merkle_salt_compressions;
            let mut driver_rows = 4
                + 8 * p.n_max
                + 3 * p.m_stack
                + num_r * (2 + 3 * k)
                + 9
                + final_len
                + p.round_queries[num_r - 1] * (1 << k)
                + p.mask_queries * total_masks;
            for r in 0..(num_r - 1) {
                let sq = p.m_stack - (r + 1) * k;
                driver_rows += 8 + sq + p.round_queries[r] * ((1 << k) + sq) + 1;
            }
            let exp_rows = 32
                * (p.round_queries.iter().sum::<usize>()
                    + p.mask_queries
                    + 2
                    + 2
                    + num_r * k
                    + (num_r - 1)
                    + 1);

            let req: [(usize, &str, usize); 26] = [
                (4, "Poseidon2(P_std)", p2_std_upper),
                (5, "Transcript", count * tx_rows),
                (6, "ExpBitsLen", count * exp_rows),
                (9, "WhirFolding", count * fold_rows),
                (10, "SaltedMerkle", count * merkle_rows),
                (11, "LeafSponge", count * sponge_rows),
                (12, "LogUpGroup", count * logup_groups_rows),
                (13, "LogUpMsg", count * logup_msg_rows),
                (14, "AirClaimFold", count * air_fold_rows),
                (15, "LibraZC", count * p.n_max),
                (16, "StackingSC", count * p.m_stack),
                (17, "EqWrap(dedup)", count * wrap_dedup_rows),
                (18, "EqPoly", count * eq_poly_rows),
                (19, "StackingQ", count * stack_q_rows),
                (20, "BlindedCoeff", count * blinded_rows),
                (21, "Covector", count * cov_rows),
                (22, "Target", count * target_rows),
                (23, "SpotCheck", count * spot_rows),
                (24, "WhirSC", count * t),
                (25, "HeaderOpen", count * header_rows),
                (26, "WhirDriver", count * driver_rows),
                (30, "ZItem(64+EMPTY)", 65 + 64),
                (31, "ZPath(64xd32)", 64 * (32 + 1)),
                (32, "Poseidon2(P_tx)", p2_tx_upper),
                (33, "Poseidon2(P_salt)", p2_salt_upper),
                (3, "SchedDag", sched_rows),
            ];
            let mut overflows = Vec::new();
            for (idx, name, needed) in req {
                let cap = 1usize << DEFAULT_Z_REC_LOG_HEIGHTS[idx];
                if needed > cap {
                    overflows.push(format!(
                        "AIR {idx} ({name}): needed {needed} > cap {cap} (2^{})",
                        DEFAULT_Z_REC_LOG_HEIGHTS[idx]
                    ));
                }
            }
            eprintln!("[2C CAPACITY {label}] overflows={overflows:?}");
            for (idx, name, needed) in req {
                let cap = 1usize << DEFAULT_Z_REC_LOG_HEIGHTS[idx];
                if needed * 2 > cap {
                    eprintln!(
                        "  AIR {idx:2} ({name:16}): {needed:7} / {cap:7} (2^{})",
                        DEFAULT_Z_REC_LOG_HEIGHTS[idx]
                    );
                }
            }
            assert!(
                overflows.is_empty(),
                "DEFAULT_Z_REC_LOG_HEIGHTS capacity overflow for {label}: {overflows:?}"
            );
        };
        check_capacity("1x Z0 -> Z1 (Identity)", &z0_vk, 1, z1_sched_rows);
        check_capacity("1x Z -> Z (Rearrange 64xd32)", &keys.vk_z, 1, z_sched_rows);
        check_capacity("2x Z -> Z (JoinEmpty)", &keys.vk_z, 2, z_sched_rows);
    }

    #[test]
    fn test_end_to_end_real_recursive_proof_chain_and_all_ops() {
        let mut rng = os_rng().expect("os rng");
        let axioms = test_standard_axioms();
        let axiom_sets = compute_axiom_sets(&axioms).expect("axiom_sets");

        // 1. Keygen a small Z0-shaped child circuit with nonzero PoW grinding (exercises PoW buses too!)
        let child_circuit = Circuit {
            airs: vec![Arc::new(ChildKeyEmptyAir), Arc::new(ChildStatementWrapAir)],
            log_heights: vec![2, 2],
            cached: vec![],
        };
        let (mut child_pk, mut child_vk) =
            ZkSwirlEngine::keygen_with_log_final(&child_circuit, 5).expect("child keygen");
        // Keep query counts compact for rapid CI test runtime while exercising full multi-round WHIR + PoW!
        child_pk.vk.params.logup_pow_bits = 2;
        child_pk.vk.params.mu_pow_bits = 2;
        child_pk.vk.params.folding_pow_bits = 2;
        child_pk.vk.params.query_pow_bits = 2;
        child_pk.vk.params.base_pow_bits = 2;
        let child_nr = child_pk.vk.params.num_whir_rounds();
        child_pk.vk.params.round_queries = vec![4; child_nr];
        child_pk.vk.params.mask_queries = 4;
        child_vk.params = child_pk.vk.params.clone();

        // Compact 34-AIR heights fitting 2 recursive 34-AIR children for this fast-test profile:
        let test_log_heights: [usize; NUM_Z_REC_AIRS] = [
            0,  // 0: ZKeyAir
            0,  // 1: ZStatementAir
            0,  // 2: UnsetPvsAir
            16, // 3: CachedScheduleDagAir (65,536 — holds 34-AIR schedule)
            15, // 4: Poseidon2Air P_std (32,768)
            14, // 5: TranscriptAir P_tx (16,384)
            12, // 6: ExpBitsLenAir (4,096)
            5,  // 7: PowerCheckerAir<2, 32> (32)
            8,  // 8: RangeCheckerAir<8> (256)
            10, // 9: ZkWhirFoldingAir (1,024)
            14, // 10: SaltedMerkleVerifyAir (16,384)
            14, // 11: LeafSpongeAir (16,384)
            11, // 12: CommittedLogUpGroupAir (2,048)
            13, // 13: ZkLogUpMsgEvalAir (8,192)
            14, // 14: ZkAirClaimFoldAir (16,384)
            6,  // 15: LibraZeroCheckAir (64)
            6,  // 16: StackingMaskedSumcheckAir (64)
            10, // 17: EqWrapBaseAir (1,024)
            16, // 18: EqPolyAir (65,536 — holds eq_r + eq_hi + eq_lo + prefix + eq_suffix for 2 children)
            13, // 19: ZkStackingQAir (8,192)
            12, // 20: BlindedCoeffTableAir (4,096)
            14, // 21: BaseCaseCovectorAir (16,384)
            14, // 22: BaseCaseTargetAir (16,384)
            14, // 23: BaseCaseSpotCheckAir (16,384)
            5,  // 24: ZkWhirSumcheckAir (32)
            14, // 25: ZkHeaderAndOpeningsAir (16,384)
            13, // 26: ZkWhirDriverAir (8,192)
            4,  // 27: ZBranchAir (16)
            4,  // 28: ZEntryAir (16)
            4,  // 29: ZCopyAir (16)
            5,  // 30: ZItemAir (32)
            7,  // 31: ZPathAir (128)
            13, // 32: Poseidon2Air P_tx (8,192)
            9,  // 33: Poseidon2Air P_salt (512)
        ];

        // Generate paired (Z1, Z) fixed-point keys; reduce recursive test query counts for fast CPU runtime
        let mut keys =
            ZFrameKeys::generate(&child_vk, &axioms, &test_log_heights, 6).expect("rec keys");
        let patch_fast_params = |pk: &mut ZkProvingKey, vk: &mut ZkVerifyingKey| {
            pk.vk.params.logup_pow_bits = 2;
            pk.vk.params.mu_pow_bits = 2;
            pk.vk.params.folding_pow_bits = 2;
            pk.vk.params.query_pow_bits = 2;
            pk.vk.params.base_pow_bits = 2;
            let nr = pk.vk.params.num_whir_rounds();
            pk.vk.params.round_queries = vec![4; nr];
            pk.vk.params.mask_queries = 4;
            vk.params = pk.vk.params.clone();
        };
        patch_fast_params(&mut keys.pk_z1, &mut keys.vk_z1);
        patch_fast_params(&mut keys.pk_z, &mut keys.vk_z);
        // Recompute cached schedules & release_pvs after test param override so fixed point stays exact!
        let cached_z1 =
            encode_schedule(&child_vk, true, test_log_heights[SCHEDULE_DAG_AIR_IDX]).unwrap();
        let circuit_z1 = Circuit {
            airs: build_z_rec_airs(child_vk.params.k_whir, axiom_sets),
            log_heights: test_log_heights.to_vec(),
            cached: vec![(SCHEDULE_DAG_AIR_IDX, cached_z1.clone())],
        };
        let (mut pk_z1, mut vk_z1) = ZkSwirlEngine::keygen_with_log_final(&circuit_z1, 6).unwrap();
        patch_fast_params(&mut pk_z1, &mut vk_z1);
        let cached_z =
            encode_schedule(&vk_z1, false, test_log_heights[SCHEDULE_DAG_AIR_IDX]).unwrap();
        let circuit_z = Circuit {
            airs: build_z_rec_airs(child_vk.params.k_whir, axiom_sets),
            log_heights: test_log_heights.to_vec(),
            cached: vec![(SCHEDULE_DAG_AIR_IDX, cached_z.clone())],
        };
        let (mut pk_z, mut vk_z) = ZkSwirlEngine::keygen_with_log_final(&circuit_z, 6).unwrap();
        patch_fast_params(&mut pk_z, &mut vk_z);
        let release_pvs = release_key_pvs(&child_vk, &vk_z1, &vk_z).unwrap();
        let mut z1_pvs = [F::ZERO; Z_KEY_PV_LEN];
        z1_pvs[0..16].copy_from_slice(&release_pvs[0..16]);
        let keys = ZFrameKeys {
            pk_z1,
            vk_z1,
            cached_z1,
            pk_z,
            vk_z,
            cached_z,
            axiom_sets,
            log_heights: test_log_heights,
            release_pvs,
            z1_pvs,
        };

        // Construct concrete theorem leaves for OpenWeaken & Rearrange tests!
        let empty = vlean_hash::empty();
        let universes = 2u64;
        let name: Digest = core::array::from_fn(|_| random_f(&mut rng));
        let ty: Digest = core::array::from_fn(|_| random_f(&mut rng));
        let thm_addr = vlean_hash::hash_tagged(tag::ADDR_THM, &[universes], &[name, ty]).unwrap();
        let thm_info = vlean_hash::hash_tagged(tag::INFO_THM, &[universes], &[ty]).unwrap();
        let thm_leaf_narrow =
            vlean_hash::leaf(&vlean_hash::core(&thm_addr, &thm_info, &axiom_sets[0b001]));
        let copy_leaf: Digest = core::array::from_fn(|_| random_f(&mut rng));
        let tree_a = vlean_hash::node(&thm_leaf_narrow, &copy_leaf);
        let leaf_b: Digest = core::array::from_fn(|_| random_f(&mut rng));

        // 2. Prove two Z0 proofs:
        //    - Z0_a: EMPTY -> tree_a
        //    - Z0_b: EMPTY -> leaf_b
        //    - Z0_c: tree_a -> leaf_b (for Replace!)
        let (z0_a_bytes, _) = prove_small_z0(&child_pk, empty, tree_a).expect("z0_a");
        let (z0_b_bytes, _) = prove_small_z0(&child_pk, empty, leaf_b).expect("z0_b");
        let (z0_c_bytes, _) = prove_small_z0(&child_pk, tree_a, leaf_b).expect("z0_c");

        // 3. First verify ALL 34 AIRs & active buses balance BEFORE proving Z1_a!
        let mut z0_a_pvs = vec![vec![], Vec::with_capacity(16)];
        z0_a_pvs[1].extend_from_slice(&empty);
        z0_a_pvs[1].extend_from_slice(&tree_a);
        let pf_a = preflight_child_proof(0, &child_vk, true, &z0_a_pvs, &z0_a_bytes).expect("pf_a");
        let (tr_z1_a, st_z1_a) = generate_all_rec_traces(
            &keys.vk_z1,
            &keys.cached_z1,
            &keys.axiom_sets,
            true,
            &keys.z1_pvs,
            &ChildSlotInput {
                kind: ChildKind::Z0,
                vk: &child_vk,
                preflight: pf_a,
            },
            None,
            &ZOpWitness::Identity,
            &keys.log_heights,
        )
        .expect("traces z1_a");
        let mut all_active_buses = check_all_constraints_and_buses(
            &keys.vk_z1,
            &keys.cached_z1,
            &tr_z1_a,
            &build_rec_public_values(&keys.z1_pvs, &st_z1_a),
        )
        .expect("ALL 34 AIR constraints & active buses must balance on Z0 -> Z1!");

        // 4. REAL end-to-end `prove_z1`: Z0_a -> Z1_a, Z0_b -> Z1_b, Z0_c -> Z1_c
        let t0 = Instant::now();
        let (z1_a_bytes, _) =
            prove_z1(&keys, &child_vk, empty, tree_a, &z0_a_bytes).expect("prove_z1 a");
        let z1_secs = t0.elapsed().as_secs_f64();
        ZkSwirlEngine::verify(
            &keys.vk_z1,
            &build_rec_public_values(&keys.z1_pvs, &st_z1_a),
            &z1_a_bytes,
        )
        .expect("verify Z1_a");
        let (z1_b_bytes, _) =
            prove_z1(&keys, &child_vk, empty, leaf_b, &z0_b_bytes).expect("prove_z1 b");
        let (z1_c_bytes, _) =
            prove_z1(&keys, &child_vk, tree_a, leaf_b, &z0_c_bytes).expect("prove_z1 c");

        let c_z1_a = ChildProofInput {
            kind: ChildKind::Z1,
            before: empty,
            after: tree_a,
            proof_bytes: &z1_a_bytes,
        };
        let c_z1_b = ChildProofInput {
            kind: ChildKind::Z1,
            before: empty,
            after: leaf_b,
            proof_bytes: &z1_b_bytes,
        };
        let c_z1_c = ChildProofInput {
            kind: ChildKind::Z1,
            before: tree_a,
            after: leaf_b,
            proof_bytes: &z1_c_bytes,
        };

        // 5. Z1 -> Z (`OpenWeaken`: widens thm_leaf_narrow from 0b001 to 0b101 + copies copy_leaf!)
        let weaken_items = vec![
            WeakenItem::Theorem(WeakenTheorem {
                universes,
                name,
                ty,
                incoming_bits: 0b001,
                permitted_bits: 0b101,
            }),
            WeakenItem::Copy(copy_leaf),
            WeakenItem::Branch,
        ];
        let expected_widened = vlean_hash::node(
            &vlean_hash::leaf(&vlean_hash::core(&thm_addr, &thm_info, &axiom_sets[0b101])),
            &copy_leaf,
        );
        let t1 = Instant::now();
        let (z_weaken_bytes, st_weaken) =
            prove_z(&keys, &c_z1_a, None, &ZOpWitness::OpenWeaken(weaken_items))
                .expect("prove_z OpenWeaken");
        let z_unary_secs = t1.elapsed().as_secs_f64();
        assert_eq!(&st_weaken[0..8], &empty);
        assert_eq!(&st_weaken[8..16], &expected_widened);
        verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            expected_widened,
            &z_weaken_bytes,
        )
        .expect("verify_z OpenWeaken");

        // 6. Z1 -> Z (`Rearrange`: builds node(EMPTY, copy_leaf) via depth-1 Merkle path into tree_a!)
        let rearr_tree = RearrangeTree::Branch(
            Box::new(RearrangeTree::Empty),
            Box::new(RearrangeTree::Open {
                leaf: copy_leaf,
                path: vec![(thm_leaf_narrow, true)],
            }),
        );
        let expected_rearr = vlean_hash::node(&empty, &copy_leaf);
        let (z_rearr_bytes, st_rearr) =
            prove_z(&keys, &c_z1_a, None, &ZOpWitness::Rearrange(rearr_tree))
                .expect("prove_z Rearrange");
        assert_eq!(&st_rearr[8..16], &expected_rearr);
        verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            expected_rearr,
            &z_rearr_bytes,
        )
        .expect("verify_z Rearrange");

        // 7. (Z1, Z1) -> Z (`JoinEmpty` AND `Replace`)
        let t2 = Instant::now();
        let (z_join_bytes, st_join) =
            prove_z(&keys, &c_z1_a, Some(&c_z1_b), &ZOpWitness::JoinEmpty)
                .expect("prove_z JoinEmpty (Z1, Z1)");
        let z_bin_secs = t2.elapsed().as_secs_f64();
        let expected_join = vlean_hash::node(&tree_a, &leaf_b);
        assert_eq!(&st_join[0..8], &empty);
        assert_eq!(&st_join[8..16], &expected_join);
        verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            expected_join,
            &z_join_bytes,
        )
        .expect("verify_z JoinEmpty (Z1, Z1)");

        let (z_rep_bytes, st_rep) = prove_z(&keys, &c_z1_a, Some(&c_z1_c), &ZOpWitness::Replace)
            .expect("prove_z Replace (Z1, Z1)");
        assert_eq!(&st_rep[0..8], &empty);
        assert_eq!(&st_rep[8..16], &leaf_b);
        verify_z(&keys.vk_z, &keys.release_pvs, empty, leaf_b, &z_rep_bytes)
            .expect("verify_z Replace (Z1, Z1)");

        // 8. Mixed (Z, Z1) -> Z, Mixed (Z1, Z) -> Z, AND Homogeneous (Z, Z) -> Z!
        let c_z_weaken = ChildProofInput {
            kind: ChildKind::Z,
            before: empty,
            after: expected_widened,
            proof_bytes: &z_weaken_bytes,
        };
        let c_z_rearr = ChildProofInput {
            kind: ChildKind::Z,
            before: empty,
            after: expected_rearr,
            proof_bytes: &z_rearr_bytes,
        };
        let (z_mix_zz1, _) = prove_z(&keys, &c_z_weaken, Some(&c_z1_b), &ZOpWitness::JoinEmpty)
            .expect("prove_z mixed (Z, Z1)");
        verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            vlean_hash::node(&expected_widened, &leaf_b),
            &z_mix_zz1,
        )
        .expect("verify_z mixed (Z, Z1)");

        let (z_mix_z1z, _) = prove_z(&keys, &c_z1_b, Some(&c_z_rearr), &ZOpWitness::JoinEmpty)
            .expect("prove_z mixed (Z1, Z)");
        verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            vlean_hash::node(&leaf_b, &expected_rearr),
            &z_mix_z1z,
        )
        .expect("verify_z mixed (Z1, Z)");

        let (z_hom_zz, _) = prove_z(&keys, &c_z_weaken, Some(&c_z_rearr), &ZOpWitness::JoinEmpty)
            .expect("prove_z homogeneous (Z, Z)");
        verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            vlean_hash::node(&expected_widened, &expected_rearr),
            &z_hom_zz,
        )
        .expect("verify_z homogeneous (Z, Z)");

        // 8b. Direct constraint & active-bus union check across OpenWeaken, Rearrange, and mixed
        //     binary (Z, Z1) JoinEmpty -> assert ALL 54 active buses ({0..=52, 55}) are exercised
        //     and balanced! Also record actual distinct Poseidon2 inputs on the binary trace.
        let check_z_op = |c0: &ChildProofInput<'_>,
                          c1: Option<&ChildProofInput<'_>>,
                          op: &ZOpWitness|
         -> (std::collections::BTreeSet<u16>, usize) {
            let make_slot = |idx: usize, inp: &ChildProofInput<'_>| -> ChildSlotInput<'_> {
                let (vk, kp) = match inp.kind {
                    ChildKind::Z1 => (&keys.vk_z1, &keys.z1_pvs),
                    ChildKind::Z => (&keys.vk_z, &keys.release_pvs),
                    ChildKind::Z0 => unreachable!(),
                };
                let mut st = [F::ZERO; 16];
                st[0..8].copy_from_slice(&inp.before);
                st[8..16].copy_from_slice(&inp.after);
                let pvs = build_rec_public_values(kp, &st);
                let pf = preflight_child_proof(idx, vk, false, &pvs, inp.proof_bytes).unwrap();
                ChildSlotInput {
                    kind: inp.kind,
                    vk,
                    preflight: pf,
                }
            };
            let s0 = make_slot(0, c0);
            let s1 = c1.map(|c| make_slot(1, c));
            let (tr, st) = generate_all_rec_traces(
                &keys.vk_z,
                &keys.cached_z,
                &keys.axiom_sets,
                false,
                &keys.release_pvs,
                &s0,
                s1.as_ref(),
                op,
                &keys.log_heights,
            )
            .expect("generate traces for bus audit");
            let p2_mat = &tr[4];
            let p2_w = p2_mat.width();
            // Last 2 columns of Poseidon2Air are `permute_mult` and `compress_mult`.
            let p2_active = (0..p2_mat.height())
                .filter(|&r| {
                    let row = &p2_mat.values[r * p2_w..(r + 1) * p2_w];
                    row[p2_w - 2] != F::ZERO || row[p2_w - 1] != F::ZERO
                })
                .count();
            let active = check_all_constraints_and_buses(
                &keys.vk_z,
                &keys.cached_z,
                &tr,
                &build_rec_public_values(&keys.release_pvs, &st),
            )
            .expect("all constraints & buses must balance");
            (active, p2_active)
        };
        let (b_weaken, _) = check_z_op(
            &c_z1_a,
            None,
            &ZOpWitness::OpenWeaken(vec![
                WeakenItem::Theorem(WeakenTheorem {
                    universes,
                    name,
                    ty,
                    incoming_bits: 0b001,
                    permitted_bits: 0b101,
                }),
                WeakenItem::Copy(copy_leaf),
                WeakenItem::Branch,
            ]),
        );
        let (b_rearr, _) = check_z_op(
            &c_z1_a,
            None,
            &ZOpWitness::Rearrange(RearrangeTree::Branch(
                Box::new(RearrangeTree::Empty),
                Box::new(RearrangeTree::Open {
                    leaf: copy_leaf,
                    path: vec![(thm_leaf_narrow, true)],
                }),
            )),
        );
        let (b_mix_bin, p2_mix_bin_rows) =
            check_z_op(&c_z_weaken, Some(&c_z1_b), &ZOpWitness::JoinEmpty);
        all_active_buses.extend(b_weaken);
        all_active_buses.extend(b_rearr);
        all_active_buses.extend(b_mix_bin);
        let expected_all_buses: std::collections::BTreeSet<u16> =
            (0..=52u16).chain(std::iter::once(55u16)).collect();
        assert_eq!(
            all_active_buses, expected_all_buses,
            "all 54 active buses ({{0..=52, 55}}) must be exercised and balanced, with isolated unused ports {{53, 54}} empty"
        );

        // 9. Negative tamper tests!
        // 9a. Forged statement (wrong `after` root) rejected by verify_z
        assert!(verify_z(&keys.vk_z, &keys.release_pvs, empty, leaf_b, &z_hom_zz).is_err());
        // 9b. Swapped key PVs (z1_pvs passed to verify_z) rejected
        assert!(verify_z(
            &keys.vk_z,
            &keys.z1_pvs,
            empty,
            vlean_hash::node(&expected_widened, &expected_rearr),
            &z_hom_zz
        )
        .is_err());
        // 9c. Tampered proof byte rejected
        let mut bad_bytes = z_hom_zz.clone();
        bad_bytes[128] ^= 1;
        assert!(verify_z(
            &keys.vk_z,
            &keys.release_pvs,
            empty,
            vlean_hash::node(&expected_widened, &expected_rearr),
            &bad_bytes
        )
        .is_err());
        // 9d. Wrong op arity, disallowed Z0 child in Z, and malformed/mismatched z0_vk in prove_z1
        assert!(prove_z(&keys, &c_z1_a, None, &ZOpWitness::JoinEmpty).is_err());
        assert!(prove_z(&keys, &c_z1_a, Some(&c_z1_b), &ZOpWitness::Identity).is_err());
        assert!(prove_z(
            &keys,
            &ChildProofInput {
                kind: ChildKind::Z0,
                before: empty,
                after: tree_a,
                proof_bytes: &z0_a_bytes,
            },
            None,
            &ZOpWitness::Identity
        )
        .is_err());
        // Mismatched Z0 key with non-Z0 PV layout (`keys.vk_z` has 48 PVs on AIR 0)
        assert!(prove_z1(&keys, &keys.vk_z, empty, tree_a, &z0_a_bytes).is_err());
        // Malformed 1-AIR Z0 key must return Err cleanly (never panic indexing z0_pvs[1])
        let mut one_air_vk = child_vk.clone();
        one_air_vk.airs.truncate(1);
        assert!(prove_z1(&keys, &one_air_vk, empty, tree_a, &z0_a_bytes).is_err());
        // Valid-layout Z0 key whose pinned digest does not match keys.z1_pvs
        let mut wrong_z0_vk = child_vk.clone();
        wrong_z0_vk.pre_commit[0] ^= 1;
        assert!(prove_z1(&keys, &wrong_z0_vk, empty, tree_a, &z0_a_bytes).is_err());
        // 9e. Witness height overflow returns Err cleanly (zero panics)
        let mut tiny_heights = test_log_heights;
        tiny_heights[25] = 4; // ZkHeaderAndOpeningsAir needs > 16 rows
        let pf_ovf =
            preflight_child_proof(0, &child_vk, true, &z0_a_pvs, &z0_a_bytes).expect("pf_ovf");
        assert!(generate_all_rec_traces(
            &keys.vk_z1,
            &keys.cached_z1,
            &keys.axiom_sets,
            true,
            &keys.z1_pvs,
            &ChildSlotInput {
                kind: ChildKind::Z0,
                vk: &child_vk,
                preflight: pf_ovf,
            },
            None,
            &ZOpWitness::Identity,
            &tiny_heights,
        )
        .is_err());

        eprintln!(
            "[V2 E2E RECURSION] ALL 10 recursive proofs (3 Z1 + 7 Z) + 54/56 active buses ({{0..=52, 55}}; isolated {{53, 54}} empty) + 10 negative checks PASSED! \
             prove_z1={z1_secs:.2}s, prove_z(unary)={z_unary_secs:.2}s, \
             prove_z(binary)={z_bin_secs:.2}s, binary_distinct_p2={p2_mix_bin_rows}, VmHWM={:?} KiB",
            read_vm_hwm_kib()
        );
    }
}
