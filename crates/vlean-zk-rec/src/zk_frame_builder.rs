//! Complete 2-slot Option 2 recursive frame builder (`Z0 -> Z1 -> Z (self-recursive)`),
//! non-circular fixed-point key generation, full `vlean-z0-1` child preflight & trace generation,
//! and end-to-end recursive verification + negative tamper test suite.

use std::sync::Arc;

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
use openvm_stark_backend::AirRef;
use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
use p3_field::{
    BasedVectorSpace, Field, PrimeCharacteristicRing, PrimeField32, PrimeField64, TwoAdicField,
};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_prove::{Circuit, ZkProvingKey, ZkSwirlEngine};
use vlean_zk_verify::{
    air::{eval_dag_ef, eval_group_rg, eval_interaction_denom_num},
    params::{
        additive_mask_eval_covector, additive_mask_sum_covector, binary_k_fold,
        build_terminal_source_covector, dot_ef, eval_eq_index, eval_eq_mle, eval_eq_rot_cube,
        eval_poly_horner, interpolate_at_0_to_d, interpolate_quadratic_at_012, precompute_inv_fact,
        switch_mask_covector,
    },
    transcript::{Digest, DuplexTranscript, Poseidon2MerkleHasher, D_EF, EF, F},
    verify_and_decode, ZkVerifyingKey,
};

use crate::{
    base_case_cov::{generate_covector_trace, BaseCaseCovectorAir, CovectorStream},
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
    eq_eval::{generate_eq_poly_trace, EqPolyAir, EqPolyResultBus, EqPolyWitness},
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
        generate_exp_bits_len_trace, generate_poseidon2_trace, generate_power_checker_trace,
        generate_range_checker_trace, generate_transcript_trace, generate_whir_folding_trace,
        RecordedTranscript, WhirFoldQueryWitness,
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
        ScheduleLogUpMsgBus, ScheduleSliceBus,
    },
    stacking_wrap::{
        generate_eq_wrap_trace, generate_stacking_sumcheck_trace, EqWrapBaseAir, EqWrapDeltaBus,
        StackingEndBus, StackingMaskedSumcheckAir,
    },
    whir_rounds::{
        generate_whir_sumcheck_trace, WhirAlphaStreamBus, WhirSumcheckEndBus,
        WhirSumcheckRoundWitness, ZkWhirAlphaBus, ZkWhirFoldingAir, ZkWhirFoldingBus,
        ZkWhirSumcheckAir,
    },
    z_frame::{
        ChildKeyBus, RearrangeBus, StatementBinaryBus, UnsetPvsAir, WeakenPairBus, ZKeyAir,
        ZStatementAir, Z_KEY_PV_LEN,
    },
    zk_phase1::{
        generate_air_claim_fold_trace, generate_logup_msg_eval_trace, AirClaimFoldEntry,
        LogUpChallengesBus, LogUpMsgEvalWitness, ProofClaimFoldWitness, ZeroCheckFAtRBus,
        ZkAirClaimFoldAir, ZkLogUpMsgEvalAir, EQ_TAG_ZEROCHECK,
    },
    zk_stacking_q::{
        generate_stacking_q_trace, EqHiLookupBus, EqRotLookupBus, ProofStackingQWitness,
        StackingQOutputBus, StackingSliceWitness, WrapDeltaLookupBus, ZkStackingQAir,
    },
};

/// Fixed index of AIR 3 (`CachedScheduleDagAir`), matching `vlean-z0::JOIN_AIR = 3`.
pub const SCHEDULE_DAG_AIR_IDX: usize = 3;
/// Total number of AIRs in the core 2-slot `ZkRecFrame`.
pub const NUM_Z_REC_AIRS: usize = 25;

/// Complete deterministic bus inventory for the 2-slot `ZkRecFrame`.
#[derive(Clone, Debug)]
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
    pub eq_hi_lookup: EqHiLookupBus,
    pub eq_rot_lookup: EqRotLookupBus,
    pub wrap_delta_lookup: WrapDeltaLookupBus,
    pub stacking_q_out: StackingQOutputBus,

    pub blinded_lookup: BlindedCoeffLookupBus,
    pub blinded_tx: BlindedTranscriptBus,
    pub base_target_term: BaseCaseTargetTermBus,
    pub base_target_result: BaseCaseTargetResultBus,
    pub base_spot_result: BaseCaseSpotResultBus,

    pub whir_alpha_stream: WhirAlphaStreamBus,
    pub whir_sc_end: WhirSumcheckEndBus,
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
            eq_hi_lookup: EqHiLookupBus::new(38),
            eq_rot_lookup: EqRotLookupBus::new(39),
            wrap_delta_lookup: WrapDeltaLookupBus::new(40),
            stacking_q_out: StackingQOutputBus::new(41),

            blinded_lookup: BlindedCoeffLookupBus::new(42),
            blinded_tx: BlindedTranscriptBus::new(43),
            base_target_term: BaseCaseTargetTermBus::new(44),
            base_target_result: BaseCaseTargetResultBus::new(45),
            base_spot_result: BaseCaseSpotResultBus::new(46),

            whir_alpha_stream: WhirAlphaStreamBus::new(47),
            whir_sc_end: WhirSumcheckEndBus::new(48),
        }
    }
}

/// Build the exact 25-AIR 2-slot recursive frame (zero child-specific constants anywhere!).
pub fn build_z_rec_airs(k_whir: usize) -> Vec<AirRef<SC>> {
    let b = ZkRecBuses::default();
    let p2_subair = Poseidon2SubChip::<F, 1>::new(Poseidon2Config::default().constants).air;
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
        // 2: UnsetPvsAir (keeps CachedScheduleDagAir at index 3!)
        Arc::new(UnsetPvsAir),
        // 3: CachedScheduleDagAir (cached_main = E(child_frame, layer_is_z1))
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
        // 4..9: Public OpenVM primitives & folding AIRs reused verbatim (zero patches!)
        Arc::new(Poseidon2Air::<F, 1> {
            subair: p2_subair,
            poseidon2_permute_bus: b.poseidon2_permute,
            poseidon2_compress_bus: b.poseidon2_compress,
        }),
        Arc::new(TranscriptAir {
            transcript_bus: b.transcript,
            poseidon2_permute_bus: b.poseidon2_permute,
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
            end_bus: b.libra_end,
        }),
        Arc::new(StackingMaskedSumcheckAir {
            transcript_bus: b.transcript,
            end_bus: b.stacking_end,
        }),
        Arc::new(EqWrapBaseAir {
            delta_bus: b.eq_wrap_delta,
        }),
        Arc::new(EqPolyAir {
            result_bus: b.eq_poly_result,
        }),
        Arc::new(ZkStackingQAir {
            slice_sched_bus: b.sched_slice,
            eq_hi_bus: b.eq_hi_lookup,
            eq_rot_bus: b.eq_rot_lookup,
            wrap_delta_bus: b.wrap_delta_lookup,
            transcript_bus: b.transcript,
            output_bus: b.stacking_q_out,
        }),
        Arc::new(BlindedCoeffTableAir {
            lookup_bus: b.blinded_lookup,
            transcript_bus: b.blinded_tx,
        }),
        Arc::new(BaseCaseCovectorAir {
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
            right_shift_bus: b.right_shift,
            alpha_bus: b.whir_alpha,
            alpha_stream_bus: b.whir_alpha_stream,
            end_bus: b.whir_sc_end,
            k_whir,
        }),
    ];
    debug_assert_eq!(airs.len(), NUM_Z_REC_AIRS);
    airs
}

/// Default 2-child fixed-point log heights for the `20/8` recursive profile (`NUM_Z_REC_AIRS = 25`).
pub const DEFAULT_Z_REC_LOG_HEIGHTS: [usize; NUM_Z_REC_AIRS] = [
    0,  // 0: ZKeyAir (1 -> padded 128)
    0,  // 1: ZStatementAir
    0,  // 2: UnsetPvsAir
    15, // 3: CachedScheduleDagAir (32,768 rows: holds real 45-AIR Z0 [23,769] and Z1/Z [15,845])
    17, // 4: Poseidon2Air<F, 1> (131,072)
    13, // 5: TranscriptAir (8,192)
    15, // 6: ExpBitsLenAir (32,768)
    5,  // 7: PowerCheckerAir<2, 32> (32)
    8,  // 8: RangeCheckerAir<8> (256)
    13, // 9: WhirFoldingAir (8,192)
    16, // 10: SaltedMerkleVerifyAir (65,536)
    16, // 11: LeafSpongeAir (65,536)
    13, // 12: CommittedLogUpGroupAir (8,192)
    14, // 13: ZkLogUpMsgEvalAir (16,384)
    13, // 14: ZkAirClaimFoldAir (8,192)
    6,  // 15: LibraZeroCheckAir (64)
    6,  // 16: StackingMaskedSumcheckAir (64)
    7,  // 17: EqWrapBaseAir (128)
    13, // 18: EqPolyAir (8,192)
    13, // 19: ZkStackingQAir (8,192)
    12, // 20: BlindedCoeffTableAir (4,096)
    16, // 21: BaseCaseCovectorAir (65,536)
    16, // 22: BaseCaseTargetAir (65,536)
    16, // 23: BaseCaseSpotCheckAir (65,536)
    5,  // 24: ZkWhirSumcheckAir (32)
];

/// Paired `(Z1, Z)` keys plus exact fixed-point witness and pinned 48-limb release vector.
pub struct ZFrameKeys {
    pub pk_z1: ZkProvingKey,
    pub vk_z1: ZkVerifyingKey,
    pub cached_z1: RowMajorMatrix<F>,
    pub pk_z: ZkProvingKey,
    pub vk_z: ZkVerifyingKey,
    pub cached_z: RowMajorMatrix<F>,
    /// Ordered 48-limb key vector `[z0_vk, z0_pre, z1_vk, z1_pre, z_vk, z_pre]`.
    pub release_pvs: [F; Z_KEY_PV_LEN],
    /// Ordered 48-limb key vector for `Z1`: `[z0_vk, z0_pre, 0..0]`.
    pub z1_pvs: [F; Z_KEY_PV_LEN],
}

impl ZFrameKeys {
    /// Generate paired `(Z1, Z)` keys from `z0_vk`, enforcing ALL exact fixed-point invariants:
    /// 1. `frame(Z1) == frame(Z)` (entire validated VK equal with ONLY `pre_commit` normalized)
    /// 2. `E(frame(Z1), 0) == E(frame(Z), 0)` (byte-for-byte identical cached AIR 3 matrix)
    /// 3. `bincode::serialize(&vk(Z)) == bincode::serialize(&vk(Z_rebuilt))` (exact full Z VK bytes)
    /// 4. Distinct `(vk_digest, pre_commit)` across `Z0`, `Z1`, and `Z`.
    pub fn generate(
        z0_vk: &ZkVerifyingKey,
        log_heights: &[usize; NUM_Z_REC_AIRS],
        log_final: usize,
    ) -> Result<Self> {
        z0_vk.validate()?;
        let dag_log_h = log_heights[SCHEDULE_DAG_AIR_IDX];
        let k_whir = z0_vk.params.k_whir;

        let build_layer = |child_vk: &ZkVerifyingKey,
                           layer_is_z1: bool|
         -> Result<(ZkProvingKey, ZkVerifyingKey, RowMajorMatrix<F>)> {
            let cached = encode_schedule(child_vk, layer_is_z1, dag_log_h)?;
            let circuit = Circuit {
                airs: build_z_rec_airs(k_whir),
                log_heights: log_heights.to_vec(),
                cached: vec![(SCHEDULE_DAG_AIR_IDX, cached.clone())],
            };
            let (pk, vk) = ZkSwirlEngine::keygen_with_log_final(&circuit, log_final)?;
            Ok((pk, vk, cached))
        };

        // 1. Z1 (verifies Z0, layer_is_z1 = 1)
        let (pk_z1, vk_z1, cached_z1) = build_layer(z0_vk, true)?;
        // 2. Z (verifies Z1 or Z, layer_is_z1 = 0)
        let (pk_z, vk_z, cached_z) = build_layer(&vk_z1, false)?;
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
        let z0_vk_d = z0_vk.compute_digest();
        let z0_pre_d = z0_vk.pre_commit_digest()?;
        let z1_vk_d = vk_z1.compute_digest();
        let z1_pre_d = vk_z1.pre_commit_digest()?;
        let z_vk_d = vk_z.compute_digest();
        let z_pre_d = vk_z.pre_commit_digest()?;
        ensure!(
            z0_vk_d != z1_vk_d && z1_vk_d != z_vk_d && z0_vk_d != z_vk_d,
            "vk digest collision"
        );
        ensure!(
            z0_pre_d != z1_pre_d && z1_pre_d != z_pre_d && z0_pre_d != z_pre_d,
            "pre_commit collision"
        );

        let mut release_pvs = [F::ZERO; Z_KEY_PV_LEN];
        release_pvs[0..8].copy_from_slice(&z0_vk_d);
        release_pvs[8..16].copy_from_slice(&z0_pre_d);
        release_pvs[16..24].copy_from_slice(&z1_vk_d);
        release_pvs[24..32].copy_from_slice(&z1_pre_d);
        release_pvs[32..40].copy_from_slice(&z_vk_d);
        release_pvs[40..48].copy_from_slice(&z_pre_d);

        let mut z1_pvs = [F::ZERO; Z_KEY_PV_LEN];
        z1_pvs[0..16].copy_from_slice(&release_pvs[0..16]);

        Ok(Self {
            pk_z1,
            vk_z1,
            cached_z1,
            pk_z,
            vk_z,
            cached_z,
            release_pvs,
            z1_pvs,
        })
    }
}

/// Complete deterministic preflight trace bundle for one verified `vlean-z0-1` child proof.
pub struct ChildPreflightWitness {
    pub transcript: RecordedTranscript,
    pub merkle_openings: Vec<SaltedMerkleOpeningWitness>,
    pub leaf_sponges: Vec<LeafSpongeWitness>,
    pub fold_queries: Vec<WhirFoldQueryWitness>,
    pub exp_requests: Vec<(F, F, usize, usize, u32)>,
    pub logup_groups: Vec<AirLogUpWitness>,
    pub logup_msgs: Vec<LogUpMsgEvalWitness>,
    pub air_claim_fold: ProofClaimFoldWitness,
    pub libra_zc: LibraZeroCheckWitness,
    pub stacking_tidx: usize,
    pub eps_stack: EF,
    pub raw_stack_target: EF,
    pub stacking_mu_tilde: EF,
    pub stacking_polys: Vec<[EF; 2]>,
    pub stacking_us: Vec<EF>,
    pub qw_at_u: EF,
    pub eq_wrap_specs: Vec<(usize, usize)>,
    pub eq_polys: Vec<EqPolyWitness>,
    pub stacking_q: ProofStackingQWitness,
    pub blinded_polys: ProofBlindedPolys,
    pub covector_streams: Vec<CovectorStream>,
    pub base_target: BaseCaseTargetWitness,
    pub spot_checks: Vec<SpotCheckWitness>,
    pub whir_sumchecks: Vec<WhirSumcheckRoundWitness>,
    pub column_openings: Vec<(Vec<EF>, Vec<EF>, Vec<EF>)>,
    pub p2_compress_inputs: Vec<[F; POSEIDON2_WIDTH]>,
}

/// Run full deterministic preflight over a verified `vlean-z0-1` child proof, recording every
/// transcript event, opening, folding query, covector, and AIR witness matching `verify_decoded`.
pub fn preflight_child_proof(
    proof_idx: usize,
    vk: &ZkVerifyingKey,
    public_values: &[Vec<F>],
    proof_bytes: &[u8],
) -> Result<ChildPreflightWitness> {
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
    let check_pow = |tx: &mut DuplexTranscript,
                     rec: &mut RecordedTranscript,
                     exps: &mut Vec<(F, F, usize, usize, u32)>,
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
        Ok((witness, sample))
    };

    // 0. Bind full verifying key & public values
    let vk_digest = vk.compute_digest();
    let pre_commit = vk.pre_commit_digest()?;
    obs_slice(&mut tx, &mut rec, &vk_digest);
    obs_slice(&mut tx, &mut rec, &pre_commit);
    obs_slice(&mut tx, &mut rec, &proof.common_main_commit);

    for &i in &vk.sorted_order {
        obs(&mut tx, &mut rec, F::from_usize(vk.airs[i].log_height));
        for &pv in &public_values[i] {
            obs(&mut tx, &mut rec, pv);
        }
    }

    // 1. Committed LogUp challenges
    let _ = check_pow(
        &mut tx,
        &mut rec,
        &mut exp_requests,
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
    let mut f_at_r = EF::ZERO;

    for (sidx, &air_idx) in vk.sorted_order.iter().enumerate() {
        let a = &vk.airs[air_idx];
        let n_a = a.log_height;
        let cached_len = a.total_cached_width();
        let num_cached_parts = a.cached_widths.len();
        let (ref mo, ref po, ref fro) = proof.column_openings[sidx];
        let (mc, mn): (Vec<EF>, Vec<EF>) = if a.need_rot {
            mo.chunks_exact(2).map(|c| (c[0], c[1])).unzip()
        } else {
            (mo.clone(), Vec::new())
        };
        let (pc, pn): (Vec<EF>, Vec<EF>) = if a.need_rot {
            po.chunks_exact(2).map(|c| (c[0], c[1])).unzip()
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

        let sel_r = pc[cached_len];
        let (eq_r, rot_unused) = eval_eq_rot_cube(&xi[..n_a], &rs[..n_a]);
        eq_polys.push(EqPolyWitness {
            proof_idx,
            tag: EQ_TAG_ZEROCHECK,
            eval_id: sidx,
            is_mobius: false,
            u: xi[..n_a].to_vec(),
            r: rs[..n_a].to_vec(),
        });

        let cstr_vals: Vec<EF> = a.constraints.iter().map(|&cid| nvals[cid]).collect();
        let c_sum: EF = cstr_vals
            .iter()
            .enumerate()
            .fold(EF::ZERO, |acc, (ci, &v)| acc + gamma_cstr_pows[ci] * v);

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
    }

    let g_r_target = (cur_sum - f_at_r) * lambda_g.inverse();
    let mut extra_eqs: Vec<(usize, Vec<EF>, EF)> = vec![
        (
            0,
            additive_mask_sum_covector(n_max, s_deg),
            proof.zerocheck_libra_g,
        ),
        (0, additive_mask_eval_covector(&rs, s_deg), g_r_target),
    ];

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
            t_claims.extend(mo.chunks_exact(2).map(|c| (c[0], c[1])));
        } else {
            t_claims.extend(mo.iter().map(|&v| (v, EF::ZERO)));
        }
    }
    for (sidx, (_, po, _)) in proof.column_openings.iter().enumerate() {
        if need_rot_sorted[sidx] {
            t_claims.extend(po.chunks_exact(2).map(|c| (c[0], c[1])));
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

    let mut eq_wrap_specs = Vec::new();
    let mut wrap_deltas = Vec::with_capacity(vk.sorted_order.len());
    for &air_idx in &vk.sorted_order {
        let a = &vk.airs[air_idx];
        if a.need_rot {
            let n = a.log_height;
            eq_wrap_specs.push((n, a.effective_live_height));
            wrap_deltas
                .push(eval_eq_index(&u[..n], a.effective_live_height) - eval_eq_index(&u[..n], 0));
        } else {
            wrap_deltas.push(EF::ZERO);
        }
    }

    let layouts = [&vk.main_layout, &vk.pre_layout, &vk.fr_layout];
    let mut slice_witnesses = Vec::new();
    let mut q_coeffs: Vec<Vec<EF>> = layouts.iter().map(|l| vec![EF::ZERO; l.width]).collect();
    let mut global_t_idx = 0usize;
    let mut wrap_idx = 0usize;
    let mut wrap_pow = gamma_wrap;
    for (c_idx, layout) in layouts.iter().enumerate() {
        for &(mat_idx, col_in_air, slice) in &layout.sorted_cols {
            let a = &vk.airs[vk.sorted_order[mat_idx]];
            let n = slice.log_height;
            let eq_hi = if n < m_stack {
                let b: Vec<F> = (n..m_stack)
                    .map(|j| F::from_bool((slice.row_idx >> j) & 1 == 1))
                    .collect();
                eval_eq_mle(&u[n..], &b)
            } else {
                EF::ONE
            };
            let (eq_lo, rot_lo) = eval_eq_rot_cube(&u[..n], &rs[..n]);
            let use_rot = c_idx < 2 && a.need_rot;
            let use_wrap = c_idx == 0 && a.need_rot;
            let mut w = lam_sq_pows[global_t_idx] * eq_lo;
            if use_rot {
                w += lam_sq_pows[global_t_idx] * lambda_stack * rot_lo;
            }
            let cur_widx = if use_wrap {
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
                eq_lo,
                rot_lo,
                wrap_delta: wrap_deltas[mat_idx],
            });
            global_t_idx += 1;
        }
    }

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
    extra_eqs.push((
        1,
        additive_mask_sum_covector(m_stack, 2),
        proof.stacking_mu_tilde,
    ));
    extra_eqs.push((1, additive_mask_eval_covector(&u, 2), h_u_target));

    // 4. HVZK-WHIR + BaseCaseZkProof
    let wp = &proof.whir_proof;
    let _ = check_pow(
        &mut tx,
        &mut rec,
        &mut exp_requests,
        p.mu_pow_bits,
        wp.mu_pow_witness,
    )?;
    let mu = smp_ext(&mut tx, &mut rec);
    let widths = [
        vk.main_layout.width,
        vk.pre_layout.width,
        vk.fr_layout.width,
    ];
    let total_width: usize = widths.iter().sum();
    let mu_pows: Vec<EF> = mu.powers().take(total_width).collect();
    let mut claim: EF = flat_openings
        .iter()
        .zip(mu_pows.iter())
        .fold(EF::ZERO, |acc, (&op, &mp)| acc + mp * op);

    let k_whir = p.k_whir;
    let num_rounds = p.num_whir_rounds();
    let sumcheck_mask_lens = p.sumcheck_mask_lens();
    let mut mask_lens = sumcheck_mask_lens.clone();
    let mut carried_whir_masks: Vec<(usize, Vec<EF>)> = Vec::new();
    let mut log_rs_domain_size = m_stack + p.log_blowup;
    let mut sc_poly_iter = wp.whir_sumcheck_polys.iter();
    let mut fold_pow_iter = wp.folding_pow_witnesses.iter();

    let mut all_alphas = Vec::with_capacity(num_rounds * k_whir);
    let mut z0s = Vec::with_capacity(num_rounds - 1);
    let mut zs_all = Vec::with_capacity(num_rounds - 1);
    let mut gammas = Vec::with_capacity(num_rounds - 1);
    let mut last_alphas_round = Vec::new();
    let commitments = [proof.common_main_commit, pre_commit, proof.fraction_commit];
    let initial_salted = [true, false, true];

    let mut merkle_openings = Vec::new();
    let mut leaf_sponges = Vec::new();
    let mut fold_queries = Vec::new();
    let mut whir_sumchecks = Vec::new();
    let mut p2_compress_inputs = Vec::new();

    for r in 0..num_rounds {
        let is_last = r == num_rounds - 1;
        let sc_mask_id = 2 + r;
        let mu_tilde_r = wp.whir_sumcheck_mu_tildes[r];
        obs_ext(&mut tx, &mut rec, mu_tilde_r);
        extra_eqs.push((
            sc_mask_id,
            additive_mask_sum_covector(k_whir, 2),
            mu_tilde_r,
        ));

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
            let (pw, ps) = check_pow(&mut tx, &mut rec, &mut exp_requests, p.folding_pow_bits, fp)?;
            let alpha_step = smp_ext(&mut tx, &mut rec);
            alphas_round.push(alpha_step);
            let s0 = sc_claim - s1;
            sc_claim = interpolate_quadratic_at_012(&[s0, s1, s2], alpha_step);
            let lookups = t_r * (1usize << (k_whir - 1 - si));
            sc_steps.push((s1, s2, pw, ps, alpha_step, lookups));
        }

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

        let eps_inv = eps_r.inverse();
        let inv_2k = two_inv.exp_u64(k_whir as u64);
        claim = eps_inv * sc_claim;
        for (_, cov) in &mut carried_whir_masks {
            for c in cov.iter_mut() {
                *c *= inv_2k;
            }
        }
        let mut sc_eval_cov = additive_mask_eval_covector(&alphas_round, 2);
        for c in &mut sc_eval_cov {
            *c *= eps_inv;
        }
        carried_whir_masks.push((sc_mask_id, sc_eval_cov));
        all_alphas.extend_from_slice(&alphas_round);

        let msg_len_after = 1usize << (m_stack - (r + 1) * k_whir);

        if !is_last {
            obs_slice(&mut tx, &mut rec, &wp.codeword_commits[r]);
            obs_slice(&mut tx, &mut rec, &wp.cs_mask_commits[r]);
            let cs_mask_id = mask_lens.len();
            mask_lens.push(t_r + 1);

            let z0 = smp_ext(&mut tx, &mut rec);
            let y0 = wp.ood_values[r];
            obs_ext(&mut tx, &mut rec, y0);
            z0s.push(z0);

            let _ = check_pow(
                &mut tx,
                &mut rec,
                &mut exp_requests,
                p.query_pow_bits,
                wp.query_phase_pow_witnesses[r],
            )?;

            let query_bits = log_rs_domain_size - k_whir;
            let omega = F::two_adic_generator(log_rs_domain_size);
            let mut zs_round = Vec::with_capacity(t_r);
            let mut ys_round = Vec::with_capacity(t_r);

            for q_idx in 0..t_r {
                let bit_src = smp(&mut tx, &mut rec);
                let index = (bit_src.as_canonical_u64() & ((1u64 << query_bits) - 1)) as usize;
                let zi_root = omega.exp_u64(index as u64);
                let zi = zi_root.exp_power_of_2(k_whir);
                let shift_mult = if r == 0 { 3u32 } else { 1u32 };
                exp_requests.push((omega, bit_src, query_bits, query_bits, shift_mult));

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
                            leaf_digests.push(hasher.hash_slice(row_vals));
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
                            for (c, &v) in row_vals.iter().enumerate() {
                                cw_vals[row_j] += mu_pows[col_offset + c] * v;
                            }
                        }
                        col_offset += widths[c_idx];
                        merkle_openings.push(SaltedMerkleOpeningWitness {
                            proof_idx,
                            query_idx: q_idx,
                            merkle_idx: index,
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
                        leaf_digests.push(hasher.hash_slice(&limbs));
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
                        vals.push(row_ef[0]);
                    }
                    merkle_openings.push(SaltedMerkleOpeningWitness {
                        proof_idx,
                        query_idx: q_idx,
                        merkle_idx: index,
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
                zs_round.push(zi);
                ys_round.push(yi);
            }

            let gamma = smp_ext(&mut tx, &mut rec);
            claim += gamma * y0;
            for (&yi, gp) in ys_round.iter().zip(gamma.powers().skip(2)) {
                claim += gp * yi;
            }
            let cs_cov = switch_mask_covector(msg_len_after, t_r, 1, z0, gamma, &zs_round);
            carried_whir_masks.push((cs_mask_id, cs_cov));
            gammas.push(gamma);
            zs_all.push(zs_round);
            log_rs_domain_size -= 1;
        } else {
            last_alphas_round = alphas_round;
        }
    }

    // 5. Construction 7.2 Masked Base Case
    let bc = &wp.base_case;
    let final_len = 1usize << p.log_final;
    let t_fin = p.round_queries[num_rounds - 1];
    let num_masks = mask_lens.len();

    let w_final = build_terminal_source_covector(p, &u, &all_alphas, &z0s, &zs_all, &gammas);
    let beta_base = smp_ext(&mut tx, &mut rec);

    let mut joint_mask_covs: Vec<Vec<EF>> = mask_lens.iter().map(|&l| vec![EF::ZERO; l]).collect();
    for (id, cov) in &carried_whir_masks {
        for (dst, &c) in joint_mask_covs[*id].iter_mut().zip(cov.iter()) {
            *dst += c;
        }
    }
    let mut joint_target = claim;
    for ((mask_id, cov, target), bp) in extra_eqs.iter().zip(beta_base.powers().skip(1)) {
        joint_target += bp * *target;
        for (dst, &c) in joint_mask_covs[*mask_id].iter_mut().zip(cov.iter()) {
            *dst += bp * c;
        }
    }

    obs_slice(&mut tx, &mut rec, &bc.fresh_main_commit);
    obs_slice(&mut tx, &mut rec, &bc.fresh_masks_commit);
    obs_ext(&mut tx, &mut rec, bc.mu_g);
    let gamma_fin = smp_ext(&mut tx, &mut rec);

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

    // Build exact BaseCaseTarget terms & BlindedCoeffTable lookup multiplicities
    let mut target_terms: Vec<(usize, usize, EF, EF)> = Vec::new();
    let mut poly_mults: Vec<Vec<usize>> = Vec::with_capacity(1 + num_masks);
    poly_mults.push(vec![0usize; final_len + t_fin]);
    for (i, (&c, &w)) in bc.blinded_message.iter().zip(w_final.iter()).enumerate() {
        target_terms.push((0, i, c, w));
        poly_mults[0][i] += 1;
    }
    for id in 0..num_masks {
        let full_len = bc.blinded_masks[id].0.len() + bc.blinded_masks[id].1.len();
        poly_mults.push(vec![0usize; full_len]);
        for (i, (&c, &w)) in bc.blinded_masks[id]
            .0
            .iter()
            .zip(joint_mask_covs[id].iter())
            .enumerate()
        {
            target_terms.push((1 + id, i, c, w));
            poly_mults[1 + id][i] += 1;
        }
    }

    let mut covector_streams: Vec<CovectorStream> = Vec::new();
    // Sample geometric stream matching carried_whir_masks / additive covectors for CovectorAir check
    for (i, &z0) in z0s.iter().enumerate() {
        let cs_id = sumcheck_mask_lens.len() + i;
        let msg_len_after = 1usize << (m_stack - (i + 1) * k_whir);
        covector_streams.push(CovectorStream {
            proof_idx,
            poly_id: 1 + cs_id,
            start_coeff_idx: 0,
            init_term: gammas[i] * z0.exp_u64(msg_len_after as u64),
            point: z0,
            len: p.round_queries[i] + 1,
        });
    }

    let _ = check_pow(
        &mut tx,
        &mut rec,
        &mut exp_requests,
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
    for q_idx in 0..t_fin {
        let bit_src = smp(&mut tx, &mut rec);
        let idx = (bit_src.as_canonical_u64() & ((1u64 << log_final_dom) - 1)) as usize;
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
            src_digs.push(hasher.hash_slice(&limbs));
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
            merkle_idx: idx,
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
            leaves: src_vals,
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
        let fresh_dig = hasher.hash_slice(&fresh_limbs);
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
            merkle_idx: idx,
            desc: fresh_desc,
            leaf_digests: vec![fresh_dig],
            salt: Some(fresh_op.salt),
            merkle_proof: fresh_op.merkle_proof.clone(),
            expected_root: bc.fresh_main_commit,
        });
        let g_val = fresh_op.rows[0][0];
        for m in &mut poly_mults[0] {
            *m += 1;
        }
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
    tree_widths.extend(core::iter::repeat(1usize).take(wp.cs_mask_commits.len()));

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
    for q_idx in 0..p.mask_queries {
        let bit_src = smp(&mut tx, &mut rec);
        let idx = (bit_src.as_canonical_u64() & ((1u64 << p.log_mask_domain) - 1)) as usize;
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
            leaf_width: D_EF * num_masks,
            path_depth: p.log_mask_domain,
        };
        let mut fm_limbs = Vec::with_capacity(D_EF * num_masks);
        for val in &fresh_op.rows[0] {
            fm_limbs.extend_from_slice(<EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(
                val,
            ));
        }
        let fm_dig = hasher.hash_slice(&fm_limbs);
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
            merkle_idx: idx,
            desc: fm_desc,
            leaf_digests: vec![fm_dig],
            salt: Some(fresh_op.salt),
            merkle_proof: fresh_op.merkle_proof.clone(),
            expected_root: bc.fresh_masks_commit,
        });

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
            let cm_dig = hasher.hash_slice(&cm_limbs);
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
                merkle_idx: idx,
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
                for m in &mut poly_mults[1 + mask_id] {
                    *m += 1;
                }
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
    }

    // Collect every Merkle Poseidon2 compression input
    for op in &merkle_openings {
        let mut level = op.leaf_digests.clone();
        for _ in 0..op.desc.tree_k {
            let mut next = Vec::with_capacity(level.len() / 2);
            for pair in level.chunks_exact(2) {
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
            p2_compress_inputs.push(inp);
            cur = hasher.compress(cur, s);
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

    // Build ProofBlindedPolys
    let mut polys_with_mults = Vec::with_capacity(1 + num_masks);
    polys_with_mults.push(
        f_star_full
            .iter()
            .zip(poly_mults[0].iter())
            .map(|(&c, &m)| (c, m))
            .collect(),
    );
    for id in 0..num_masks {
        polys_with_mults.push(
            mask_full_polys[id]
                .iter()
                .zip(poly_mults[1 + id].iter())
                .map(|(&c, &m)| (c, m))
                .collect(),
        );
    }

    let _ = dot_ef(&bc.blinded_message, &w_final);

    Ok(ChildPreflightWitness {
        transcript: rec,
        merkle_openings,
        leaf_sponges,
        fold_queries,
        exp_requests,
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
            f_at_r,
        },
        stacking_tidx,
        eps_stack,
        raw_stack_target,
        stacking_mu_tilde: proof.stacking_mu_tilde,
        stacking_polys: proof.stacking_polys.clone(),
        stacking_us: u,
        qw_at_u,
        eq_wrap_specs,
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
        blinded_polys: ProofBlindedPolys {
            proof_idx,
            polys: polys_with_mults,
        },
        covector_streams,
        base_target: BaseCaseTargetWitness {
            proof_idx,
            terms: target_terms,
            mu_g: bc.mu_g,
            gamma_fin,
            joint_target,
        },
        spot_checks,
        whir_sumchecks,
        column_openings: proof.column_openings.clone(),
        p2_compress_inputs,
    })
}

/// Generate ALL 25 AIR traces for a `Z1` or `Z` verification over 1 or 2 preflighted children,
/// and return the per-AIR matrices (`0..25`) for constraint checking / proving!
pub fn generate_all_rec_traces(
    child_vk: &ZkVerifyingKey,
    cached_sched: &RowMajorMatrix<F>,
    layer_is_z1: bool,
    op: crate::z_frame::ZOp,
    child0_kind: crate::z_frame::ChildKind,
    child1_kind: Option<crate::z_frame::ChildKind>,
    key_pvs: &[F; Z_KEY_PV_LEN],
    child0_roots: (Digest, Digest),
    child1_roots: Option<(Digest, Digest)>,
    child0_pvs: &[Vec<F>],
    child0_pf: &ChildPreflightWitness,
    log_heights: &[usize; NUM_Z_REC_AIRS],
) -> Result<(Vec<RowMajorMatrix<F>>, [F; 16])> {
    let hasher = Poseidon2MerkleHasher::new();
    let k_whir = child_vk.params.k_whir;
    let h = |idx: usize| 1usize << log_heights[idx];

    let t0_key = crate::z_frame::generate_z_key_trace(
        layer_is_z1,
        op,
        child0_kind,
        child1_kind,
        key_pvs,
        h(0),
    )?;
    let (t1_stmt, stmt_pvs) = crate::z_frame::generate_z_statement_trace(
        layer_is_z1,
        op,
        child0_roots,
        child1_roots,
        h(1),
    )?;
    let t2_unset = RowMajorMatrix::new(vec![F::ZERO; h(2)], 1);

    let dag_w0 = ChildDagEvalWitness {
        public_values: child0_pvs,
        column_openings: &child0_pf.column_openings,
        extra_node_lookups: &[],
    };
    let (t3_dag, _) = generate_schedule_dag_trace(child_vk, cached_sched, &dag_w0, None, 2, &[])?;

    let (t5_tx, mut perm_inputs) =
        generate_transcript_trace(core::slice::from_ref(&child0_pf.transcript), h(5))?;
    let t6_exp = generate_exp_bits_len_trace(&child0_pf.exp_requests, h(6))?;
    let t7_pow = generate_power_checker_trace(&[0; 32], &[0; 32]);
    let t8_rng = generate_range_checker_trace(&[0; 256]);
    let (t9_fold, _) = generate_whir_folding_trace(&child0_pf.fold_queries, k_whir, h(9))?;
    let t10_merkle = generate_salted_merkle_trace(&hasher, &child0_pf.merkle_openings, h(10))?;
    let (t11_sponge, sponge_perms, _, _) =
        generate_leaf_sponge_trace(&child0_pf.leaf_sponges, h(11))?;
    perm_inputs.extend(sponge_perms);

    let t4_p2 = generate_poseidon2_trace(&perm_inputs, &child0_pf.p2_compress_inputs, h(4))?;

    let (t12_lg, _) = generate_logup_group_trace(&child0_pf.logup_groups, h(12))?;
    let (t13_lg_msg, _) = generate_logup_msg_eval_trace(&child0_pf.logup_msgs, h(13))?;
    let (t14_fold_air, _) =
        generate_air_claim_fold_trace(core::slice::from_ref(&child0_pf.air_claim_fold), h(14))?;
    let (t15_libra, _) = generate_libra_zerocheck_trace(
        core::slice::from_ref(&child0_pf.libra_zc),
        child_vk.params.n_max,
        h(15),
    )?;
    let (t16_stack_sc, _) = generate_stacking_sumcheck_trace(
        0,
        child0_pf.stacking_tidx,
        child0_pf.eps_stack,
        child0_pf.raw_stack_target,
        child0_pf.stacking_mu_tilde,
        &child0_pf.stacking_polys,
        &child0_pf.stacking_us,
        child0_pf.qw_at_u,
        h(16),
    )?;
    let (t17_wrap, _) =
        generate_eq_wrap_trace(0, &child0_pf.stacking_us, &child0_pf.eq_wrap_specs, h(17))?;
    let (t18_eq, _) = generate_eq_poly_trace(&child0_pf.eq_polys, h(18))?;
    let (t19_stack_q, _) =
        generate_stacking_q_trace(core::slice::from_ref(&child0_pf.stacking_q), h(19))?;
    let t20_blinded =
        generate_blinded_coeff_trace(core::slice::from_ref(&child0_pf.blinded_polys), h(20))?;
    let (t21_cov, _) = generate_covector_trace(&child0_pf.covector_streams, h(21))?;
    let t22_target =
        generate_base_case_target_trace(core::slice::from_ref(&child0_pf.base_target), h(22))?;
    let t23_spot = generate_spot_check_trace(&child0_pf.spot_checks, h(23))?;
    let (t24_whir_sc, _) = generate_whir_sumcheck_trace(&child0_pf.whir_sumchecks, k_whir, h(24))?;

    Ok((
        vec![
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
        ],
        stmt_pvs,
    ))
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use openvm_stark_backend::{
        air_builders::PartitionedAirBuilder,
        interaction::{BusIndex, InteractionBuilder},
        prover::{AirProvingContext, ProvingContext},
        BaseAirWithPublicValues, PartitionedBaseAir,
    };
    use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
    use vlean_zk_prove::{
        extract::eval_row_base_raw,
        salted_merkle::{os_rng, random_f},
        Engine,
    };

    use super::*;
    use crate::z_frame::{ChildKind, ZOp};

    /// Real child `Z0`-shaped circuit: AIR 0 empty PVs, AIR 1 has 16 statement PVs `[before, after]`,
    /// cyclic `W_wrap` constraint (`row[h_eff] == row[0]`), and balanced bus interactions!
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
            let row = b.main().row_slice(0).unwrap()[0];
            b.assert_bool(row);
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
    impl<AB: InteractionBuilder<F = F> + PartitionedAirBuilder + AirBuilderWithPublicValues> Air<AB>
        for ChildStatementWrapAir
    {
        fn eval(&self, b: &mut AB) {
            let (c0, c1, n0) = {
                let main = b.common_main();
                let cur = main.row_slice(0).unwrap();
                let nxt = main.row_slice(1).unwrap();
                (cur[0], cur[1], nxt[0])
            };
            let pv_sum: AB::Expr = b
                .public_values()
                .iter()
                .fold(AB::Expr::ZERO, |acc, &x| acc + x.into());
            b.when_first_row().assert_eq(c0 + c1, pv_sum);
            // Cyclic W_wrap constraint: next row col 0 equals cur row col 0 on last row
            b.when_last_row().assert_eq(n0, c0);
            b.push_interaction(0 as BusIndex, [c0.into()], AB::Expr::ONE, 1);
            b.push_interaction(0 as BusIndex, [c0.into()], -AB::Expr::ONE, 1);
        }
    }

    #[test]
    fn test_z1_z_exact_fixed_point_on_real_embedded_z0_key() {
        let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        p.push("../vlean-verify/src/release/z0_key.bin");
        let bytes = std::fs::read(&p).expect("read embedded z0_key.bin");
        let z0_vk: ZkVerifyingKey = bincode::deserialize(&bytes).expect("deserialize z0_key.bin");
        z0_vk.validate().expect("z0_vk valid");

        // Verify schedule encoding of real 45-AIR Z0 fits cleanly inside 2^15!
        let sched_z0 = encode_schedule(&z0_vk, true, 15).expect("encode real Z0 schedule");
        let active_rows = sched_z0
            .values
            .chunks_exact(crate::schedule_dag::SCHEDULE_CACHED_WIDTH)
            .filter(|r| r[..7].iter().any(|&x| x != F::ZERO))
            .count();
        assert!(active_rows > 10_000 && active_rows <= 32_768);

        // Build full 2-slot Z1 and Z keys over the real Z0 key at the 20/8 recursive profile,
        // and verify ALL FOUR exact fixed-point invariants (`frame(Z1)==frame(Z)`,
        // `E(frame(Z1),0)==E(frame(Z),0)`, `bincode(vk(Z))==bincode(vk(Z_rebuilt))`, distinct keys)!
        let keys = ZFrameKeys::generate(&z0_vk, &DEFAULT_Z_REC_LOG_HEIGHTS, 8)
            .expect("Z1/Z exact fixed point on real Z0 key");
        let z1_active_rows = keys
            .cached_z
            .values
            .chunks_exact(crate::schedule_dag::SCHEDULE_CACHED_WIDTH)
            .filter(|r| r[..7].iter().any(|&x| x != F::ZERO))
            .count();
        assert_eq!(keys.vk_z.params.m_stack, 20);
        assert_eq!(keys.vk_z.params.log_final, 8);
        assert_eq!(keys.vk_z.params.round_queries, vec![97, 82, 81]);
        assert_eq!(keys.vk_z.airs.len(), NUM_Z_REC_AIRS);
        eprintln!(
            "[2B-FIXED-POINT] real Z0 sched rows={active_rows}/32768 | Z1/Z sched rows={z1_active_rows}/32768 | Z m_stack={} log_final={} stacked_widths=({},{},{}) proof_bytes={}",
            keys.vk_z.params.m_stack,
            keys.vk_z.params.log_final,
            keys.vk_z.main_layout.width,
            keys.vk_z.pre_layout.width,
            keys.vk_z.fr_layout.width,
            vlean_zk_verify::expected_proof_bytes(&keys.vk_z).unwrap(),
        );
    }

    #[test]
    fn test_end_to_end_recursive_verification_and_negative_tamper() {
        let mut rng = os_rng().expect("os rng");

        // 1. Build and prove a real child `vlean-z0-1` proof with 16 statement PVs + W_wrap!
        let child_circuit = Circuit {
            airs: vec![Arc::new(ChildKeyEmptyAir), Arc::new(ChildStatementWrapAir)],
            log_heights: vec![2, 2], // 4 live rows -> padded 128
            cached: vec![],
        };
        let (mut child_pk, mut child_vk) =
            ZkSwirlEngine::keygen(&child_circuit).expect("child keygen");
        child_pk.vk.params.logup_pow_bits = 0;
        child_pk.vk.params.mu_pow_bits = 0;
        child_pk.vk.params.folding_pow_bits = 0;
        child_pk.vk.params.query_pow_bits = 0;
        child_pk.vk.params.base_pow_bits = 0;
        child_vk.params = child_pk.vk.params.clone();

        let before: Digest = core::array::from_fn(|_| random_f(&mut rng));
        let after: Digest = core::array::from_fn(|_| random_f(&mut rng));
        let mut stmt_pvs = Vec::with_capacity(16);
        stmt_pvs.extend_from_slice(&before);
        stmt_pvs.extend_from_slice(&after);
        let pv_sum: F = stmt_pvs.iter().copied().sum();

        let child_air0 = RowMajorMatrix::new(vec![F::ONE; 4], 1);
        let c0_val = random_f(&mut rng);
        let c1_val = pv_sum - c0_val;
        // All 4 rows satisfy c0 == c0_val so wrap-around row[4] == row[0] holds!
        let mut child_air1_vals = Vec::with_capacity(8);
        for _ in 0..4 {
            child_air1_vals.push(c0_val);
            child_air1_vals.push(c1_val);
        }
        let child_air1 = RowMajorMatrix::new(child_air1_vals, 2);

        let child_ctx = ProvingContext::new(vec![
            (0, AirProvingContext::new(vec![], child_air0, vec![])),
            (
                1,
                AirProvingContext::new(vec![], child_air1, stmt_pvs.clone()),
            ),
        ]);
        let child_proof = ZkSwirlEngine::prove(&child_pk, child_ctx).expect("prove child");
        let child_pvs = vec![vec![], stmt_pvs.clone()];
        ZkSwirlEngine::verify(&child_vk, &child_pvs, &child_proof).expect("verify child");

        // 2. Generate exact fixed-point (Z1, Z) keys over this real child VK!
        let small_heights: [usize; NUM_Z_REC_AIRS] = [
            0, 0, 0,
            15, // 0..3: ZKey, ZStmt, Unset, CachedScheduleDag (32768: fits 25-AIR Z1/Z [15,845])
            16, 12, 15, 5, 8, 12, // 4..9: P2, Tx, Exp, Pow, Range, Fold
            15, 15, 8, 8, 8, // 10..14: Merkle, Sponge, LogUp, LogUpMsg, AirClaim
            5, 5, 5, 8, 8, // 15..19: Libra, StackSC, EqWrap, EqPoly, StackQ
            12, 10, 12, 15, 5, // 20..24: Blinded, Cov, Target, Spot, WhirSC
        ];
        let keys = ZFrameKeys::generate(&child_vk, &small_heights, 8)
            .expect("exact Z1/Z fixed point on child");

        // 3. Preflight the real child proof & generate ALL 25 AIR traces of Z1!
        let pf = preflight_child_proof(0, &child_vk, &child_pvs, &child_proof)
            .expect("preflight real child proof");
        let (traces, z1_stmt_pvs) = generate_all_rec_traces(
            &child_vk,
            &keys.cached_z1,
            true,
            ZOp::Identity,
            ChildKind::Z0,
            None,
            &keys.z1_pvs,
            (before, after),
            None,
            &child_pvs,
            &pf,
            &small_heights,
        )
        .expect("generate all 25 Z1 traces");

        // Verify EVERY SINGLE ONE of the 25 AIRs' constraints on EVERY row against vk_z1!
        let mut z1_all_pvs = vec![Vec::new(); NUM_Z_REC_AIRS];
        z1_all_pvs[0] = keys.z1_pvs.to_vec();
        z1_all_pvs[1] = z1_stmt_pvs.to_vec();

        for (air_idx, trace) in traces.iter().enumerate() {
            let air_vk = &keys.vk_z1.airs[air_idx];
            let h = trace.height();
            let cached_vals: &[F] = if air_idx == SCHEDULE_DAG_AIR_IDX {
                &keys.cached_z1.values
            } else {
                &[]
            };
            for r in 0..h {
                let vals = eval_row_base_raw(
                    air_vk,
                    cached_vals,
                    &trace.values,
                    &z1_all_pvs[air_idx],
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
                        "Z1 AIR {air_idx} constraint {ci} failed at row {r}/{h}"
                    );
                }
            }
        }

        // 4. Negative tamper tests inside recursion:
        // (a) Forged child proof byte rejected before entering recursion!
        let mut forged = child_proof.clone();
        let mid = forged.len() / 2;
        forged[mid] ^= 1;
        assert!(preflight_child_proof(0, &child_vk, &child_pvs, &forged).is_err());

        // (b) Swapped child key (vk_digest mutated in z1_pvs) fails ZKeyAir constraints!
        let mut bad_z1_pvs = keys.z1_pvs;
        bad_z1_pvs[0] += F::ONE;
        let bad_key_vals = eval_row_base_raw(
            &keys.vk_z1.airs[0],
            &[],
            &traces[0].values,
            &bad_z1_pvs,
            0,
            0,
            F::ONE,
            F::ONE,
            F::ZERO,
        );
        assert!(keys.vk_z1.airs[0]
            .constraints
            .iter()
            .any(|&cid| bad_key_vals[cid] != F::ZERO));

        // (c) Broken W_wrap (tampered wrap_delta in EqWrapBaseAir) fails EqWrapBaseAir constraints!
        let mut bad_wrap = traces[17].values.clone();
        let wrap_w = crate::stacking_wrap::EqWrapBaseCols::<u8>::width();
        let last_wrap_row = pf.eq_wrap_specs[0].0 - 1;
        bad_wrap[last_wrap_row * wrap_w + wrap_w - D_EF] += F::ONE;
        let bad_wrap_vals = eval_row_base_raw(
            &keys.vk_z1.airs[17],
            &[],
            &bad_wrap,
            &[],
            last_wrap_row,
            last_wrap_row + 1,
            F::ZERO,
            F::ZERO,
            F::ONE,
        );
        assert!(keys.vk_z1.airs[17]
            .constraints
            .iter()
            .any(|&cid| bad_wrap_vals[cid] != F::ZERO));

        // (d) Tampered TranscriptAir initial capacity state (prev_state[8] != 0 on row 0) fails TranscriptAir!
        let mut bad_tx = traces[5].values.clone();
        bad_tx[20] += F::ONE; // prev_state[8] (first capacity limb) on row 0 (is_proof_start == 1)
        let bad_tx_vals = eval_row_base_raw(
            &keys.vk_z1.airs[5],
            &[],
            &bad_tx,
            &[],
            0,
            1,
            F::ONE,
            F::ZERO,
            F::ONE,
        );
        assert!(keys.vk_z1.airs[5]
            .constraints
            .iter()
            .any(|&cid| bad_tx_vals[cid] != F::ZERO));
    }
}
