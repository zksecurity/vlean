//! ZK-SWIRL proving engine implementing the vlean ZK Option 1 `Engine` contract.

#![forbid(unsafe_code)]
// The code follows the protocol's indices. An index also fails on a missing item, which an iterator
// would skip.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]

pub mod extract;
pub mod prover;
pub mod salted_merkle;
pub mod whir_prover;

use eyre::Result;
use openvm_cpu_backend::CpuBackend;
use openvm_stark_backend::{prover::ProvingContext, AirRef};
use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config;
use p3_matrix::dense::RowMajorMatrix;
use serde::{de::DeserializeOwned, Serialize};

pub use prover::ZkProvingKey;
pub use vlean_zk_verify::{
    expected_proof_bytes, verify, Digest, ZkSwirlParams, ZkVerifyingKey, CODEC_ID, CODEC_VERSION, F,
};

pub type SC = BabyBearPoseidon2Config;
pub type Backend = CpuBackend<SC>;
pub type PB = Backend;

/// Everything fixed about a ZK circuit. All tables are always present at these pinned heights.
pub struct Circuit {
    pub airs: Vec<AirRef<SC>>,
    pub log_heights: Vec<usize>,
    pub cached: Vec<(usize, RowMajorMatrix<F>)>,
}

/// Generic hiding STARK engine interface shared across Option 1 (`Z0`) and Option 2 (`Z1`/`Z`).
pub trait Engine {
    type ProvingKey;
    type VerifyingKey: Serialize + DeserializeOwned;

    fn keygen(circuit: &Circuit) -> Result<(Self::ProvingKey, Self::VerifyingKey)>;

    /// Draws all hiding randomness from the operating system (`getrandom`). Never deterministic.
    fn prove(key: &Self::ProvingKey, tables: ProvingContext<Backend>) -> Result<Vec<u8>>;

    fn verify(key: &Self::VerifyingKey, public_values: &[Vec<F>], proof: &[u8]) -> Result<()>;
}

/// Production ZK-SWIRL engine (`vlean-z0-2`, blowup 8, 100-bit Unique Decoding on randomized rates).
pub struct ZkSwirlEngine;

impl ZkSwirlEngine {
    /// Default blowup exponent (`2^3 = 8`).
    pub const DEFAULT_LOG_BLOWUP: usize = 3;

    /// Keygen with an explicit `log_final` parameter (e.g., `log_final = 8` for the `m_stack = 20`
    /// recursive `Z1`/`Z` frame), using universal doubling (`UniformDouble`).
    pub fn keygen_with_log_final(
        circuit: &Circuit,
        log_final: usize,
    ) -> Result<(ZkProvingKey, ZkVerifyingKey)> {
        prover::keygen_impl_with_log_final(circuit, Self::DEFAULT_LOG_BLOWUP, log_final, None)
    }

    /// Experimental opt-in keygen pinning `effective_live_height = live_height - 64` for tables in
    /// `reuse_trailing` (and universal doubling `max(2 * live_height, 128)` for all other tables).
    ///
    /// Production profiles must use [`Engine::keygen`] (universal doubling) until each reused AIR
    /// has a verified short-to-original trace extension law. `effective_live_height` is fixed inside
    /// `ZkVerifyingKey` and bound into `vk_digest`; `prove` rejects any witness that overflows a
    /// pinned `effective_live_height` or fails trailing-row transition/boundary checks.
    pub fn keygen_with_trailing_reuse(
        circuit: &Circuit,
        reuse_trailing: &[bool],
    ) -> Result<(ZkProvingKey, ZkVerifyingKey)> {
        prover::keygen_impl(circuit, Self::DEFAULT_LOG_BLOWUP, Some(reuse_trailing))
    }
}

impl Engine for ZkSwirlEngine {
    type ProvingKey = ZkProvingKey;
    type VerifyingKey = ZkVerifyingKey;

    fn keygen(circuit: &Circuit) -> Result<(Self::ProvingKey, Self::VerifyingKey)> {
        prover::keygen_impl(circuit, Self::DEFAULT_LOG_BLOWUP, None)
    }

    fn prove(key: &Self::ProvingKey, tables: ProvingContext<Backend>) -> Result<Vec<u8>> {
        prover::prove_impl(key, tables)
    }

    fn verify(key: &Self::VerifyingKey, public_values: &[Vec<F>], proof: &[u8]) -> Result<()> {
        vlean_zk_verify::verify(key, public_values, proof)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::{
        air_builders::PartitionedAirBuilder,
        interaction::{BusIndex, InteractionBuilder},
        prover::AirProvingContext,
        BaseAirWithPublicValues, PartitionedBaseAir,
    };
    use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
    use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
    use p3_matrix::Matrix;

    use super::*;

    /// Simple AIR with public value, cyclic wrap-around check, and balanced bus interaction.
    struct TestWrapAir;

    impl BaseAir<F> for TestWrapAir {
        fn width(&self) -> usize {
            2
        }
    }
    impl BaseAirWithPublicValues<F> for TestWrapAir {
        fn num_public_values(&self) -> usize {
            1
        }
    }
    impl PartitionedBaseAir<F> for TestWrapAir {}

    impl<AB> Air<AB> for TestWrapAir
    where
        AB: InteractionBuilder<F = F> + PartitionedAirBuilder + AirBuilderWithPublicValues,
    {
        fn eval(&self, b: &mut AB) {
            let (c0, c1, n0) = {
                let main = b.common_main();
                let cur = main.row_slice(0).unwrap();
                let nxt = main.row_slice(1).unwrap();
                (cur[0], cur[1], nxt[0])
            };
            let pv0: AB::Expr = b.public_values()[0].into();
            // col0 * col1 == pv0
            b.assert_zero(c0.into() * c1.into() - pv0);
            // Cyclic wrap-around constraint: on last row, next.col0 == cur.col0
            b.when_last_row().assert_eq(n0, c0);
            // Balanced bus interaction
            b.push_interaction(0 as BusIndex, [c0.into()], AB::Expr::ONE, 1);
            b.push_interaction(0 as BusIndex, [c0.into()], -AB::Expr::ONE, 1);
        }
    }

    /// Simple AIR with one cached main column and one common main column, zero-count on zero rows.
    struct TestCachedAir;

    impl BaseAir<F> for TestCachedAir {
        fn width(&self) -> usize {
            2
        }
    }
    impl BaseAirWithPublicValues<F> for TestCachedAir {
        fn num_public_values(&self) -> usize {
            0
        }
    }
    impl PartitionedBaseAir<F> for TestCachedAir {
        fn cached_main_widths(&self) -> Vec<usize> {
            vec![1]
        }
        fn common_main_width(&self) -> usize {
            1
        }
    }
    impl<AB> Air<AB> for TestCachedAir
    where
        AB: InteractionBuilder<F = F> + PartitionedAirBuilder + AirBuilderWithPublicValues,
    {
        fn eval(&self, b: &mut AB) {
            let (ca0, co0) = {
                let cached = b.cached_mains()[0].row_slice(0).unwrap();
                let common = b.common_main();
                let cur = common.row_slice(0).unwrap();
                (cached[0], cur[0])
            };
            b.assert_eq(co0, ca0);
            b.push_interaction(1 as BusIndex, [ca0.into()], co0.into(), 1);
            b.push_interaction(1 as BusIndex, [ca0.into()], -co0.into(), 1);
        }
    }

    #[test]
    fn test_duplex_transcript_matches_stark_backend() {
        use openvm_stark_backend::transcript::{duplex_sponge::DuplexSponge, FiatShamirTranscript};
        use vlean_zk_verify::transcript::{poseidon2_std, poseidon2_tx, DuplexTranscript, EF};

        let mut ours = DuplexTranscript::new();
        let mut theirs = DuplexSponge::<F, _, 16, 8>::from(poseidon2_tx());
        let mut stock_std = DuplexSponge::<F, _, 16, 8>::from(poseidon2_std());

        for i in 1u32..=19 {
            let v = F::from_u32(i * 12345);
            ours.observe(v);
            FiatShamirTranscript::<SC>::observe(&mut theirs, v);
            FiatShamirTranscript::<SC>::observe(&mut stock_std, v);
        }
        assert_ne!(
            ours.clone().sample(),
            FiatShamirTranscript::<SC>::sample(&mut stock_std)
        );
        for _ in 0..11 {
            assert_eq!(
                ours.sample(),
                FiatShamirTranscript::<SC>::sample(&mut theirs)
            );
        }
        let e = EF::from_basis_coefficients_slice(&[
            F::from_u32(7),
            F::from_u32(13),
            F::from_u32(29),
            F::from_u32(41),
        ])
        .unwrap();
        ours.observe_ext(e);
        FiatShamirTranscript::<SC>::observe_ext(&mut theirs, e);
        for _ in 0..5 {
            assert_eq!(
                ours.sample_ext(),
                FiatShamirTranscript::<SC>::sample_ext(&mut theirs)
            );
        }
        for bits in [1usize, 8, 16, 20] {
            assert_eq!(
                ours.sample_bits(bits) as u64,
                FiatShamirTranscript::<SC>::sample_bits(&mut theirs, bits)
            );
        }
        let w = F::from_u32(999);
        assert_eq!(
            ours.check_witness(4, w),
            FiatShamirTranscript::<SC>::check_witness(&mut theirs, 4, w)
        );
        assert_eq!(
            ours.sample(),
            FiatShamirTranscript::<SC>::sample(&mut theirs)
        );
    }

    #[test]
    fn test_engine_roundtrip_vk_binding_and_strict_codec() {
        let circuit = Circuit {
            airs: vec![Arc::new(TestWrapAir)],
            log_heights: vec![2], // 4 live rows -> padded to 128
            cached: vec![],
        };
        let (mut pk, mut vk) = ZkSwirlEngine::keygen(&circuit).expect("keygen");
        pk.vk.params.logup_pow_bits = 0;
        pk.vk.params.mu_pow_bits = 0;
        pk.vk.params.folding_pow_bits = 0;
        pk.vk.params.query_pow_bits = 0;
        pk.vk.params.base_pow_bits = 0;
        vk.params = pk.vk.params.clone();

        // Serialize/deserialize VK via bincode (contract requirement: Serialize + DeserializeOwned)
        let vk_bytes = bincode::serialize(&vk).expect("serialize vk");
        let vk_rt: ZkVerifyingKey = bincode::deserialize(&vk_bytes).expect("deserialize vk");
        assert_eq!(vk.digest_u32s(), vk_rt.digest_u32s());

        let make_ctx = |rows: [(u32, u32); 4], pv0: u32| {
            let vals: Vec<F> = rows
                .into_iter()
                .flat_map(|(a, b)| [F::from_u32(a), F::from_u32(b)])
                .collect();
            ProvingContext::new(vec![(
                0,
                AirProvingContext::new(
                    vec![],
                    RowMajorMatrix::new(vals, 2),
                    vec![F::from_u32(pv0)],
                ),
            )])
        };

        let pvs = vec![vec![F::ZERO]];
        let proof_bytes =
            ZkSwirlEngine::prove(&pk, make_ctx([(40, 0), (20, 0), (30, 0), (40, 0)], 0))
                .expect("prove");
        assert_eq!(
            proof_bytes.len(),
            expected_proof_bytes(&vk_rt).expect("proof size")
        );

        // 1. Honest proof verifies
        ZkSwirlEngine::verify(&vk_rt, &pvs, &proof_bytes).expect("honest verify");

        // 2. Second proof has identical byte length but distinct bytes & wire transcript_salt (OS randomness)
        let proof_bytes2 =
            ZkSwirlEngine::prove(&pk, make_ctx([(40, 0), (20, 0), (30, 0), (40, 0)], 0))
                .expect("prove 2");
        assert_eq!(proof_bytes.len(), proof_bytes2.len());
        assert_ne!(proof_bytes, proof_bytes2);
        assert_ne!(&proof_bytes[12..44], &proof_bytes2[12..44]);
        ZkSwirlEngine::verify(&vk_rt, &pvs, &proof_bytes2).expect("honest verify 2");

        // 2b. Tampering with wire `transcript_salt` (bytes 12..44) must fail verification
        let mut bad_salt = proof_bytes.clone();
        bad_salt[12] ^= 1;
        assert!(ZkSwirlEngine::verify(&vk_rt, &pvs, &bad_salt).is_err());

        // 3. Wrong public values rejected
        assert!(ZkSwirlEngine::verify(&vk_rt, &[vec![F::ONE]], &proof_bytes).is_err());
        assert!(ZkSwirlEngine::verify(&vk_rt, &[], &proof_bytes).is_err());

        // 4. Trailing bytes, truncation, bad magic, non-canonical field limb -> all rejected without panic
        let mut with_trailing = proof_bytes.clone();
        with_trailing.push(0);
        assert!(ZkSwirlEngine::verify(&vk_rt, &pvs, &with_trailing).is_err());
        assert!(
            ZkSwirlEngine::verify(&vk_rt, &pvs, &proof_bytes[..proof_bytes.len() - 1]).is_err()
        );
        assert!(ZkSwirlEngine::verify(&vk_rt, &pvs, b"").is_err());
        assert!(ZkSwirlEngine::verify(&vk_rt, &pvs, b"garbage").is_err());

        let mut bad_magic = proof_bytes.clone();
        bad_magic[0] ^= 1;
        assert!(ZkSwirlEngine::verify(&vk_rt, &pvs, &bad_magic).is_err());

        let mut non_canon = proof_bytes.clone();
        non_canon[12..16].copy_from_slice(&0x7800_0001u32.to_le_bytes());
        assert!(ZkSwirlEngine::verify(&vk_rt, &pvs, &non_canon).is_err());

        // 5. Full VK binding check: mutating a constraint constant in VK changes vk_digest and rejects proof
        let mut tampered_vk = vk_rt.clone();
        tampered_vk.airs[0]
            .nodes
            .push(vlean_zk_verify::air::DagNode::Const(7));
        assert_ne!(tampered_vk.digest_u32s(), vk_rt.digest_u32s());
        assert!(ZkSwirlEngine::verify(&tampered_vk, &pvs, &proof_bytes).is_err());

        // 6. Witness height mismatch rejected cleanly by `prove`
        let bad_h_ctx = ProvingContext::new(vec![(
            0,
            AirProvingContext::new(
                vec![],
                RowMajorMatrix::new(vec![F::ZERO; 16], 2),
                vec![F::ZERO],
            ),
        )]);
        assert!(ZkSwirlEngine::prove(&pk, bad_h_ctx).is_err());

        // 7. Forged wrap-around witness (`row[h_eff] != row[0]`) rejected by `W_wrap`
        let mut rng = salted_merkle::os_rng().expect("os rng");
        let pad_h = vk.airs[0].padded_height;
        let mut forged_cm = vec![F::ZERO; pad_h * 2];
        for (r, &v) in [10u32, 20, 30, 40].iter().enumerate() {
            forged_cm[r] = F::from_u32(v);
        }
        // Forge row[4] = 40 so last-row constraint passes ZeroCheck, while row[4] != row[0] = 10
        forged_cm[4] = F::from_u32(40);
        for r in 5..pad_h {
            forged_cm[r] = salted_merkle::random_f(&mut rng);
            forged_cm[pad_h + r] = salted_merkle::random_f(&mut rng);
        }
        let forged_mat = extract::ColMajorMatrix::new(forged_cm, 2, pad_h);
        let forged_proof =
            prover::prove_prepared(&pk, vec![forged_mat], &pvs, &mut rng).expect("forged prove");
        let forged_bytes =
            vlean_zk_verify::encode_proof(&vk, &forged_proof).expect("encode forged");
        assert!(
            ZkSwirlEngine::verify(&vk_rt, &pvs, &forged_bytes).is_err(),
            "forged wrap-around witness must be rejected"
        );
    }

    #[test]
    fn test_reuse_trailing_overflow_and_cached_air() {
        let mut cached_vals = vec![F::ZERO; 128];
        for r in 0..50 {
            cached_vals[r] = F::from_u32((r as u32) + 1);
        }
        let circuit = Circuit {
            airs: vec![Arc::new(TestCachedAir)],
            log_heights: vec![7], // live_height = 128
            cached: vec![(0, RowMajorMatrix::new(cached_vals.clone(), 1))],
        };
        let (mut pk, mut vk) =
            ZkSwirlEngine::keygen_with_trailing_reuse(&circuit, &[true]).expect("keygen reuse");
        assert_eq!(vk.airs[0].live_height, 128);
        assert_eq!(vk.airs[0].effective_live_height, 64);
        assert_eq!(vk.airs[0].padded_height, 128);

        pk.vk.params.logup_pow_bits = 0;
        pk.vk.params.mu_pow_bits = 0;
        pk.vk.params.folding_pow_bits = 0;
        pk.vk.params.query_pow_bits = 0;
        pk.vk.params.base_pow_bits = 0;
        vk.params = pk.vk.params.clone();

        let good_ctx = ProvingContext::new(vec![(
            0,
            AirProvingContext::new(vec![], RowMajorMatrix::new(cached_vals.clone(), 1), vec![]),
        )]);
        let proof = ZkSwirlEngine::prove(&pk, good_ctx).expect("prove reuse");
        ZkSwirlEngine::verify(&vk, &[vec![]], &proof).expect("verify reuse");

        // Witness overflowing pinned effective_live_height (non-zero at row 80) must be rejected
        let mut overflow_vals = cached_vals;
        overflow_vals[80] = F::from_u32(42);
        let bad_ctx = ProvingContext::new(vec![(
            0,
            AirProvingContext::new(vec![], RowMajorMatrix::new(overflow_vals, 1), vec![]),
        )]);
        assert!(
            ZkSwirlEngine::prove(&pk, bad_ctx).is_err(),
            "overflowing witness must be rejected"
        );
    }

    #[test]
    fn test_strict_codec_no_panic_fuzz() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        let circuit = Circuit {
            airs: vec![Arc::new(TestWrapAir)],
            log_heights: vec![2],
            cached: vec![],
        };
        let (_, vk) = ZkSwirlEngine::keygen(&circuit).expect("keygen");
        let pvs = vec![vec![F::ZERO]];
        let expected = expected_proof_bytes(&vk).expect("proof size");
        let mut rng = StdRng::seed_from_u64(0x5EED_C0DE);

        for len in [0, 1, 10, 12, 64, expected - 1, expected, expected + 1] {
            let mut buf = vec![0u8; len];
            rng.fill(&mut buf[..]);
            assert!(ZkSwirlEngine::verify(&vk, &pvs, &buf).is_err());
        }
        for pattern in [0u8, 1u8, 2u8] {
            let mut buf = vec![0u8; expected];
            buf[..10].copy_from_slice(vlean_zk_verify::codec::HEADER_MAGIC);
            buf[10..12].copy_from_slice(&CODEC_VERSION.to_le_bytes());
            match pattern {
                0 => rng.fill(&mut buf[12..]),
                1 => buf[12..].fill(0xFF),
                _ => {
                    for chunk in buf[12..].as_chunks_mut::<4>().0 {
                        chunk.copy_from_slice(&0x7800_0001u32.to_le_bytes());
                    }
                }
            }
            assert!(ZkSwirlEngine::verify(&vk, &pvs, &buf).is_err());
        }
    }

    #[test]
    fn test_vk_validate_bounds_and_bus_weight_limits() {
        let circuit = Circuit {
            airs: vec![Arc::new(TestWrapAir)],
            log_heights: vec![2],
            cached: vec![],
        };
        let (_, vk) = ZkSwirlEngine::keygen(&circuit).expect("keygen");

        // 1. Shift-overflow / oversized m_stack must return Err without panic
        let mut bad_shift = vk.clone();
        bad_shift.params.m_stack = 100;
        assert!(bad_shift.validate().is_err());
        assert!(expected_proof_bytes(&bad_shift).is_err());
        assert!(ZkSwirlEngine::verify(&bad_shift, &[vec![F::ZERO]], &[]).is_err());

        // 2. Oversized log_height on an AIR must return Err without panic
        let mut bad_air_h = vk.clone();
        bad_air_h.airs[0].log_height = 64;
        assert!(bad_air_h.validate().is_err());

        // 3. Per-bus weighted height >= BabyBear order must be rejected
        let mut bad_bus = vk.clone();
        bad_bus.airs[0].interactions[0].weight = 0x4000_0000; // 4 * 0x4000_0000 > BabyBear order
        assert!(bad_bus.validate().is_err());

        // 4. Lossless u32 weight encoding: weights differing only above BabyBear order change digest
        let mut w1 = vk.clone();
        let mut w2 = vk.clone();
        w1.airs[0].interactions[0].weight = 1;
        w2.airs[0].interactions[0].weight = 1 + 0x7800_0001;
        assert_ne!(w1.digest_u32s(), w2.digest_u32s());

        // 5. Aligned slice row_idx + len wrap-around must return Err without panic (debug & release)
        let mut bad_wrap = vk.clone();
        let len = 1usize << bad_wrap.main_layout.sorted_cols[0].2.log_height;
        bad_wrap.main_layout.sorted_cols[0].2.row_idx = usize::MAX - len + 1;
        assert!(bad_wrap.validate().is_err());
        assert!(ZkSwirlEngine::verify(&bad_wrap, &[vec![F::ZERO]], &[]).is_err());
    }

    #[test]
    fn test_reuse_trailing_rejects_dummy_trans_constraint_failure() {
        // AIR whose transition constraint requires col[0] == 1 on non-last rows (fails on all-zero tail).
        struct NonZeroDummyTransAir;
        impl BaseAir<F> for NonZeroDummyTransAir {
            fn width(&self) -> usize {
                1
            }
        }
        impl BaseAirWithPublicValues<F> for NonZeroDummyTransAir {}
        impl PartitionedBaseAir<F> for NonZeroDummyTransAir {}
        impl<AB: InteractionBuilder<F = F> + PartitionedAirBuilder> Air<AB> for NonZeroDummyTransAir {
            fn eval(&self, b: &mut AB) {
                let c0 = b.common_main().row_slice(0).unwrap()[0];
                b.when_transition().assert_one(c0);
                b.push_interaction(0 as BusIndex, [c0.into()], c0.into(), 1);
                b.push_interaction(0 as BusIndex, [c0.into()], -c0.into(), 1);
            }
        }

        let circuit = Circuit {
            airs: vec![Arc::new(NonZeroDummyTransAir)],
            log_heights: vec![7], // live_height = 128
            cached: vec![],
        };
        let (pk, _) = ZkSwirlEngine::keygen_with_trailing_reuse(&circuit, &[true]).expect("keygen");
        // All-zero witness: identical trailing rows, zero counts, new_last passes (when_transition=0),
        // but dummy_trans constraint (`when_transition().assert_one(0)`) MUST fail!
        let ctx = ProvingContext::new(vec![(
            0,
            AirProvingContext::new(vec![], RowMajorMatrix::new(vec![F::ZERO; 128], 1), vec![]),
        )]);
        assert!(
            ZkSwirlEngine::prove(&pk, ctx).is_err(),
            "dummy_trans constraint failure must be rejected"
        );
    }

    #[test]
    fn test_mixed_two_air_default_pow_and_16_pvs() {
        // Two AIRs: AIR 0 (live_height = 4, rotating) sends to bus 2;
        // AIR 1 (live_height = 256, non-rotating, 16 public limbs) receives from bus 2.
        // Sorted order is [1, 0]; witness is passed in reversed order (1 then 0); default 100-bit PoW unmodified!
        struct SenderRotAir;
        impl BaseAir<F> for SenderRotAir {
            fn width(&self) -> usize {
                1
            }
        }
        impl BaseAirWithPublicValues<F> for SenderRotAir {}
        impl PartitionedBaseAir<F> for SenderRotAir {}
        impl<AB: InteractionBuilder<F = F> + PartitionedAirBuilder> Air<AB> for SenderRotAir {
            fn eval(&self, b: &mut AB) {
                let (c0, n0) = {
                    let main = b.common_main();
                    (main.row_slice(0).unwrap()[0], main.row_slice(1).unwrap()[0])
                };
                b.when_last_row().assert_eq(n0, c0);
                b.push_interaction(2 as BusIndex, [c0.into()], AB::Expr::ONE, 1);
            }
        }

        struct Recv16PvAir;
        impl BaseAir<F> for Recv16PvAir {
            fn width(&self) -> usize {
                2
            }
        }
        impl BaseAirWithPublicValues<F> for Recv16PvAir {
            fn num_public_values(&self) -> usize {
                16
            }
        }
        impl PartitionedBaseAir<F> for Recv16PvAir {}
        impl<
                AB: InteractionBuilder<F = F> + PartitionedAirBuilder + AirBuilderWithPublicValues,
            > Air<AB> for Recv16PvAir
        {
            fn eval(&self, b: &mut AB) {
                let (c0, c1) = {
                    let main = b.common_main();
                    let row = main.row_slice(0).unwrap();
                    (row[0], row[1])
                };
                let pv_sum: AB::Expr = b
                    .public_values()
                    .iter()
                    .enumerate()
                    .fold(AB::Expr::ZERO, |acc, (i, &v)| {
                        acc + AB::Expr::from_usize(i + 1) * v.into()
                    });
                b.when_first_row().assert_eq(c0, pv_sum);
                b.push_interaction(2 as BusIndex, [c0.into()], -c1.into(), 1);
            }
        }

        let circuit = Circuit {
            airs: vec![Arc::new(SenderRotAir), Arc::new(Recv16PvAir)],
            log_heights: vec![2, 8], // 4 (padded 128) and 256 (padded 512) -> sorted_order = [1, 0]
            cached: vec![],
        };
        let (pk, vk) = ZkSwirlEngine::keygen(&circuit).expect("keygen");
        assert_eq!(vk.sorted_order, vec![1, 0]);
        assert!(vk.airs[0].need_rot);
        assert!(!vk.airs[1].need_rot);

        // 16 ordered public limbs on AIR 1
        let pvs1: Vec<F> = (1u32..=16).map(F::from_u32).collect();
        let pv_sum = pvs1
            .iter()
            .enumerate()
            .fold(F::ZERO, |acc, (i, &v)| acc + F::from_usize(i + 1) * v);

        // AIR 0 (4 rows): all equal to pv_sum (so wrap-around holds) -> sends 4 copies of pv_sum
        let air0_mat = RowMajorMatrix::new(vec![pv_sum; 4], 1);
        // AIR 1 (256 rows): row 0 has (pv_sum, 4) -> receives 4 copies of pv_sum; rest (0, 0)
        let mut air1_vals = vec![F::ZERO; 256 * 2];
        air1_vals[0] = pv_sum;
        air1_vals[1] = F::from_u32(4);
        let air1_mat = RowMajorMatrix::new(air1_vals, 2);

        // Pass witness in reversed AIR order (1 then 0)
        let ctx = ProvingContext::new(vec![
            (1, AirProvingContext::new(vec![], air1_mat, pvs1.clone())),
            (0, AirProvingContext::new(vec![], air0_mat, vec![])),
        ]);
        let proof = ZkSwirlEngine::prove(&pk, ctx).expect("prove default PoW");
        assert_eq!(proof.len(), expected_proof_bytes(&vk).expect("proof size"));

        let pvs = vec![vec![], pvs1.clone()];
        ZkSwirlEngine::verify(&vk, &pvs, &proof).expect("verify default PoW");

        // Swapping two public limbs on AIR 1 must be rejected!
        let mut swapped = pvs1;
        swapped.swap(0, 1);
        assert!(ZkSwirlEngine::verify(&vk, &[vec![], swapped], &proof).is_err());
    }

    #[test]
    fn test_keygen_geometry_boundary_before_allocation() {
        let blowup = ZkSwirlEngine::DEFAULT_LOG_BLOWUP; // 3

        // UniformDouble: live_log = 22 -> padded 23 -> m_stack 23 -> RS 26 < 27 (OK)
        let (_, m22, p22) =
            prover::plan_keygen_geometry(&[22], blowup, None).expect("doubled 22 ok");
        assert_eq!(m22, 23);
        assert_eq!(p22.m_stack + p22.log_blowup, 26);

        // UniformDouble: live_log = 23 -> padded 24 -> rounded m_stack 27 -> RS 30 >= 27 (Err before allocation!)
        assert!(prover::plan_keygen_geometry(&[23], blowup, None).is_err());
        let big_doubled = Circuit {
            airs: vec![Arc::new(TestWrapAir)],
            log_heights: vec![23],
            cached: vec![],
        };
        assert!(ZkSwirlEngine::keygen(&big_doubled).is_err());

        // ReuseTrailing: live_log = 23 -> padded 23 -> m_stack 23 -> RS 26 < 27 (OK)
        let (_, m23, p23) =
            prover::plan_keygen_geometry(&[23], blowup, Some(&[true])).expect("reused 23 ok");
        assert_eq!(m23, 23);
        assert_eq!(p23.m_stack + p23.log_blowup, 26);

        // ReuseTrailing: live_log = 24 -> padded 24 -> rounded m_stack 27 -> RS 30 >= 27 (Err before allocation!)
        assert!(prover::plan_keygen_geometry(&[24], blowup, Some(&[true])).is_err());
        let big_reused = Circuit {
            airs: vec![Arc::new(TestWrapAir)],
            log_heights: vec![24],
            cached: vec![],
        };
        assert!(ZkSwirlEngine::keygen_with_trailing_reuse(&big_reused, &[true]).is_err());

        // Recursive 20/8 profile: log_final = 8, n_max = 18 -> m_stack = 20, queries = [97, 82, 81]
        let (_, m20, p20) = prover::plan_keygen_geometry_with_log_final(&[17], blowup, 8, None)
            .expect("20/8 profile ok");
        assert_eq!(m20, 20);
        assert_eq!(p20.log_final, 8);
        assert_eq!(p20.round_queries, vec![97, 82, 81]);
    }

    #[test]
    fn test_compact_base_merkle_matches_salted_merkle_bit_for_bit() {
        use crate::{
            extract::ColMajorMatrix,
            salted_merkle::{
                random_f, zk_rs_encode_base_matrix, CompactBaseMerkle, SaltedMerkleTree,
            },
        };
        use rand::SeedableRng;
        use vlean_zk_verify::transcript::Poseidon2MerkleHasher;

        let hasher = Poseidon2MerkleHasher::new();
        for width in [0usize, 1, 7, 8, 9, 17] {
            for salted in [false, true] {
                let height = 16usize;
                let log_blowup = 3usize;
                let rand_len = if salted { 4 } else { 0 };
                let rpq = 4usize;
                let mut init_rng = rand::rngs::StdRng::seed_from_u64(100 + width as u64);
                let vals: Vec<F> = (0..height * width)
                    .map(|_| random_f(&mut init_rng))
                    .collect();
                let mat = ColMajorMatrix::new(vals, width, height);

                let mut rng1 = rand::rngs::StdRng::seed_from_u64(999);
                let (cw, rands1) =
                    zk_rs_encode_base_matrix(log_blowup, rand_len, &mat, &mut rng1, salted);
                let ref_tree = SaltedMerkleTree::new(&hasher, cw, rpq, &mut rng1, salted);

                let mut rng2 = rand::rngs::StdRng::seed_from_u64(999);
                let (compact_tree, rands2) = CompactBaseMerkle::commit_base_matrix(
                    &hasher, log_blowup, rand_len, &mat, rpq, &mut rng2, salted, salted,
                );

                assert_eq!(compact_tree.root(), ref_tree.root(), "width={width}");
                assert_eq!(compact_tree.salts, ref_tree.salts, "width={width}");
                assert_eq!(
                    compact_tree.digest_layers, ref_tree.digest_layers,
                    "width={width}"
                );
                assert_eq!(rands2, rands1, "width={width}");

                let indices = [0usize, 3, 7, 15, 31];
                let batch = compact_tree.open_batch(&mat, &rands2, log_blowup, &indices);
                for (q, &idx) in indices.iter().enumerate() {
                    assert_eq!(batch[q], ref_tree.open(idx), "width={width} idx={idx}");
                }
            }
        }
    }

    #[test]
    fn test_degenerate_challenge_retry_success_exhaustion_and_fast_fail() {
        use prover::{run_with_degenerate_retry, DegenerateChallenge, MAX_ATTEMPTS};

        // 1. Retries on DegenerateChallenge and succeeds on the final attempt (`is_last == true`).
        let mut calls = 0usize;
        let mut saw_last = false;
        let ok = run_with_degenerate_retry(|attempt, is_last| {
            assert_eq!(attempt, calls);
            calls += 1;
            if attempt + 1 < MAX_ATTEMPTS {
                assert!(!is_last);
                Err(eyre::Report::new(DegenerateChallenge(
                    "synthetic degenerate challenge".into(),
                )))
            } else {
                saw_last = is_last;
                Ok(42usize)
            }
        })
        .expect("final attempt should succeed");
        assert_eq!(ok, 42);
        assert_eq!(calls, MAX_ATTEMPTS);
        assert!(saw_last);

        // 2. Exhausting all MAX_ATTEMPTS degenerate challenges returns Err after exactly MAX_ATTEMPTS.
        let mut calls = 0usize;
        let err = run_with_degenerate_retry::<()>(|_attempt, _is_last| {
            calls += 1;
            Err(eyre::Report::new(DegenerateChallenge(
                "always degenerate".into(),
            )))
        })
        .expect_err("exhaustion must fail");
        assert_eq!(calls, MAX_ATTEMPTS);
        assert!(err.downcast_ref::<DegenerateChallenge>().is_some());

        // 3. Ordinary (non-degenerate) witness/bus error fails immediately on attempt 0 with 0 retries.
        let mut calls = 0usize;
        let err = run_with_degenerate_retry::<()>(|_attempt, _is_last| {
            calls += 1;
            eyre::bail!("unsatisfied bus balance")
        })
        .expect_err("ordinary error must fail immediately");
        assert_eq!(calls, 1);
        assert!(err.downcast_ref::<DegenerateChallenge>().is_none());
    }
}
