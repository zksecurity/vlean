//! Recursion verifier AIRs for ZK-SWIRL (`vlean-z0-2`), built cleanly on top of
//! `openvm-stark-backend` and `vlean-zk-verify` without modifying upstream crates.

#![forbid(unsafe_code)]
#![allow(
    clippy::needless_range_loop,
    clippy::too_many_arguments,
    clippy::type_complexity
)]

pub mod base_case_cov;
pub mod base_case_spot;
pub mod base_case_target;
pub mod blinded_coeff;
pub mod eq_eval;
pub mod leaf_sponge;
pub mod libra_zerocheck;
pub mod logup_group;
pub mod primitives_gen;
pub mod salted_merkle;
pub mod schedule_dag;
pub mod stacking_wrap;
pub mod vlean_ops;
pub mod whir_rounds;
pub mod z_frame;
pub mod zk_frame_builder;
pub mod zk_header_openings;
pub mod zk_phase1;
pub mod zk_stacking_q;
pub mod zk_whir_driver;

use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
use vlean_zk_verify::transcript::{D_EF, EF, F};

/// BabyBear quartic binomial extension non-residue (`X^4 - 11`).
pub const BABYBEAR_EXT_W: u32 = 11;

#[inline]
pub fn ef_to_array(x: EF) -> [F; D_EF] {
    let s = <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&x);
    [s[0], s[1], s[2], s[3]]
}

#[inline]
pub fn ext_add<E: PrimeCharacteristicRing>(a: [E; D_EF], b: [E; D_EF]) -> [E; D_EF] {
    let [a0, a1, a2, a3] = a;
    let [b0, b1, b2, b3] = b;
    [a0 + b0, a1 + b1, a2 + b2, a3 + b3]
}

#[inline]
pub fn ext_sub<E: PrimeCharacteristicRing>(a: [E; D_EF], b: [E; D_EF]) -> [E; D_EF] {
    let [a0, a1, a2, a3] = a;
    let [b0, b1, b2, b3] = b;
    [a0 - b0, a1 - b1, a2 - b2, a3 - b3]
}

/// Exact multiplication in `F[X]/(X^4 - 11)` over arbitrary AIR expressions (degree 2).
#[inline]
pub fn ext_mul<E: PrimeCharacteristicRing>(a: [E; D_EF], b: [E; D_EF]) -> [E; D_EF] {
    let [a0, a1, a2, a3] = a;
    let [b0, b1, b2, b3] = b;
    let w = E::from_u32(BABYBEAR_EXT_W);
    let c0 = a0.clone() * b0.clone()
        + w.clone() * (a1.clone() * b3.clone() + a2.clone() * b2.clone() + a3.clone() * b1.clone());
    let c1 = a0.clone() * b1.clone()
        + a1.clone() * b0.clone()
        + w.clone() * (a2.clone() * b3.clone() + a3.clone() * b2.clone());
    let c2 = a0.clone() * b2.clone()
        + a1.clone() * b1.clone()
        + a2.clone() * b0.clone()
        + w * (a3.clone() * b3.clone());
    let c3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0;
    [c0, c1, c2, c3]
}

/// Scale an `EF` expression by a base-field expression (degree 2).
#[inline]
pub fn ext_scale<E: PrimeCharacteristicRing>(a: [E; D_EF], s: E) -> [E; D_EF] {
    let [a0, a1, a2, a3] = a;
    [a0 * s.clone(), a1 * s.clone(), a2 * s.clone(), a3 * s]
}

/// Assert two `EF` arrays are equal under `when`.
#[inline]
pub fn assert_ext_eq<AB: p3_air::AirBuilder>(
    b: &mut AB,
    lhs: [AB::Expr; D_EF],
    rhs: [AB::Expr; D_EF],
) {
    for (l, r) in lhs.into_iter().zip(rhs) {
        b.assert_eq(l, r);
    }
}

#[cfg(test)]
mod bus_balance_tests {
    use std::sync::Arc;

    use openvm_recursion_circuit::{
        bus::{Poseidon2CompressBus, TranscriptBus},
        primitives::bus::RightShiftBus,
    };
    use openvm_stark_backend::{
        air_builders::PartitionedAirBuilder,
        interaction::{BusIndex, InteractionBuilder},
        prover::{AirProvingContext, ProvingContext},
        AirRef, BaseAirWithPublicValues, PartitionedBaseAir,
    };
    use p3_air::{Air, BaseAir};
    use p3_field::{Field, PrimeCharacteristicRing};
    use p3_matrix::{dense::RowMajorMatrix, Matrix};
    use vlean_zk_prove::{
        extract::ColMajorMatrix,
        salted_merkle::{os_rng, random_ef, random_f, SaltedMerkleTree},
        Circuit, Engine, ZkSwirlEngine,
    };
    use vlean_zk_verify::{
        params::eval_poly_horner,
        transcript::{Digest, Poseidon2MerkleHasher, DIGEST_SIZE, D_EF, EF, F},
    };

    use crate::{
        base_case_cov::{
            generate_covector_trace, BaseCaseCovectorAir, CovectorStartBus, CovectorStream,
        },
        base_case_spot::{
            generate_spot_check_trace, BaseCaseSpotCheckAir, BaseCaseSpotResultBus,
            SpotCheckWitness,
        },
        base_case_target::{
            generate_base_case_target_trace, BaseCaseTargetAir, BaseCaseTargetResultBus,
            BaseCaseTargetTermBus, BaseCaseTargetWitness, BlindedCoeffLookupBus,
        },
        blinded_coeff::{
            generate_blinded_coeff_trace, BlindedCoeffTableAir, BlindedTranscriptBus,
            ProofBlindedPolys,
        },
        ef_to_array,
        logup_group::{
            generate_logup_group_trace, AirLogUpWitness, CommittedLogUpGroupAir, LogUpAirOutputBus,
            LogUpFractionInputBus, LogUpInteractionInputBus,
        },
        salted_merkle::{
            generate_salted_merkle_trace, CommitmentDescriptor, SaltedCommitmentsBus,
            SaltedMerkleBus, SaltedMerkleOpeningWitness, SaltedMerkleVerifyAir,
        },
    };

    /// Generic test-only companion AIR that sends/receives raw messages on one bus with multiplicity
    /// stored in column 0 (`msg = cols[1..=MSG_LEN]`, `count = cols[0]`) to verify exact bus balance
    /// end-to-end through `ZkSwirlEngine`.
    struct BusMirrorAir {
        bus: BusIndex,
        msg_len: usize,
    }
    impl BaseAir<F> for BusMirrorAir {
        fn width(&self) -> usize {
            1 + self.msg_len
        }
    }
    impl BaseAirWithPublicValues<F> for BusMirrorAir {}
    impl PartitionedBaseAir<F> for BusMirrorAir {}
    impl<AB: InteractionBuilder<F = F> + PartitionedAirBuilder> Air<AB> for BusMirrorAir {
        fn eval(&self, b: &mut AB) {
            let row: Vec<AB::Var> = {
                let main = b.common_main();
                main.row_slice(0).unwrap().to_vec()
            };
            let count: AB::Expr = row[0].into();
            let msg: Vec<AB::Expr> = row[1..].iter().map(|&v| v.into()).collect();
            b.push_interaction(self.bus, msg, count, 1);
        }
    }

    fn mirror_matrix(msg_len: usize, entries: &[(F, Vec<F>)], min_h: usize) -> RowMajorMatrix<F> {
        let w = 1 + msg_len;
        let h = entries.len().max(min_h).next_power_of_two();
        let mut vals = vec![F::ZERO; h * w];
        for (r, (cnt, msg)) in entries.iter().enumerate() {
            assert_eq!(msg.len(), msg_len);
            vals[r * w] = *cnt;
            vals[r * w + 1..(r + 1) * w].copy_from_slice(msg);
        }
        RowMajorMatrix::new(vals, w)
    }

    fn prove_and_verify_fast(
        airs: Vec<AirRef<vlean_zk_prove::SC>>,
        traces: Vec<RowMajorMatrix<F>>,
    ) -> eyre::Result<()> {
        let log_heights: Vec<usize> = traces
            .iter()
            .map(|t| t.height().trailing_zeros() as usize)
            .collect();
        let num_airs = airs.len();
        let circuit = Circuit {
            airs,
            log_heights,
            cached: vec![],
        };
        let (mut pk, mut vk) = ZkSwirlEngine::keygen(&circuit)?;
        pk.vk.params.logup_pow_bits = 0;
        pk.vk.params.mu_pow_bits = 0;
        pk.vk.params.folding_pow_bits = 0;
        pk.vk.params.query_pow_bits = 0;
        pk.vk.params.base_pow_bits = 0;
        vk.params = pk.vk.params.clone();

        let per_trace: Vec<(usize, AirProvingContext<vlean_zk_prove::Backend>)> = traces
            .into_iter()
            .enumerate()
            .map(|(i, m)| (i, AirProvingContext::new(vec![], m, vec![])))
            .collect();
        let proof = ZkSwirlEngine::prove(&pk, ProvingContext::new(per_trace))?;
        let pvs = vec![Vec::new(); num_airs];
        ZkSwirlEngine::verify(&vk, &pvs, &proof)
    }

    #[test]
    fn test_salted_merkle_balanced_buses_end_to_end_zk_swirl() {
        let hasher = Poseidon2MerkleHasher::new();
        let mut rng = os_rng().expect("os rng");

        // 1 salted coset tree (k=4, depth=3), 1 salted direct leaf (k=0, depth=4), 1 unsalted coset (k=4, depth=3)
        let coset_vals: Vec<F> = (0..128 * 3).map(|_| random_f(&mut rng)).collect();
        let coset_tree = SaltedMerkleTree::new(
            &hasher,
            ColMajorMatrix::new(coset_vals, 3, 128),
            16,
            &mut rng,
            true,
        );
        let (c_rows, c_salt, c_proof) = coset_tree.open(5);
        let c_digs: Vec<Digest> = c_rows.iter().map(|r| hasher.hash_leaf(r)).collect();

        let dir_vals: Vec<F> = (0..16 * 2).map(|_| random_f(&mut rng)).collect();
        let dir_tree = SaltedMerkleTree::new(
            &hasher,
            ColMajorMatrix::new(dir_vals, 2, 16),
            1,
            &mut rng,
            true,
        );
        let (d_rows, d_salt, d_proof) = dir_tree.open(11);
        let d_digs: Vec<Digest> = d_rows.iter().map(|r| hasher.hash_leaf(r)).collect();

        let pre_vals: Vec<F> = (0..128 * 2).map(|_| random_f(&mut rng)).collect();
        let pre_tree = SaltedMerkleTree::new(
            &hasher,
            ColMajorMatrix::new(pre_vals, 2, 128),
            16,
            &mut rng,
            false,
        );
        let (p_rows, _, p_proof) = pre_tree.open(2);
        let p_digs: Vec<Digest> = p_rows.iter().map(|r| hasher.hash_leaf(r)).collect();

        // Also include an extension-field opening (flattened 4*w F limbs) and a repeated query on index 5!
        let ef_vals: Vec<F> = (0..128 * 4).map(|_| random_f(&mut rng)).collect();
        let ef_tree = SaltedMerkleTree::new(
            &hasher,
            ColMajorMatrix::new(ef_vals, 4, 128),
            16,
            &mut rng,
            true,
        );
        let (e_rows, e_salt, e_proof) = ef_tree.open(3);
        let e_digs: Vec<Digest> = e_rows.iter().map(|r| hasher.hash_leaf(r)).collect();

        // Include a full canonical sample with NONZERO HIGH BITS (`bit_src = (0x123 << 3) | 5`),
        // testing that LeafSponge, SaltedMerkleVerify, and RightShift stay bit-for-bit balanced!
        let high_bits_sample = (0x123usize << 3) | 5;
        let openings = vec![
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 0,
                merkle_idx: high_bits_sample,
                desc: CommitmentDescriptor {
                    commit_major: 0,
                    commit_minor: 0,
                    tree_k: 4,
                    has_salt: true,
                    leaf_width: 3,
                    path_depth: 3,
                },
                leaf_digests: c_digs.clone(),
                salt: Some(c_salt),
                merkle_proof: c_proof.clone(),
                expected_root: coset_tree.root(),
            },
            // Repeated query at identical low path bits (index 5) with distinct high bits & query_idx
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 3,
                merkle_idx: 5,
                desc: CommitmentDescriptor {
                    commit_major: 0,
                    commit_minor: 0,
                    tree_k: 4,
                    has_salt: true,
                    leaf_width: 3,
                    path_depth: 3,
                },
                leaf_digests: c_digs,
                salt: Some(c_salt),
                merkle_proof: c_proof,
                expected_root: coset_tree.root(),
            },
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 1,
                merkle_idx: 11,
                desc: CommitmentDescriptor {
                    commit_major: 3,
                    commit_minor: 0,
                    tree_k: 0,
                    has_salt: true,
                    leaf_width: 2,
                    path_depth: 4,
                },
                leaf_digests: d_digs,
                salt: Some(d_salt),
                merkle_proof: d_proof,
                expected_root: dir_tree.root(),
            },
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 2,
                merkle_idx: 2,
                desc: CommitmentDescriptor {
                    commit_major: 0,
                    commit_minor: 1,
                    tree_k: 4,
                    has_salt: false,
                    leaf_width: 2,
                    path_depth: 3,
                },
                leaf_digests: p_digs,
                salt: None,
                merkle_proof: p_proof,
                expected_root: pre_tree.root(),
            },
            // Real EF coset opening (1 EF col = 4 F limbs per row)
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 4,
                merkle_idx: 3,
                desc: CommitmentDescriptor {
                    commit_major: 1,
                    commit_minor: 0,
                    tree_k: 4,
                    has_salt: true,
                    leaf_width: 4,
                    path_depth: 3,
                },
                leaf_digests: e_digs,
                salt: Some(e_salt),
                merkle_proof: e_proof,
                expected_root: ef_tree.root(),
            },
        ];

        let merkle_trace = generate_salted_merkle_trace(&hasher, &openings, 64).expect("trace");

        // Build exact matching producer messages for all 4 buses!
        let mut leaf_sends: Vec<(F, Vec<F>)> = Vec::new();
        let mut commit_adds: Vec<(F, Vec<F>)> = Vec::new();
        let mut shift_adds: Vec<(F, Vec<F>)> = Vec::new();
        let mut p2_adds: Vec<(F, Vec<F>)> = Vec::new();
        let mut p2_salt_adds: Vec<(F, Vec<F>)> = Vec::new();

        for op in &openings {
            let k = op.desc.tree_k;
            let has_salt = usize::from(op.desc.has_salt);
            let total_depth = k + has_salt + op.desc.path_depth + 1;
            // Send initial leaf digests onto merkle_verify_bus (bus 1)
            for (sub, &dig) in op.leaf_digests.iter().enumerate() {
                let mut m = Vec::with_capacity(14 + DIGEST_SIZE);
                m.push(F::from_usize(op.proof_idx));
                m.extend(dig);
                m.push(F::from_usize(op.merkle_idx));
                m.push(F::from_usize(op.query_idx));
                m.push(F::from_usize(op.merkle_idx));
                m.push(F::from_usize(total_depth));
                m.push(F::ZERO); // height = 0
                m.push(F::from_bool(k > 0)); // is_leaf
                m.push(F::from_usize(sub));
                m.push(F::from_usize(k));
                m.push(F::from_usize(has_salt));
                m.push(F::from_usize(op.desc.leaf_width));
                m.push(F::from_usize(op.desc.path_depth));
                m.push(F::from_usize(op.desc.commit_major));
                m.push(F::from_usize(op.desc.commit_minor));
                leaf_sends.push((F::ONE, m));
            }
            // Supply commitment descriptor + root on commitments_bus (bus 2, negative multiplicity = add_key)
            let mut cm = vec![
                F::from_usize(op.proof_idx),
                F::from_usize(op.desc.commit_major),
                F::from_usize(op.desc.commit_minor),
                F::from_usize(k),
                F::from_usize(has_salt),
                F::from_usize(op.desc.leaf_width),
                F::from_usize(op.desc.path_depth),
            ];
            cm.extend(op.expected_root);
            commit_adds.push((-F::ONE, cm));

            // Supply right shift `(merkle_idx, path_depth, 0)` on right_shift_bus (bus 3)
            shift_adds.push((
                -F::ONE,
                vec![
                    F::from_usize(op.merkle_idx),
                    F::from_usize(op.desc.path_depth),
                    F::from_usize(op.merkle_idx >> op.desc.path_depth),
                ],
            ));

            // Supply every Poseidon2 compression (bus 0)
            let mut level = op.leaf_digests.clone();
            for _ in 0..k {
                let mut next = Vec::with_capacity(level.len() / 2);
                for pair in level.as_chunks::<2>().0 {
                    let out = hasher.compress(pair[0], pair[1]);
                    let mut pm = Vec::with_capacity(24);
                    pm.extend(pair[0]);
                    pm.extend(pair[1]);
                    pm.extend(out);
                    p2_adds.push((-F::ONE, pm));
                    next.push(out);
                }
                level = next;
            }
            let mut cur = level[0];
            if let Some(s) = op.salt {
                let out = hasher.salt_compress(cur, s);
                let mut pm = Vec::with_capacity(24);
                pm.extend(cur);
                pm.extend(s);
                pm.extend(out);
                p2_salt_adds.push((-F::ONE, pm));
                cur = out;
            }
            let mut idx = op.merkle_idx;
            for &sib in &op.merkle_proof {
                let (l, r) = if idx & 1 == 0 { (cur, sib) } else { (sib, cur) };
                idx >>= 1;
                let out = hasher.compress(l, r);
                let mut pm = Vec::with_capacity(24);
                pm.extend(l);
                pm.extend(r);
                pm.extend(out);
                p2_adds.push((-F::ONE, pm));
                cur = out;
            }
        }

        // LookupBus::lookup_key pushes with count = +enabled, add_key pushes with -num_lookups;
        // PermutationCheckBus::send pushes +enabled, receive pushes -enabled.
        let airs: Vec<AirRef<vlean_zk_prove::SC>> = vec![
            Arc::new(SaltedMerkleVerifyAir {
                poseidon2_compress_bus: Poseidon2CompressBus::new(0),
                poseidon2_salt_compress_bus: Poseidon2CompressBus::new(4),
                merkle_verify_bus: SaltedMerkleBus::new(1),
                commitments_bus: SaltedCommitmentsBus::new(2),
                right_shift_bus: RightShiftBus::new(3),
                k: 4,
            }),
            Arc::new(BusMirrorAir {
                bus: 0,
                msg_len: 24,
            }),
            Arc::new(BusMirrorAir {
                bus: 4,
                msg_len: 24,
            }),
            Arc::new(BusMirrorAir {
                bus: 1,
                msg_len: 14 + DIGEST_SIZE,
            }),
            Arc::new(BusMirrorAir {
                bus: 2,
                msg_len: 7 + DIGEST_SIZE,
            }),
            Arc::new(BusMirrorAir { bus: 3, msg_len: 3 }),
        ];
        let traces = vec![
            merkle_trace,
            mirror_matrix(24, &p2_adds, 64),
            mirror_matrix(24, &p2_salt_adds, 8),
            mirror_matrix(14 + DIGEST_SIZE, &leaf_sends, 64),
            mirror_matrix(7 + DIGEST_SIZE, &commit_adds, 4),
            mirror_matrix(3, &shift_adds, 4),
        ];
        prove_and_verify_fast(airs, traces).expect("SaltedMerkleVerifyAir end-to-end ZK-SWIRL");
    }

    #[test]
    fn test_logup_and_spot_check_balanced_buses_end_to_end_zk_swirl() {
        let mut rng = os_rng().expect("os rng");
        let gamma_rg = random_ef(&mut rng);
        let items: Vec<(EF, EF)> = (0..5)
            .map(|_| (random_ef(&mut rng), random_ef(&mut rng)))
            .collect();
        let mut fr_g = EF::ZERO;
        for &(d, nu) in &items {
            fr_g += nu * d.inverse();
        }
        let (lg_trace, lg_out) = generate_logup_group_trace(
            &[
                AirLogUpWitness {
                    proof_idx: 0,
                    air_idx: 3,
                    gamma_rg,
                    groups: vec![(fr_g, items.clone())],
                },
                AirLogUpWitness {
                    proof_idx: 0,
                    air_idx: 4,
                    gamma_rg,
                    groups: vec![],
                },
            ],
            8,
        )
        .expect("lg trace");

        let mut lg_in_sends = Vec::new();
        for (ii, &(d, nu)) in items.iter().enumerate() {
            let mut m = vec![F::ZERO, F::from_usize(3), F::ZERO, F::from_usize(ii)];
            m.extend(ef_to_array(d));
            m.extend(ef_to_array(nu));
            lg_in_sends.push((F::ONE, m));
        }
        let mut lg_fr_sends = Vec::new();
        let mut fm = vec![F::ZERO, F::from_usize(3), F::ZERO];
        fm.extend(ef_to_array(fr_g));
        lg_fr_sends.push((F::ONE, fm));

        let mut lg_out_recvs = Vec::new();
        for (air_idx, num_groups, &(rg, fr)) in
            [(3usize, 1usize, &lg_out[0]), (4usize, 0usize, &lg_out[1])]
        {
            let mut om = vec![F::ZERO, F::from_usize(air_idx), F::from_usize(num_groups)];
            om.extend(ef_to_array(gamma_rg));
            om.extend(ef_to_array(rg));
            om.extend(ef_to_array(fr));
            lg_out_recvs.push((-F::ONE, om));
        }

        // Combine CommittedLogUpGroupAir + BlindedCoeffTableAir + BaseCaseCovectorAir +
        // BaseCaseTargetAir + BaseCaseSpotCheckAir in ONE multi-AIR ZK-SWIRL proof with real
        // producer-to-consumer bus wiring (BaseCaseCovectorAir -> BaseCaseTargetAir)!
        let gamma_fin = random_ef(&mut rng);
        // Blinded poly 0 (source): 4 message + 3 rand = 7 coeffs;
        // Blinded poly 1 (mask 0): 3 message + 2 rand = 5 coeffs!
        let src_coeffs: Vec<EF> = (0..7).map(|_| random_ef(&mut rng)).collect();
        let mask_coeffs: Vec<EF> = (0..5).map(|_| random_ef(&mut rng)).collect();
        let w_final: Vec<EF> = (0..4).map(|_| random_ef(&mut rng)).collect();

        // Generate real geometric covector stream for poly_id = 1 (mask 0) on BaseCaseCovectorAir!
        let r_pt = random_ef(&mut rng);
        let scale = random_ef(&mut rng);
        let (cov_trace, cov_terms) = generate_covector_trace(
            &[CovectorStream {
                proof_idx: 0,
                poly_id: 1,
                start_coeff_idx: 0,
                init_term: scale,
                point: r_pt,
                len: 3,
            }],
            8,
        )
        .expect("cov trace");

        let mut target_terms: Vec<(usize, usize, EF, EF)> =
            (0..4).map(|i| (0, i, src_coeffs[i], w_final[i])).collect();
        for t in &cov_terms {
            target_terms.push((t.poly_id, t.coeff_idx, mask_coeffs[t.coeff_idx], t.cov_val));
        }
        let joint_target = random_ef(&mut rng);
        let lhs_target: EF = target_terms
            .iter()
            .fold(EF::ZERO, |a, &(_, _, c, w)| a + c * w);
        let mu_g = lhs_target - gamma_fin * joint_target;

        let w = random_f(&mut rng);
        let carried_val = random_ef(&mut rng);
        let fresh_val = eval_poly_horner(&src_coeffs, w) - gamma_fin * carried_val;

        // Shared BlindedCoeffTableAir:
        // poly 0: [0..4] looked up 2x (Target + SpotCheck), [4..7] looked up 1x (SpotCheck);
        // poly 1: [0..3] looked up 1x (Target via BaseCaseCovectorAir), [3..5] looked up 0x.
        let poly0_with_mults: Vec<(EF, usize)> = src_coeffs
            .iter()
            .enumerate()
            .map(|(i, &c)| (c, if i < 4 { 2 } else { 1 }))
            .collect();
        let poly1_with_mults: Vec<(EF, usize)> = mask_coeffs
            .iter()
            .enumerate()
            .map(|(i, &c)| (c, if i < 3 { 1 } else { 0 }))
            .collect();
        let coeff_trace = generate_blinded_coeff_trace(
            &[ProofBlindedPolys {
                proof_idx: 0,
                tidx_start: 100,
                polys: vec![poly0_with_mults, poly1_with_mults],
            }],
            16,
        )
        .expect("coeff trace");

        let target_trace = generate_base_case_target_trace(
            &[BaseCaseTargetWitness {
                proof_idx: 0,
                terms: target_terms.clone(),
                mu_g,
                gamma_fin,
                joint_target,
            }],
            8,
        )
        .expect("target trace");

        let spot_trace = generate_spot_check_trace(
            &[SpotCheckWitness {
                proof_idx: 0,
                poly_id: 0,
                query_idx: 1,
                coeffs: src_coeffs.clone(),
                w,
                fresh_val,
                carried_val,
                gamma_fin,
            }],
            8,
        )
        .expect("spot trace");

        // Raw TranscriptBus supplies each EF limb of src_coeffs || mask_coeffs starting at tidx 100
        let mut raw_tx_sends = Vec::new();
        for (seq, &c) in src_coeffs.iter().chain(mask_coeffs.iter()).enumerate() {
            let arr = ef_to_array(c);
            for k in 0..D_EF {
                raw_tx_sends.push((
                    F::ONE,
                    vec![
                        F::ZERO,
                        F::from_usize(100 + seq * D_EF + k),
                        arr[k],
                        F::ZERO,
                    ],
                ));
            }
        }
        // Summary BlindedTranscriptBus receives `(proof_idx=0, tidx_start=100, total_coeffs=12, num_polys=2)`
        let tx_summary_recvs = vec![(
            -F::ONE,
            vec![
                F::ZERO,
                F::from_usize(100),
                F::from_usize(src_coeffs.len() + mask_coeffs.len()),
                F::from_usize(2),
            ],
        )];
        // CovectorStartBus supplies stream header `(proof_idx=0, poly_id=1, start=0, len=3, init=scale, point=r_pt)`
        let mut cov_start_msg = vec![F::ZERO, F::ONE, F::ZERO, F::from_usize(3)];
        cov_start_msg.extend(ef_to_array(scale));
        cov_start_msg.extend(ef_to_array(r_pt));
        let cov_start_sends = vec![(F::ONE, cov_start_msg)];
        // Only source terms (poly_id == 0) need mirror sends; poly_id == 1 comes directly from BaseCaseCovectorAir!
        let mut term_sends = Vec::new();
        for (cidx, &cov) in w_final.iter().enumerate() {
            let mut m = vec![F::ZERO, F::ZERO, F::from_usize(cidx)];
            m.extend(ef_to_array(cov));
            term_sends.push((F::ONE, m));
        }
        let mut target_recvs = Vec::new();
        let mut trm = vec![F::ZERO];
        trm.extend(ef_to_array(mu_g));
        trm.extend(ef_to_array(gamma_fin));
        trm.extend(ef_to_array(joint_target));
        target_recvs.push((-F::ONE, trm));

        let mut spot_recvs = Vec::new();
        let mut sm = vec![
            F::ZERO,
            F::ZERO,
            F::from_usize(src_coeffs.len()),
            F::from_usize(1),
            w,
        ];
        sm.extend(ef_to_array(fresh_val));
        sm.extend(ef_to_array(carried_val));
        sm.extend(ef_to_array(gamma_fin));
        spot_recvs.push((-F::ONE, sm));

        let airs: Vec<AirRef<vlean_zk_prove::SC>> = vec![
            Arc::new(CommittedLogUpGroupAir {
                input_bus: LogUpInteractionInputBus::new(0),
                fraction_bus: LogUpFractionInputBus::new(7),
                output_bus: LogUpAirOutputBus::new(1),
            }),
            Arc::new(BlindedCoeffTableAir {
                lookup_bus: BlindedCoeffLookupBus::new(2),
                raw_transcript_bus: TranscriptBus::new(8),
                transcript_bus: BlindedTranscriptBus::new(3),
            }),
            Arc::new(BaseCaseCovectorAir {
                start_bus: CovectorStartBus::new(9),
                term_bus: BaseCaseTargetTermBus::new(4),
            }),
            Arc::new(BaseCaseTargetAir {
                coeff_lookup_bus: BlindedCoeffLookupBus::new(2),
                term_bus: BaseCaseTargetTermBus::new(4),
                result_bus: BaseCaseTargetResultBus::new(5),
            }),
            Arc::new(BaseCaseSpotCheckAir {
                coeff_lookup_bus: BlindedCoeffLookupBus::new(2),
                result_bus: BaseCaseSpotResultBus::new(6),
            }),
            Arc::new(BusMirrorAir {
                bus: 0,
                msg_len: 4 + 2 * D_EF,
            }),
            Arc::new(BusMirrorAir {
                bus: 7,
                msg_len: 3 + D_EF,
            }),
            Arc::new(BusMirrorAir {
                bus: 1,
                msg_len: 3 + 3 * D_EF,
            }),
            Arc::new(BusMirrorAir { bus: 3, msg_len: 4 }),
            Arc::new(BusMirrorAir { bus: 8, msg_len: 4 }),
            Arc::new(BusMirrorAir {
                bus: 9,
                msg_len: 4 + 2 * D_EF,
            }),
            Arc::new(BusMirrorAir {
                bus: 4,
                msg_len: 3 + D_EF,
            }),
            Arc::new(BusMirrorAir {
                bus: 5,
                msg_len: 1 + 3 * D_EF,
            }),
            Arc::new(BusMirrorAir {
                bus: 6,
                msg_len: 5 + 3 * D_EF,
            }),
        ];
        let traces = vec![
            lg_trace,
            coeff_trace,
            cov_trace,
            target_trace,
            spot_trace,
            mirror_matrix(4 + 2 * D_EF, &lg_in_sends, 8),
            mirror_matrix(3 + D_EF, &lg_fr_sends, 4),
            mirror_matrix(3 + 3 * D_EF, &lg_out_recvs, 4),
            mirror_matrix(4, &tx_summary_recvs, 4),
            mirror_matrix(4, &raw_tx_sends, 64),
            mirror_matrix(4 + 2 * D_EF, &cov_start_sends, 4),
            mirror_matrix(3 + D_EF, &term_sends, 4),
            mirror_matrix(1 + 3 * D_EF, &target_recvs, 4),
            mirror_matrix(5 + 3 * D_EF, &spot_recvs, 4),
        ];
        prove_and_verify_fast(airs, traces).expect(
            "CommittedLogUpGroupAir + BlindedCoeffTableAir + BaseCaseCovectorAir + BaseCaseTargetAir + BaseCaseSpotCheckAir end-to-end ZK-SWIRL",
        );
    }
}
