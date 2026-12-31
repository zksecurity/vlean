//! Recursion verifier AIRs for ZK-SWIRL (`vlean-z0-1`), built cleanly on top of
//! `openvm-stark-backend` and `vlean-zk-verify` without modifying upstream crates.

#![forbid(unsafe_code)]

pub mod base_case_cov;
pub mod base_case_spot;
pub mod base_case_target;
pub mod libra_zerocheck;
pub mod logup_group;
pub mod salted_merkle;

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
        bus::Poseidon2CompressBus, primitives::bus::RightShiftBus,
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
        base_case_spot::{
            generate_spot_check_trace, BaseCaseSpotCheckAir, BaseCaseSpotResultBus,
            SpotCheckWitness,
        },
        ef_to_array,
        logup_group::{
            generate_logup_group_trace, AirLogUpWitness, CommittedLogUpGroupAir,
            LogUpAirOutputBus, LogUpInteractionInputBus,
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
        let coset_tree = SaltedMerkleTree::new(&hasher, ColMajorMatrix::new(coset_vals, 3, 128), 16, &mut rng, true);
        let (c_rows, c_salt, c_proof) = coset_tree.open(5);
        let c_digs: Vec<Digest> = c_rows.iter().map(|r| hasher.hash_slice(r)).collect();

        let dir_vals: Vec<F> = (0..16 * 2).map(|_| random_f(&mut rng)).collect();
        let dir_tree = SaltedMerkleTree::new(&hasher, ColMajorMatrix::new(dir_vals, 2, 16), 1, &mut rng, true);
        let (d_rows, d_salt, d_proof) = dir_tree.open(11);
        let d_digs: Vec<Digest> = d_rows.iter().map(|r| hasher.hash_slice(r)).collect();

        let pre_vals: Vec<F> = (0..128 * 2).map(|_| random_f(&mut rng)).collect();
        let pre_tree = SaltedMerkleTree::new(&hasher, ColMajorMatrix::new(pre_vals, 2, 128), 16, &mut rng, false);
        let (p_rows, _, p_proof) = pre_tree.open(2);
        let p_digs: Vec<Digest> = p_rows.iter().map(|r| hasher.hash_slice(r)).collect();

        let openings = vec![
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 0,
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
        ];

        let merkle_trace = generate_salted_merkle_trace(&hasher, &openings, 64).expect("trace");

        // Build exact matching producer messages for all 4 buses!
        let mut leaf_sends: Vec<(F, Vec<F>)> = Vec::new();
        let mut commit_adds: Vec<(F, Vec<F>)> = Vec::new();
        let mut shift_adds: Vec<(F, Vec<F>)> = Vec::new();
        let mut p2_adds: Vec<(F, Vec<F>)> = Vec::new();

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
                for pair in level.chunks_exact(2) {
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
                let out = hasher.compress(cur, s);
                let mut pm = Vec::with_capacity(24);
                pm.extend(cur);
                pm.extend(s);
                pm.extend(out);
                p2_adds.push((-F::ONE, pm));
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
                merkle_verify_bus: SaltedMerkleBus::new(1),
                commitments_bus: SaltedCommitmentsBus::new(2),
                right_shift_bus: RightShiftBus::new(3),
                k: 4,
            }),
            Arc::new(BusMirrorAir { bus: 0, msg_len: 24 }),
            Arc::new(BusMirrorAir { bus: 1, msg_len: 14 + DIGEST_SIZE }),
            Arc::new(BusMirrorAir { bus: 2, msg_len: 7 + DIGEST_SIZE }),
            Arc::new(BusMirrorAir { bus: 3, msg_len: 3 }),
        ];
        let traces = vec![
            merkle_trace,
            mirror_matrix(24, &p2_adds, 64),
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
            &[AirLogUpWitness {
                proof_idx: 0,
                air_idx: 3,
                gamma_rg,
                groups: vec![(fr_g, items.clone())],
            }],
            8,
        )
        .expect("lg trace");

        let mut lg_in_sends = Vec::new();
        for &(d, nu) in &items {
            let mut m = vec![F::ZERO, F::from_usize(3)];
            m.extend(ef_to_array(d));
            m.extend(ef_to_array(nu));
            lg_in_sends.push((F::ONE, m));
        }
        let mut lg_out_recvs = Vec::new();
        let mut om = vec![F::ZERO, F::from_usize(3)];
        om.extend(ef_to_array(gamma_rg));
        om.extend(ef_to_array(lg_out[0].0));
        om.extend(ef_to_array(lg_out[0].1));
        lg_out_recvs.push((-F::ONE, om));

        // Combine with BaseCaseSpotCheckAir (short length 7 -> 4 + 3 chunks) in one multi-AIR ZK-SWIRL proof!
        let gamma_fin = random_ef(&mut rng);
        let coeffs: Vec<EF> = (0..7).map(|_| random_ef(&mut rng)).collect();
        let w = random_f(&mut rng);
        let carried_val = random_ef(&mut rng);
        let fresh_val = eval_poly_horner(&coeffs, w) - gamma_fin * carried_val;
        let spot_trace = generate_spot_check_trace(
            &[SpotCheckWitness {
                proof_idx: 0,
                poly_id: 2,
                query_idx: 1,
                coeffs,
                w,
                fresh_val,
                carried_val,
                gamma_fin,
            }],
            8,
        )
        .expect("spot trace");
        let mut spot_recvs = Vec::new();
        let mut sm = vec![F::ZERO, F::from_usize(2), F::from_usize(1), w];
        sm.extend(ef_to_array(fresh_val));
        sm.extend(ef_to_array(carried_val));
        sm.extend(ef_to_array(gamma_fin));
        spot_recvs.push((-F::ONE, sm));

        let airs: Vec<AirRef<vlean_zk_prove::SC>> = vec![
            Arc::new(CommittedLogUpGroupAir {
                input_bus: LogUpInteractionInputBus::new(0),
                output_bus: LogUpAirOutputBus::new(1),
            }),
            Arc::new(BaseCaseSpotCheckAir {
                result_bus: BaseCaseSpotResultBus::new(2),
            }),
            Arc::new(BusMirrorAir { bus: 0, msg_len: 2 + 2 * D_EF }),
            Arc::new(BusMirrorAir { bus: 1, msg_len: 2 + 3 * D_EF }),
            Arc::new(BusMirrorAir { bus: 2, msg_len: 4 + 3 * D_EF }),
        ];
        let traces = vec![
            lg_trace,
            spot_trace,
            mirror_matrix(2 + 2 * D_EF, &lg_in_sends, 8),
            mirror_matrix(2 + 3 * D_EF, &lg_out_recvs, 4),
            mirror_matrix(4 + 3 * D_EF, &spot_recvs, 4),
        ];
        prove_and_verify_fast(airs, traces)
            .expect("CommittedLogUpGroupAir + BaseCaseSpotCheckAir end-to-end ZK-SWIRL");
    }
}
