//! Salted Merkle verification AIR supporting both coset trees (`tree_k = k`, `2^k` leaves) and
//! direct single-leaf trees (`tree_k = 0`, `1` leaf), with optional 8-limb leaf salt compression.
//!
//! Height & shift convention (explicitly matching AIR, tracegen, and `RightShiftBus`):
//! - `tree_k in {0, self.k}` (`0` for direct single-leaf trees, `self.k` for coset trees)
//! - `has_salt in {0, 1}` (`1` for salted witness/EF/mask trees, `0` for public `pre` tree)
//! - `total_depth = tree_k + has_salt + path_depth + 1`
//! - Phase 0 (`is_combining_leaves = 1`, only when `tree_k == self.k`): `2^k - 1` rows at heights
//!   `0..k-1`, `no_shift = 1`, emitting `coset_digest` at `(height = k, is_leaf = 0, leaf_sub_idx = 0)`.
//!   When `tree_k == 0`, the leaf hasher emits the leaf digest directly at `(height = 0, is_leaf = 0)`.
//! - Phase 1 (`is_salt_step = 1`, only when `has_salt == 1`): `1` row at `height = tree_k`,
//!   `no_shift = 1` (consumes NO path bit), receiving `coset_digest` on `left` (`recv_flag = 0`),
//!   holding the private 8-limb salt on `right`, compressing via `poseidon2_compress_bus`, and
//!   emitting `leaf_digest` at `(height = tree_k + 1, is_leaf = 0, current_idx = merkle_idx)`.
//! - Phase 2 (`no_shift = 0`): `path_depth` bit-shifting rows at heights
//!   `tree_k + has_salt .. total_depth - 2`, shifting `current_idx` right by 1 bit per row.
//! - Phase 3 (`is_last_merkle = 1`): `1` terminal equality row at `height = total_depth - 1`,
//!   `no_shift = 1` (consumes NO path bit), receiving root on `left` (`recv_flag = 0`), asserting
//!   `left == right == commitment` via `SaltedCommitmentsBus` (which binds the full descriptor
//!   `(commit_major, commit_minor, tree_k, has_salt, leaf_width, path_depth, commitment)`), and
//!   checking `merkle_idx_bit_src >> path_depth == current_idx_bit_src` via `RightShiftBus`.

use core::{array, borrow::Borrow};

use eyre::{ensure, Result};
use openvm_recursion_circuit::{
    bus::{Poseidon2CompressBus, Poseidon2CompressMessage},
    primitives::bus::{RightShiftBus, RightShiftMessage},
};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_zk_verify::transcript::{Digest, Poseidon2MerkleHasher, DIGEST_SIZE, F};

/// Full commitment descriptor bound on `SaltedCommitmentsBus` so a prover cannot skip the salt
/// step or forge `tree_k`, `leaf_width`, or `path_depth`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CommitmentDescriptor {
    pub commit_major: usize,
    pub commit_minor: usize,
    pub tree_k: usize,
    pub has_salt: bool,
    pub leaf_width: usize,
    pub path_depth: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct SaltedCommitmentsBus(pub LookupBus);

impl SaltedCommitmentsBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(LookupBus::new(bus_index))
    }

    pub fn lookup<AB: InteractionBuilder>(
        &self,
        b: &mut AB,
        proof_idx: AB::Expr,
        commit_major: AB::Expr,
        commit_minor: AB::Expr,
        tree_k: AB::Expr,
        has_salt: AB::Expr,
        leaf_width: AB::Expr,
        path_depth: AB::Expr,
        commitment: [AB::Expr; DIGEST_SIZE],
        enabled: AB::Expr,
    ) {
        let mut msg = Vec::with_capacity(7 + DIGEST_SIZE);
        msg.push(proof_idx);
        msg.push(commit_major);
        msg.push(commit_minor);
        msg.push(tree_k);
        msg.push(has_salt);
        msg.push(leaf_width);
        msg.push(path_depth);
        msg.extend(commitment);
        self.0.lookup_key(b, msg, enabled);
    }
}

#[derive(Clone, Copy, Debug)]
pub struct SaltedMerkleBus(pub PermutationCheckBus);

impl SaltedMerkleBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }

    #[allow(clippy::too_many_arguments)]
    fn pack<E>(
        proof_idx: E,
        value: [E; DIGEST_SIZE],
        merkle_idx_bit_src: E,
        query_idx: E,
        current_idx_bit_src: E,
        total_depth: E,
        height: E,
        is_leaf: E,
        leaf_sub_idx: E,
        tree_k: E,
        has_salt: E,
        leaf_width: E,
        path_depth: E,
        commit_major: E,
        commit_minor: E,
    ) -> Vec<E> {
        let mut msg = Vec::with_capacity(14 + DIGEST_SIZE);
        msg.push(proof_idx);
        msg.extend(value);
        msg.push(merkle_idx_bit_src);
        msg.push(query_idx);
        msg.push(current_idx_bit_src);
        msg.push(total_depth);
        msg.push(height);
        msg.push(is_leaf);
        msg.push(leaf_sub_idx);
        msg.push(tree_k);
        msg.push(has_salt);
        msg.push(leaf_width);
        msg.push(path_depth);
        msg.push(commit_major);
        msg.push(commit_minor);
        msg
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct SaltedMerkleVerifyCols<T> {
    pub proof_idx: T,
    pub query_idx: T,
    pub is_valid: T,
    pub is_last_merkle: T,
    pub is_combining_leaves: T,
    pub is_last_leaf: T,
    pub is_salt_step: T,
    pub leaf_sub_idx: T,
    pub tree_k: T,
    pub has_salt: T,
    pub leaf_width: T,
    pub path_depth: T,
    pub total_depth: T,
    pub height: T,
    pub merkle_idx_bit_src: T,
    pub current_idx_bit_src: T,
    pub left: [T; DIGEST_SIZE],
    pub right: [T; DIGEST_SIZE],
    /// 0 = receive left only, 1 = receive right only, 2 = receive both (leaf combining).
    pub recv_flag: T,
    pub commit_major: T,
    pub commit_minor: T,
    pub compression_output: [T; DIGEST_SIZE],
}

#[derive(Clone, Debug)]
pub struct SaltedMerkleVerifyAir {
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub poseidon2_salt_compress_bus: Poseidon2CompressBus,
    pub merkle_verify_bus: SaltedMerkleBus,
    pub commitments_bus: SaltedCommitmentsBus,
    pub right_shift_bus: RightShiftBus,
    pub k: usize,
}

impl BaseAir<F> for SaltedMerkleVerifyAir {
    fn width(&self) -> usize {
        SaltedMerkleVerifyCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for SaltedMerkleVerifyAir {}
impl PartitionedBaseAir<F> for SaltedMerkleVerifyAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for SaltedMerkleVerifyAir {
    fn eval(&self, builder: &mut AB) {
        let local_cols = {
            let main = builder.main();
            let row = main.row_slice(0).expect("window should have local row");
            let r: &SaltedMerkleVerifyCols<AB::Var> = (*row).borrow();
            *r
        };
        let l = &local_cols;

        builder.assert_bool(l.is_valid);
        builder.assert_bool(l.is_last_merkle);
        builder.assert_bool(l.is_combining_leaves);
        builder.assert_bool(l.is_last_leaf);
        builder.assert_bool(l.is_salt_step);
        builder.assert_bool(l.has_salt);
        builder.assert_tern(l.recv_flag);

        // Mutually exclusive no-shift modes: leaf combining, salt compression, terminal root check.
        let no_shift: AB::Expr = l.is_combining_leaves + l.is_salt_step + l.is_last_merkle;
        builder.assert_bool(no_shift.clone());

        // tree_k in {0, self.k}
        builder.assert_zero(l.tree_k * (l.tree_k - AB::Expr::from_usize(self.k)));

        // Every active mode implies is_valid == 1.
        builder.when(no_shift.clone()).assert_one(l.is_valid);

        // total_depth == tree_k + has_salt + path_depth + 1
        builder.when(l.is_valid).assert_eq(
            l.total_depth,
            l.tree_k + l.has_salt + l.path_depth + AB::Expr::ONE,
        );

        // Combining-leaves phase (tree_k == self.k)
        builder
            .when(l.is_combining_leaves)
            .assert_eq(l.tree_k, AB::Expr::from_usize(self.k));
        builder
            .when(l.is_combining_leaves)
            .assert_eq(l.recv_flag, AB::Expr::TWO);
        builder
            .when(l.is_combining_leaves)
            .assert_eq(l.merkle_idx_bit_src, l.current_idx_bit_src);
        builder
            .when(AB::Expr::ONE - l.is_combining_leaves)
            .assert_zero(l.leaf_sub_idx);
        builder
            .when(l.is_last_leaf)
            .assert_one(l.is_combining_leaves);
        builder.when(l.is_last_leaf).assert_zero(l.leaf_sub_idx);
        builder
            .when(l.is_last_leaf)
            .assert_eq(l.height + AB::Expr::ONE, l.tree_k);

        // Salt step (only when has_salt == 1, at height == tree_k, consumes NO path bit)
        builder.when(l.is_salt_step).assert_one(l.has_salt);
        builder.when(l.is_salt_step).assert_zero(l.recv_flag);
        builder.when(l.is_salt_step).assert_eq(l.height, l.tree_k);
        builder
            .when(l.is_salt_step)
            .assert_eq(l.merkle_idx_bit_src, l.current_idx_bit_src);

        // Terminal root check (no-shift row, receives root on left, asserts left == right == commit)
        builder.when(l.is_last_merkle).assert_zero(l.recv_flag);
        builder
            .when(l.is_last_merkle)
            .assert_eq(l.height + AB::Expr::ONE, l.total_depth);
        for i in 0..DIGEST_SIZE {
            builder
                .when(l.is_last_merkle)
                .assert_eq(l.left[i], l.right[i]);
        }

        // Standard path rows (is_valid == 1, no_shift == 0) must have boolean recv_flag
        builder
            .when(AB::Expr::ONE - l.is_combining_leaves)
            .assert_bool(l.recv_flag);

        // Child indices & receive multiplicities (max degree 3)
        let left_leaf_sub_idx = l.is_combining_leaves * l.leaf_sub_idx * AB::Expr::TWO;
        let right_leaf_sub_idx =
            l.is_combining_leaves * (l.leaf_sub_idx * AB::Expr::TWO + AB::Expr::ONE);

        let recv_left = (l.recv_flag - AB::Expr::ONE).square();
        let recv_right = l.recv_flag * (AB::Expr::from_u8(3) - l.recv_flag) * AB::F::TWO.inverse();

        let left_child_current_idx = l.current_idx_bit_src * (AB::Expr::TWO - no_shift.clone());
        let right_child_current_idx = left_child_current_idx.clone() + AB::Expr::ONE - no_shift;

        let recv_left_msg = SaltedMerkleBus::pack(
            l.proof_idx.into(),
            l.left.map(Into::into),
            l.merkle_idx_bit_src.into(),
            l.query_idx.into(),
            left_child_current_idx,
            l.total_depth.into(),
            l.height.into(),
            l.is_combining_leaves.into(),
            left_leaf_sub_idx,
            l.tree_k.into(),
            l.has_salt.into(),
            l.leaf_width.into(),
            l.path_depth.into(),
            l.commit_major.into(),
            l.commit_minor.into(),
        );
        self.merkle_verify_bus
            .0
            .receive(builder, recv_left_msg, l.is_valid * recv_left);

        let recv_right_msg = SaltedMerkleBus::pack(
            l.proof_idx.into(),
            l.right.map(Into::into),
            l.merkle_idx_bit_src.into(),
            l.query_idx.into(),
            right_child_current_idx,
            l.total_depth.into(),
            l.height.into(),
            l.is_combining_leaves.into(),
            right_leaf_sub_idx,
            l.tree_k.into(),
            l.has_salt.into(),
            l.leaf_width.into(),
            l.path_depth.into(),
            l.commit_major.into(),
            l.commit_minor.into(),
        );
        self.merkle_verify_bus
            .0
            .receive(builder, recv_right_msg, l.is_valid * recv_right);

        let send_msg = SaltedMerkleBus::pack(
            l.proof_idx.into(),
            l.compression_output.map(Into::into),
            l.merkle_idx_bit_src.into(),
            l.query_idx.into(),
            l.current_idx_bit_src.into(),
            l.total_depth.into(),
            l.height + AB::Expr::ONE,
            l.is_combining_leaves - l.is_last_leaf,
            l.leaf_sub_idx.into(),
            l.tree_k.into(),
            l.has_salt.into(),
            l.leaf_width.into(),
            l.path_depth.into(),
            l.commit_major.into(),
            l.commit_minor.into(),
        );
        self.merkle_verify_bus.0.send(
            builder,
            send_msg,
            l.is_valid * (AB::Expr::ONE - l.is_last_merkle),
        );

        self.commitments_bus.lookup(
            builder,
            l.proof_idx.into(),
            l.commit_major.into(),
            l.commit_minor.into(),
            l.tree_k.into(),
            l.has_salt.into(),
            l.leaf_width.into(),
            l.path_depth.into(),
            l.left.map(Into::into),
            l.is_valid * l.is_last_merkle,
        );

        self.right_shift_bus.lookup_key(
            builder,
            RightShiftMessage {
                input: l.merkle_idx_bit_src.into(),
                shift_bits: l.path_depth.into(),
                result: l.current_idx_bit_src.into(),
            },
            l.is_valid * l.is_last_merkle,
        );

        let poseidon2_input: [AB::Expr; 2 * DIGEST_SIZE] = array::from_fn(|i| {
            if i < DIGEST_SIZE {
                l.left[i].into()
            } else {
                l.right[i - DIGEST_SIZE].into()
            }
        });
        let poseidon2_output: [AB::Expr; DIGEST_SIZE] = l.compression_output.map(Into::into);
        // Unsalted internal & coset compressions route to `P_std` (`poseidon2_compress_bus`).
        // `is_last_merkle` and `is_salt_step` are mutually exclusive (`no_shift` is boolean).
        self.poseidon2_compress_bus.lookup_key(
            builder,
            Poseidon2CompressMessage {
                input: poseidon2_input.clone(),
                output: poseidon2_output.clone(),
            },
            l.is_valid * (AB::Expr::ONE - l.is_last_merkle - l.is_salt_step),
        );
        // Leaf-salt compressions route exclusively to `P_salt` (`poseidon2_salt_compress_bus`).
        self.poseidon2_salt_compress_bus.lookup_key(
            builder,
            Poseidon2CompressMessage {
                input: poseidon2_input,
                output: poseidon2_output,
            },
            l.is_salt_step,
        );
    }
}

/// Trace record for one salted (or unsalted) Merkle opening.
#[derive(Clone, Debug)]
pub struct SaltedMerkleOpeningWitness {
    pub proof_idx: usize,
    pub query_idx: usize,
    pub merkle_idx: usize,
    pub desc: CommitmentDescriptor,
    pub leaf_digests: Vec<Digest>,
    pub salt: Option<Digest>,
    pub merkle_proof: Vec<Digest>,
    pub expected_root: Digest,
}

/// Generate padded power-of-two trace rows for `SaltedMerkleVerifyAir`.
pub fn generate_salted_merkle_trace(
    hasher: &Poseidon2MerkleHasher,
    openings: &[SaltedMerkleOpeningWitness],
    min_height: usize,
) -> Result<RowMajorMatrix<F>> {
    let mut rows: Vec<SaltedMerkleVerifyCols<F>> = Vec::new();
    for op in openings {
        let k = op.desc.tree_k;
        let has_salt = usize::from(op.desc.has_salt);
        let path_depth = op.desc.path_depth;
        ensure!(
            op.leaf_digests.len() == (1usize << k),
            "leaf_digests len {} != 2^{k}",
            op.leaf_digests.len()
        );
        ensure!(
            op.salt.is_some() == op.desc.has_salt,
            "salt presence mismatch"
        );
        ensure!(
            op.merkle_proof.len() == path_depth,
            "merkle_proof len {} != path_depth {path_depth}",
            op.merkle_proof.len()
        );
        let total_depth = k + has_salt + path_depth + 1;
        let base_row = |height: usize, cur_idx: usize| SaltedMerkleVerifyCols {
            proof_idx: F::from_usize(op.proof_idx),
            query_idx: F::from_usize(op.query_idx),
            is_valid: F::ONE,
            is_last_merkle: F::ZERO,
            is_combining_leaves: F::ZERO,
            is_last_leaf: F::ZERO,
            is_salt_step: F::ZERO,
            leaf_sub_idx: F::ZERO,
            tree_k: F::from_usize(k),
            has_salt: F::from_usize(has_salt),
            leaf_width: F::from_usize(op.desc.leaf_width),
            path_depth: F::from_usize(path_depth),
            total_depth: F::from_usize(total_depth),
            height: F::from_usize(height),
            merkle_idx_bit_src: F::from_usize(op.merkle_idx),
            current_idx_bit_src: F::from_usize(cur_idx),
            left: [F::ZERO; DIGEST_SIZE],
            right: [F::ZERO; DIGEST_SIZE],
            recv_flag: F::ZERO,
            commit_major: F::from_usize(op.desc.commit_major),
            commit_minor: F::from_usize(op.desc.commit_minor),
            compression_output: [F::ZERO; DIGEST_SIZE],
        };

        // Phase 0: combine 2^k leaves (skipped when k == 0)
        let mut level = op.leaf_digests.clone();
        for h in 0..k {
            let mut next = Vec::with_capacity(level.len() / 2);
            for (sub_idx, pair) in level.as_chunks::<2>().0.iter().enumerate() {
                let out = hasher.compress(pair[0], pair[1]);
                let mut r = base_row(h, op.merkle_idx);
                r.is_combining_leaves = F::ONE;
                r.is_last_leaf = F::from_bool(h + 1 == k);
                r.leaf_sub_idx = F::from_usize(sub_idx);
                r.left = pair[0];
                r.right = pair[1];
                r.recv_flag = F::TWO;
                r.compression_output = out;
                rows.push(r);
                next.push(out);
            }
            level = next;
        }
        let mut cur_digest = level[0];

        // Phase 1: optional salt compression at height == k (no bit shift, dedicated P_salt)
        if let Some(salt) = op.salt {
            let out = hasher.salt_compress(cur_digest, salt);
            let mut r = base_row(k, op.merkle_idx);
            r.is_salt_step = F::ONE;
            r.left = cur_digest;
            r.right = salt;
            r.recv_flag = F::ZERO;
            r.compression_output = out;
            rows.push(r);
            cur_digest = out;
        }

        // Phase 2: path_depth bit-shifting compressions
        let mut cur_idx = op.merkle_idx;
        for (step, &sib) in op.merkle_proof.iter().enumerate() {
            let bit = cur_idx & 1;
            cur_idx >>= 1;
            let (left, right, recv_flag) = if bit == 0 {
                (cur_digest, sib, F::ZERO)
            } else {
                (sib, cur_digest, F::ONE)
            };
            let out = hasher.compress(left, right);
            let mut r = base_row(k + has_salt + step, cur_idx);
            r.left = left;
            r.right = right;
            r.recv_flag = recv_flag;
            r.compression_output = out;
            rows.push(r);
            cur_digest = out;
        }
        ensure!(
            cur_digest == op.expected_root,
            "computed Merkle root mismatch"
        );

        // Phase 3: terminal equality row (no bit shift)
        let mut term = base_row(total_depth - 1, cur_idx);
        term.is_last_merkle = F::ONE;
        term.left = cur_digest;
        term.right = cur_digest;
        term.recv_flag = F::ZERO;
        rows.push(term);
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, SaltedMerkleVerifyCols::default());
    let w = SaltedMerkleVerifyCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * w);
    for r in rows {
        let slice = row_to_array(&r);
        flat.extend_from_slice(&slice);
    }
    Ok(RowMajorMatrix::new(flat, w))
}

fn row_to_array(r: &SaltedMerkleVerifyCols<F>) -> [F; 43] {
    let mut out = [F::ZERO; 43];
    out[0] = r.proof_idx;
    out[1] = r.query_idx;
    out[2] = r.is_valid;
    out[3] = r.is_last_merkle;
    out[4] = r.is_combining_leaves;
    out[5] = r.is_last_leaf;
    out[6] = r.is_salt_step;
    out[7] = r.leaf_sub_idx;
    out[8] = r.tree_k;
    out[9] = r.has_salt;
    out[10] = r.leaf_width;
    out[11] = r.path_depth;
    out[12] = r.total_depth;
    out[13] = r.height;
    out[14] = r.merkle_idx_bit_src;
    out[15] = r.current_idx_bit_src;
    out[16..24].copy_from_slice(&r.left);
    out[24..32].copy_from_slice(&r.right);
    out[32] = r.recv_flag;
    out[33] = r.commit_major;
    out[34] = r.commit_minor;
    out[35..43].copy_from_slice(&r.compression_output);
    out
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_stark_backend::AirRef;
    use openvm_stark_sdk::config::baby_bear_poseidon2::BabyBearPoseidon2Config as SC;
    use p3_field::PrimeCharacteristicRing;
    use vlean_zk_prove::{
        extract::{eval_row_base_raw, extract_air_vk},
        salted_merkle::{os_rng, random_f, SaltedMerkleTree},
    };

    use super::*;

    fn test_air() -> SaltedMerkleVerifyAir {
        SaltedMerkleVerifyAir {
            poseidon2_compress_bus: Poseidon2CompressBus::new(0),
            poseidon2_salt_compress_bus: Poseidon2CompressBus::new(4),
            merkle_verify_bus: SaltedMerkleBus::new(1),
            commitments_bus: SaltedCommitmentsBus::new(2),
            right_shift_bus: RightShiftBus::new(3),
            k: 4,
        }
    }

    #[test]
    fn test_salted_merkle_air_coset_and_direct_leaf() {
        let hasher = Poseidon2MerkleHasher::new();
        let mut rng = os_rng().expect("os rng");

        // 1. Coset tree (tree_k = 4, 16 leaves/query, salted, path_depth = 3 -> height 128)
        let coset_vals: Vec<F> = (0..128 * 3).map(|_| random_f(&mut rng)).collect();
        let coset_mat = vlean_zk_prove::extract::ColMajorMatrix::new(coset_vals, 3, 128);
        let coset_tree = SaltedMerkleTree::new(&hasher, coset_mat, 16, &mut rng, true);
        let (rows, salt, proof) = coset_tree.open(5);
        let leaf_digests: Vec<Digest> = rows.iter().map(|r| hasher.hash_leaf(r)).collect();

        // 2. Direct single-leaf tree (tree_k = 0, 1 leaf/query, salted, path_depth = 5 -> height 32)
        let direct_vals: Vec<F> = (0..32 * 2).map(|_| random_f(&mut rng)).collect();
        let direct_mat = vlean_zk_prove::extract::ColMajorMatrix::new(direct_vals, 2, 32);
        let direct_tree = SaltedMerkleTree::new(&hasher, direct_mat, 1, &mut rng, true);
        let (drows, dsalt, dproof) = direct_tree.open(19);
        let d_digests: Vec<Digest> = drows.iter().map(|r| hasher.hash_leaf(r)).collect();

        // 3. Unsalted coset tree (tree_k = 4, has_salt = false, matching `pre` tree)
        let pre_vals: Vec<F> = (0..128 * 2).map(|_| random_f(&mut rng)).collect();
        let pre_mat = vlean_zk_prove::extract::ColMajorMatrix::new(pre_vals, 2, 128);
        let pre_tree = SaltedMerkleTree::new(&hasher, pre_mat, 16, &mut rng, false);
        let (prows, _, pproof) = pre_tree.open(3);
        let p_digests: Vec<Digest> = prows.iter().map(|r| hasher.hash_leaf(r)).collect();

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
                leaf_digests,
                salt: Some(salt),
                merkle_proof: proof,
                expected_root: coset_tree.root(),
            },
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 1,
                merkle_idx: 19,
                desc: CommitmentDescriptor {
                    commit_major: 3,
                    commit_minor: 0,
                    tree_k: 0,
                    has_salt: true,
                    leaf_width: 2,
                    path_depth: 5,
                },
                leaf_digests: d_digests,
                salt: Some(dsalt),
                merkle_proof: dproof,
                expected_root: direct_tree.root(),
            },
            SaltedMerkleOpeningWitness {
                proof_idx: 0,
                query_idx: 2,
                merkle_idx: 3,
                desc: CommitmentDescriptor {
                    commit_major: 0,
                    commit_minor: 1,
                    tree_k: 4,
                    has_salt: false,
                    leaf_width: 2,
                    path_depth: 3,
                },
                leaf_digests: p_digests,
                salt: None,
                merkle_proof: pproof,
                expected_root: pre_tree.root(),
            },
        ];

        let trace = generate_salted_merkle_trace(&hasher, &openings, 64).expect("trace");
        let h = trace.height();
        let air_ref: AirRef<SC> = Arc::new(test_air());
        let air_vk = extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");
        assert!(!air_vk.need_rot, "SaltedMerkleVerifyAir reads no next row");

        // Verify every constraint vanishes on every row of the honest trace.
        for r in 0..h {
            let vals = eval_row_base_raw(
                &air_vk,
                &[],
                &trace.values,
                &[],
                r,
                (r + 1) % h,
                F::from_bool(r == 0),
                F::from_bool(r + 1 == h),
                F::from_bool(r + 1 < h),
            );
            for (ci, &cid) in air_vk.constraints.iter().enumerate() {
                assert_eq!(vals[cid], F::ZERO, "constraint {ci} failed at row {r}");
            }
        }

        // Negative test: forging tree_k = 2 (neither 0 nor 4) fails constraint!
        let mut bad = trace.values.clone();
        bad[8] = F::TWO; // tree_k column on row 0
        let vals = eval_row_base_raw(&air_vk, &[], &bad, &[], 0, 1, F::ONE, F::ZERO, F::ONE);
        assert!(air_vk.constraints.iter().any(|&cid| vals[cid] != F::ZERO));

        // Negative test: setting is_salt_step = 1 on unsalted row fails constraint!
        let mut bad2 = trace.values.clone();
        let w = SaltedMerkleVerifyCols::<u8>::width();
        let unsalted_row = 15 + 1 + 3 + 1 + 1 + 5 + 1; // first row of opening 2 (has_salt=0)
        bad2[unsalted_row * w + 6] = F::ONE; // is_salt_step = 1
        let vals2 = eval_row_base_raw(
            &air_vk,
            &[],
            &bad2,
            &[],
            unsalted_row,
            unsalted_row + 1,
            F::ZERO,
            F::ZERO,
            F::ONE,
        );
        assert!(air_vk.constraints.iter().any(|&cid| vals2[cid] != F::ZERO));
    }
}
