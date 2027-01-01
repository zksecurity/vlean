//! Unified `PaddingFreeSponge<Poseidon2BabyBear<16>, 16, 8, 8>` leaf hasher & round-0 `mu`-batcher.
//!
//! Matches `vlean_zk_verify::transcript::Poseidon2MerkleHasher::hash_slice` bit-for-bit using
//! OpenVM's public `Poseidon2PermuteBus` (rate 8, width 16):
//! - Each row absorbs up to 8 base-field limbs `vals[0..8]` gated by monotonic boolean `mask[0..8]`:
//!   `in_state[j] = mask[j] * vals[j] + (1 - mask[j]) * prev_state[j]` (`j < 8`),
//!   `in_state[8..16] = prev_state[8..16]`, `post_state = permute(in_state)`.
//! - On `is_last == 1`, emits `post_state[0..8]` directly onto `SaltedMerkleBus` for
//!   `SaltedMerkleVerifyAir`.
//! - Simultaneously, on round-0 initial openings (`is_mu_batch == 1`), accumulates
//!   `mu_acc += sum_{j=0}^7 mask[j] * mu_pow[j] * vals[j]` across chunks so ONE table handles both
//!   leaf hashing and `mu`-batching at degree <= 3.

use core::borrow::Borrow;

use eyre::{ensure, Result};
use openvm_poseidon2_air::POSEIDON2_WIDTH;
use openvm_recursion_circuit::bus::{Poseidon2PermuteBus, Poseidon2PermuteMessage};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use p3_symmetric::Permutation;
use vlean_zk_verify::transcript::{poseidon2_std, DIGEST_SIZE, DOM_LEAF, D_EF, EF, F, RATE};

use crate::{
    assert_ext_eq, ef_to_array, ext_add, ext_mul, ext_scale,
    salted_merkle::{CommitmentDescriptor, SaltedMerkleBus},
};

/// Output bus for round-0 `mu`-batched leaf values `(proof_idx, query_idx, commit_minor,
/// coset_row, mu_start_pow[4], mu_acc[4])`.
#[derive(Clone, Copy, Debug)]
pub struct LeafMuBatchBus(pub PermutationCheckBus);
impl LeafMuBatchBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Output bus for opened EF values from non-initial/BaseCase leaf rows
/// `(proof_idx, commit_major, commit_minor, query_idx, coset_row, ef_idx, val[4])`.
#[derive(Clone, Copy, Debug)]
pub struct OpenedEfBus(pub PermutationCheckBus);
impl OpenedEfBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct LeafSpongeCols<T> {
    pub is_valid: T,
    pub proof_idx: T,
    pub query_idx: T,
    pub merkle_idx_bit_src: T,
    pub coset_row: T,
    pub total_depth: T,
    pub tree_k: T,
    pub has_salt: T,
    pub leaf_width: T,
    pub path_depth: T,
    pub commit_major: T,
    pub commit_minor: T,
    /// `1` iff `tree_k > 0` (sent as `is_leaf` to `SaltedMerkleBus`).
    pub merkle_is_leaf: T,

    pub is_first: T,
    pub is_last: T,
    pub is_cont: T,
    /// Mode flags: `is_mu_batch` (round-0 initial base-field rows), `emit_ef0`, `emit_ef1`
    /// (EF limbs `vals[0..4]` and `vals[4..8]` on non-initial/BaseCase openings).
    pub is_mu_batch: T,
    pub emit_ef0: T,
    pub emit_ef1: T,
    /// Base EF index for `emit_ef0` (`emit_ef1` uses `ef_idx + 1`).
    pub ef_idx: T,
    /// Number of absorbed `F` limbs so far (must equal `leaf_width` on `is_last`).
    pub absorbed_acc: T,
    /// Monotonic active mask for the up to 8 `F` limbs in this chunk.
    pub mask: [T; RATE],
    /// Raw base-field limbs absorbed in this chunk.
    pub vals: [T; RATE],
    /// Sponge state before overwrite, after overwrite (permutation input), and after permutation.
    pub prev_state: [T; POSEIDON2_WIDTH],
    pub in_state: [T; POSEIDON2_WIDTH],
    pub post_state: [T; POSEIDON2_WIDTH],

    /// Running `mu` batching state (active when `is_mu_batch == 1`).
    pub mu: [T; D_EF],
    pub mu_start_pow: [T; D_EF],
    pub mu_pows: [[T; D_EF]; RATE],
    pub next_mu_pow: [T; D_EF],
    pub prev_mu_acc: [T; D_EF],
    pub mu_acc: [T; D_EF],
    /// Precomputed `masked_val[j] = mask[j] * vals[j]` so `mu_pows[j] * masked_val[j]` is degree 2!
    pub masked_vals: [T; RATE],
}

#[derive(Clone, Debug)]
pub struct LeafSpongeAir {
    pub poseidon2_permute_bus: Poseidon2PermuteBus,
    pub merkle_verify_bus: SaltedMerkleBus,
    pub mu_batch_bus: LeafMuBatchBus,
    pub opened_ef_bus: OpenedEfBus,
}

impl BaseAir<F> for LeafSpongeAir {
    fn width(&self) -> usize {
        LeafSpongeCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for LeafSpongeAir {}
impl PartitionedBaseAir<F> for LeafSpongeAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for LeafSpongeAir {
    fn eval(&self, builder: &mut AB) {
        let (l, n) = {
            let main = builder.main();
            let loc = main.row_slice(0).expect("local row");
            let nxt = main.row_slice(1).expect("next row");
            let lr: &LeafSpongeCols<AB::Var> = (*loc).borrow();
            let nr: &LeafSpongeCols<AB::Var> = (*nxt).borrow();
            (*lr, *nr)
        };

        for bit in [
            l.is_valid,
            l.has_salt,
            l.merkle_is_leaf,
            l.is_first,
            l.is_last,
            l.is_cont,
            l.is_mu_batch,
            l.emit_ef0,
            l.emit_ef1,
        ] {
            builder.assert_bool(bit);
        }
        builder.assert_eq(l.is_cont, l.is_valid * (AB::Expr::ONE - l.is_first));
        builder.when_first_row().assert_zero(l.is_cont);
        builder.when(l.is_first).assert_one(l.is_valid);
        builder.when(l.is_last).assert_one(l.is_valid);
        builder.when(l.is_mu_batch).assert_one(l.is_valid);
        builder.when(l.emit_ef0).assert_one(l.is_valid);
        builder.when(l.emit_ef1).assert_one(l.emit_ef0);

        // Monotonic mask; valid rows absorb at least 1 limb; non-last rows absorb all 8 limbs.
        let mut chunk_count = AB::Expr::ZERO;
        for j in 0..RATE {
            builder.assert_bool(l.mask[j]);
            chunk_count += l.mask[j].into();
            if j + 1 < RATE {
                builder
                    .when(AB::Expr::ONE - l.mask[j])
                    .assert_zero(l.mask[j + 1]);
            }
            // Overwrite mode: in_state[j] = prev_state[j] + mask[j] * (vals[j] - prev_state[j]) (deg 2)
            builder.assert_eq(
                l.in_state[j],
                l.prev_state[j] + l.mask[j] * (l.vals[j] - l.prev_state[j]),
            );
            builder.assert_eq(l.masked_vals[j], l.mask[j] * l.vals[j]);
        }
        for j in RATE..POSEIDON2_WIDTH {
            builder.assert_eq(l.in_state[j], l.prev_state[j]);
        }
        builder.assert_eq(l.mask[0], l.is_valid);
        builder
            .when(l.is_valid - l.is_last)
            .assert_one(l.mask[RATE - 1]);

        // Sponge init: prev_state == [0^8 || DOM_LEAF, leaf_width, 0^6] and absorbed_acc == chunk_count on is_first;
        // absorbed_acc == leaf_width on is_last.
        for j in 0..POSEIDON2_WIDTH {
            if j == RATE {
                builder
                    .when(l.is_first)
                    .assert_eq(l.prev_state[j], AB::Expr::from_u32(DOM_LEAF));
            } else if j == RATE + 1 {
                builder
                    .when(l.is_first)
                    .assert_eq(l.prev_state[j], l.leaf_width);
            } else {
                builder.when(l.is_first).assert_zero(l.prev_state[j]);
            }
        }
        builder
            .when(l.is_first)
            .assert_eq(l.absorbed_acc, chunk_count.clone());
        builder
            .when(l.is_last)
            .assert_eq(l.absorbed_acc, l.leaf_width);

        // Zero-EF helper & mu-batching recurrence (all <= degree 3!)
        let zero_ef = [
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
            AB::Expr::ZERO,
        ];
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.prev_mu_acc.map(Into::into),
            zero_ef,
        );
        assert_ext_eq(
            &mut builder.when(l.is_first),
            l.mu_pows[0].map(Into::into),
            l.mu_start_pow.map(Into::into),
        );
        let mu_expr = l.mu.map(Into::into);
        for j in 0..RATE {
            let next_p = ext_mul(l.mu_pows[j].map(Into::into), mu_expr.clone());
            let target = if j + 1 < RATE {
                l.mu_pows[j + 1].map(Into::into)
            } else {
                l.next_mu_pow.map(Into::into)
            };
            assert_ext_eq(&mut builder.when(l.is_mu_batch), target, next_p);
        }
        let mut acc = l.prev_mu_acc.map(Into::into);
        for j in 0..RATE {
            acc = ext_add(
                acc,
                ext_scale(l.mu_pows[j].map(Into::into), l.masked_vals[j].into()),
            );
        }
        assert_ext_eq(
            &mut builder.when(l.is_mu_batch),
            l.mu_acc.map(Into::into),
            acc,
        );

        // Transitions across chunks of one leaf row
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
            (n.query_idx, l.query_idx),
            (n.merkle_idx_bit_src, l.merkle_idx_bit_src),
            (n.coset_row, l.coset_row),
            (n.total_depth, l.total_depth),
            (n.tree_k, l.tree_k),
            (n.has_salt, l.has_salt),
            (n.leaf_width, l.leaf_width),
            (n.path_depth, l.path_depth),
            (n.commit_major, l.commit_major),
            (n.commit_minor, l.commit_minor),
            (n.merkle_is_leaf, l.merkle_is_leaf),
            (n.is_mu_batch, l.is_mu_batch),
        ] {
            builder.when_transition().when(n.is_cont).assert_eq(nv, lv);
        }
        for j in 0..POSEIDON2_WIDTH {
            builder
                .when_transition()
                .when(n.is_cont)
                .assert_eq(n.prev_state[j], l.post_state[j]);
        }
        // Track absorbed_acc across chunks
        let mut next_chunk_count = AB::Expr::ZERO;
        for j in 0..RATE {
            next_chunk_count += n.mask[j].into();
        }
        builder
            .when_transition()
            .when(n.is_cont)
            .assert_eq(n.absorbed_acc, l.absorbed_acc + next_chunk_count);

        // Carry mu-batching state across chunks
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.mu.map(Into::into),
            l.mu.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.mu_start_pow.map(Into::into),
            l.mu_start_pow.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.mu_pows[0].map(Into::into),
            l.next_mu_pow.map(Into::into),
        );
        assert_ext_eq(
            &mut builder.when_transition().when(n.is_cont),
            n.prev_mu_acc.map(Into::into),
            l.mu_acc.map(Into::into),
        );

        builder
            .when_transition()
            .when(l.is_valid - n.is_cont)
            .assert_one(l.is_last);
        builder
            .when_last_row()
            .when(l.is_valid)
            .assert_one(l.is_last);

        // 1. Lookup Poseidon2 permutation for every valid chunk
        self.poseidon2_permute_bus.lookup_key(
            builder,
            Poseidon2PermuteMessage {
                input: l.in_state,
                output: l.post_state,
            },
            l.is_valid,
        );

        // 2. Send final leaf digest onto SaltedMerkleBus on is_last == 1
        let mut mm = Vec::with_capacity(14 + DIGEST_SIZE);
        mm.push(l.proof_idx.into());
        mm.extend(l.post_state[..DIGEST_SIZE].iter().map(|&x| x.into()));
        mm.push(l.merkle_idx_bit_src.into());
        mm.push(l.query_idx.into());
        mm.push(l.merkle_idx_bit_src.into());
        mm.push(l.total_depth.into());
        mm.push(AB::Expr::ZERO); // height = 0
        mm.push(l.merkle_is_leaf.into());
        mm.push(l.coset_row.into());
        mm.push(l.tree_k.into());
        mm.push(l.has_salt.into());
        mm.push(l.leaf_width.into());
        mm.push(l.path_depth.into());
        mm.push(l.commit_major.into());
        mm.push(l.commit_minor.into());
        self.merkle_verify_bus.0.send(builder, mm, l.is_last);

        // Require commit_major == 0 whenever round-0 mu-batching is enabled
        builder.when(l.is_mu_batch).assert_zero(l.commit_major);

        // 3. Emit round-0 mu-batched leaf contribution on is_last * is_mu_batch
        let mut bm = Vec::with_capacity(5 + 3 * D_EF);
        bm.push(l.proof_idx.into());
        bm.push(l.query_idx.into());
        bm.push(l.merkle_idx_bit_src.into());
        bm.push(l.commit_minor.into());
        bm.push(l.coset_row.into());
        bm.extend(l.mu.map(Into::into));
        bm.extend(l.mu_start_pow.map(Into::into));
        bm.extend(l.mu_acc.map(Into::into));
        self.mu_batch_bus
            .0
            .send(builder, bm, l.is_last * l.is_mu_batch);

        // 4. Emit EF values on non-initial/BaseCase leaf rows (bound to exact sampled merkle_idx_bit_src)
        let mut ef0_msg = Vec::with_capacity(7 + D_EF);
        ef0_msg.push(l.proof_idx.into());
        ef0_msg.push(l.commit_major.into());
        ef0_msg.push(l.commit_minor.into());
        ef0_msg.push(l.query_idx.into());
        ef0_msg.push(l.merkle_idx_bit_src.into());
        ef0_msg.push(l.coset_row.into());
        ef0_msg.push(l.ef_idx.into());
        ef0_msg.extend(l.vals[0..D_EF].iter().map(|&x| x.into()));
        self.opened_ef_bus.0.send(builder, ef0_msg, l.emit_ef0);

        let mut ef1_msg = Vec::with_capacity(7 + D_EF);
        ef1_msg.push(l.proof_idx.into());
        ef1_msg.push(l.commit_major.into());
        ef1_msg.push(l.commit_minor.into());
        ef1_msg.push(l.query_idx.into());
        ef1_msg.push(l.merkle_idx_bit_src.into());
        ef1_msg.push(l.coset_row.into());
        ef1_msg.push(l.ef_idx + AB::Expr::ONE);
        ef1_msg.extend(l.vals[D_EF..2 * D_EF].iter().map(|&x| x.into()));
        self.opened_ef_bus.0.send(builder, ef1_msg, l.emit_ef1);
    }
}

/// Witness for one opened Merkle leaf row hashed by `LeafSpongeAir`.
#[derive(Clone, Debug)]
pub struct LeafSpongeWitness {
    pub proof_idx: usize,
    pub query_idx: usize,
    pub merkle_idx_bit_src: F,
    pub coset_row: usize,
    pub desc: CommitmentDescriptor,
    pub vals: Vec<F>,
    /// If `Some((mu, mu_start_pow))`, runs round-0 `mu`-batching across `vals`.
    pub mu_batch: Option<(EF, EF)>,
    /// If `true`, emits each 4-limb `EF` slice onto `OpenedEfBus`.
    pub emit_ef: bool,
}

/// Generate padded power-of-two trace for `LeafSpongeAir`, returning `(matrix, perm_inputs, digests, mu_accs)`.
pub fn generate_leaf_sponge_trace(
    witnesses: &[LeafSpongeWitness],
    min_height: usize,
) -> Result<(
    RowMajorMatrix<F>,
    Vec<[F; POSEIDON2_WIDTH]>,
    Vec<[F; DIGEST_SIZE]>,
    Vec<EF>,
)> {
    let perm = poseidon2_std();
    let mut rows: Vec<LeafSpongeCols<F>> = Vec::new();
    let mut perm_inputs = Vec::new();
    let mut digests = Vec::with_capacity(witnesses.len());
    let mut mu_accs = Vec::with_capacity(witnesses.len());

    for w in witnesses {
        ensure!(!w.vals.is_empty(), "empty leaf row");
        ensure!(
            w.vals.len() == w.desc.leaf_width,
            "leaf len {} != desc.leaf_width {}",
            w.vals.len(),
            w.desc.leaf_width
        );
        if w.emit_ef {
            ensure!(
                w.vals.len() % D_EF == 0,
                "emit_ef requires multiple of 4 limbs"
            );
        }
        let has_salt = usize::from(w.desc.has_salt);
        let total_depth = w.desc.tree_k + has_salt + w.desc.path_depth + 1;
        let num_chunks = w.vals.len().div_ceil(RATE);
        let (is_mu, mu, mu_start) = match w.mu_batch {
            Some((m, s)) => (true, m, s),
            None => (false, EF::ZERO, EF::ZERO),
        };

        let mut state = [F::ZERO; POSEIDON2_WIDTH];
        state[RATE] = F::from_u32(DOM_LEAF);
        state[RATE + 1] = F::from_usize(w.desc.leaf_width);
        let mut absorbed = 0usize;
        let mut cur_mu_pow = mu_start;
        let mut mu_acc = EF::ZERO;

        for (ci, chunk) in w.vals.chunks(RATE).enumerate() {
            let is_first = ci == 0;
            let is_last = ci + 1 == num_chunks;
            let prev_state = state;
            let mut mask = [F::ZERO; RATE];
            let mut vals = [F::ZERO; RATE];
            let mut masked_vals = [F::ZERO; RATE];
            let mut in_state = prev_state;
            for (j, &v) in chunk.iter().enumerate() {
                mask[j] = F::ONE;
                vals[j] = v;
                masked_vals[j] = v;
                in_state[j] = v;
            }
            let mut post_state = in_state;
            perm.permute_mut(&mut post_state);
            perm_inputs.push(in_state);
            state = post_state;
            absorbed += chunk.len();

            let prev_mu_acc = mu_acc;
            let mut mu_pows = [[F::ZERO; D_EF]; RATE];
            let mut next_mu_pow = EF::ZERO;
            if is_mu {
                let mut mp = cur_mu_pow;
                for j in 0..RATE {
                    mu_pows[j] = ef_to_array(mp);
                    if j < chunk.len() {
                        mu_acc += mp * chunk[j];
                    }
                    mp *= mu;
                }
                next_mu_pow = mp;
                cur_mu_pow = mp;
            }

            let emit_ef0 = w.emit_ef;
            let emit_ef1 = w.emit_ef && chunk.len() > D_EF;

            rows.push(LeafSpongeCols {
                is_valid: F::ONE,
                proof_idx: F::from_usize(w.proof_idx),
                query_idx: F::from_usize(w.query_idx),
                merkle_idx_bit_src: w.merkle_idx_bit_src,
                coset_row: F::from_usize(w.coset_row),
                total_depth: F::from_usize(total_depth),
                tree_k: F::from_usize(w.desc.tree_k),
                has_salt: F::from_bool(w.desc.has_salt),
                leaf_width: F::from_usize(w.desc.leaf_width),
                path_depth: F::from_usize(w.desc.path_depth),
                commit_major: F::from_usize(w.desc.commit_major),
                commit_minor: F::from_usize(w.desc.commit_minor),
                merkle_is_leaf: F::from_bool(w.desc.tree_k > 0),
                is_first: F::from_bool(is_first),
                is_last: F::from_bool(is_last),
                is_cont: F::from_bool(!is_first),
                is_mu_batch: F::from_bool(is_mu),
                emit_ef0: F::from_bool(emit_ef0),
                emit_ef1: F::from_bool(emit_ef1),
                ef_idx: F::from_usize(2 * ci),
                absorbed_acc: F::from_usize(absorbed),
                mask,
                vals,
                prev_state,
                in_state,
                post_state,
                mu: ef_to_array(mu),
                mu_start_pow: ef_to_array(mu_start),
                mu_pows,
                next_mu_pow: ef_to_array(next_mu_pow),
                prev_mu_acc: ef_to_array(prev_mu_acc),
                mu_acc: ef_to_array(mu_acc),
                masked_vals,
            });
        }
        let mut dig = [F::ZERO; DIGEST_SIZE];
        dig.copy_from_slice(&state[..DIGEST_SIZE]);
        digests.push(dig);
        mu_accs.push(mu_acc);
    }

    let height = rows.len().max(min_height).next_power_of_two();
    rows.resize(height, LeafSpongeCols::default());
    let width = LeafSpongeCols::<u8>::width();
    let mut flat = Vec::with_capacity(height * width);
    for r in rows {
        flat.extend_from_slice(&[
            r.is_valid,
            r.proof_idx,
            r.query_idx,
            r.merkle_idx_bit_src,
            r.coset_row,
            r.total_depth,
            r.tree_k,
            r.has_salt,
            r.leaf_width,
            r.path_depth,
            r.commit_major,
            r.commit_minor,
            r.merkle_is_leaf,
            r.is_first,
            r.is_last,
            r.is_cont,
            r.is_mu_batch,
            r.emit_ef0,
            r.emit_ef1,
            r.ef_idx,
            r.absorbed_acc,
        ]);
        flat.extend_from_slice(&r.mask);
        flat.extend_from_slice(&r.vals);
        flat.extend_from_slice(&r.prev_state);
        flat.extend_from_slice(&r.in_state);
        flat.extend_from_slice(&r.post_state);
        flat.extend_from_slice(&r.mu);
        flat.extend_from_slice(&r.mu_start_pow);
        for mp in r.mu_pows {
            flat.extend_from_slice(&mp);
        }
        flat.extend_from_slice(&r.next_mu_pow);
        flat.extend_from_slice(&r.prev_mu_acc);
        flat.extend_from_slice(&r.mu_acc);
        flat.extend_from_slice(&r.masked_vals);
    }
    Ok((
        RowMajorMatrix::new(flat, width),
        perm_inputs,
        digests,
        mu_accs,
    ))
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
    use vlean_zk_verify::transcript::Poseidon2MerkleHasher;

    use super::*;

    #[test]
    fn test_leaf_sponge_air_matches_poseidon2_hash_slice_and_mu_batch() {
        let hasher = Poseidon2MerkleHasher::new();
        let mut rng = os_rng().expect("os rng");
        let mu = random_ef(&mut rng);
        let mu_start = mu * mu * mu;

        // 19 base-field limbs (2 full chunks + 3-limb partial chunk) + 12 limbs (3 EF values)
        let row0: Vec<F> = (0..19).map(|_| random_f(&mut rng)).collect();
        let row1: Vec<F> = (0..12).map(|_| random_f(&mut rng)).collect();

        let (trace, _, digests, mu_accs) = generate_leaf_sponge_trace(
            &[
                LeafSpongeWitness {
                    proof_idx: 0,
                    query_idx: 0,
                    merkle_idx_bit_src: F::from_u32(7),
                    coset_row: 3,
                    desc: CommitmentDescriptor {
                        commit_major: 0,
                        commit_minor: 0,
                        tree_k: 4,
                        has_salt: true,
                        leaf_width: 19,
                        path_depth: 18,
                    },
                    vals: row0.clone(),
                    mu_batch: Some((mu, mu_start)),
                    emit_ef: false,
                },
                LeafSpongeWitness {
                    proof_idx: 0,
                    query_idx: 1,
                    merkle_idx_bit_src: F::from_u32(11),
                    coset_row: 0,
                    desc: CommitmentDescriptor {
                        commit_major: 4,
                        commit_minor: 0,
                        tree_k: 0,
                        has_salt: true,
                        leaf_width: 12,
                        path_depth: 13,
                    },
                    vals: row1.clone(),
                    mu_batch: None,
                    emit_ef: true,
                },
            ],
            16,
        )
        .expect("trace");

        // Must match native domain-/length-tagged hash_leaf bit-for-bit!
        assert_eq!(digests[0], hasher.hash_leaf(&row0));
        assert_eq!(digests[1], hasher.hash_leaf(&row1));
        let mut expected_mu = EF::ZERO;
        let mut mp = mu_start;
        for &v in &row0 {
            expected_mu += mp * v;
            mp *= mu;
        }
        assert_eq!(mu_accs[0], expected_mu);

        let air = LeafSpongeAir {
            poseidon2_permute_bus: Poseidon2PermuteBus::new(0),
            merkle_verify_bus: SaltedMerkleBus::new(1),
            mu_batch_bus: LeafMuBatchBus::new(2),
            opened_ef_bus: OpenedEfBus::new(3),
        };
        let air_ref: AirRef<SC> = Arc::new(air);
        let h = trace.height();
        let air_vk = extract_air_vk(0, &air_ref, h, h, (2 * h).max(128), None).expect("extract");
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
    }
}
