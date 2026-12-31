//! Verifying key structure, structural validation, and full Poseidon2 VK digest.

use eyre::{ensure, Result};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use serde::{Deserialize, Serialize};

use crate::{
    air::{AirVk, DagNode, StackedLayoutDesc},
    params::ZkSwirlParams,
    transcript::{Digest, Poseidon2MerkleHasher, BABYBEAR_MODULUS, F},
};

pub const CODEC_ID: &str = "vlean-z0-1";
pub const CODEC_VERSION: u16 = 1;

/// Domain-separation prefix for `ZkVerifyingKey::compute_digest`.
const VK_DOMAIN_TAG: &[u32] = &[
    0x564C_4541 % BABYBEAR_MODULUS, // "VLEA"
    0x4E5F_5A4B % BABYBEAR_MODULUS, // "N_ZK"
    0x5357_4952 % BABYBEAR_MODULUS, // "SWIR"
    0x4C5F_564B % BABYBEAR_MODULUS, // "L_VK"
    1,
];

/// Complete verifying key for a fixed-shape ZK-SWIRL circuit.
///
/// The VK digest is never trusted from serialization: `verify` always validates structural
/// invariants and recomputes `compute_digest()` over every constraint, interaction, height,
/// layout, and parameter before absorbing it at the start of the Fiat-Shamir transcript.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkVerifyingKey {
    pub codec_version: u16,
    pub params: ZkSwirlParams,
    /// Indices into `airs` sorted by descending `padded_height`, then ascending `air_id`.
    pub sorted_order: Vec<usize>,
    /// Deterministic commitment to public preprocessed columns `[cached..., sel, first, last]`.
    pub pre_commit: [u32; 8],
    pub airs: Vec<AirVk>,
    pub main_layout: StackedLayoutDesc,
    pub pre_layout: StackedLayoutDesc,
    pub fr_layout: StackedLayoutDesc,
}

impl ZkVerifyingKey {
    pub fn pre_commit_digest(&self) -> Result<Digest> {
        let mut out = [F::ZERO; 8];
        for (dst, &w) in out.iter_mut().zip(self.pre_commit.iter()) {
            ensure!(w < BABYBEAR_MODULUS, "non-canonical pre_commit limb");
            *dst = F::from_u32(w);
        }
        Ok(out)
    }

    /// Structural validation preventing panics, shift overflows, or bus-multiplicity wraparound
    /// on malformed or adversarial deserialized VKs.
    pub fn validate(&self) -> Result<()> {
        const MAX_AIRS: usize = 1024;
        const MAX_NODES: usize = 1 << 20;
        const MAX_CSTRS: usize = 1 << 16;
        const MAX_INTS: usize = 1 << 16;
        const MAX_WIDTH: usize = 1 << 14;
        const MAX_QUERIES: usize = 1 << 16;
        const MAX_ROUNDS: usize = 16;
        const MAX_MSG_LEN: usize = 127; // log_max_message_length = 7 (+1 for bus <= 128)

        ensure!(
            self.codec_version == CODEC_VERSION,
            "unsupported codec version {}",
            self.codec_version
        );
        let _ = self.pre_commit_digest()?;
        let num_airs = self.airs.len();
        ensure!(
            num_airs > 0 && num_airs <= MAX_AIRS,
            "VK AIR count {num_airs} out of range 1..={MAX_AIRS}"
        );
        ensure!(
            self.sorted_order.len() == num_airs,
            "sorted_order length mismatch"
        );
        let mut seen = vec![false; num_airs];
        for &idx in &self.sorted_order {
            ensure!(idx < num_airs && !seen[idx], "invalid sorted_order");
            seen[idx] = true;
        }
        let p = &self.params;
        ensure!(p.log_blowup >= 1 && p.log_blowup <= 8, "invalid log_blowup");
        ensure!(p.k_whir >= 1 && p.k_whir <= 8, "invalid k_whir");
        ensure!(p.m_stack >= 1 && p.m_stack <= 26, "invalid m_stack");
        ensure!(
            p.log_final >= 1 && p.log_final <= p.m_stack,
            "invalid log_final"
        );
        ensure!(p.n_max >= 1 && p.n_max <= p.m_stack, "invalid n_max");
        ensure!(
            p.max_rg_deg >= 1 && p.max_rg_deg <= 16,
            "invalid max_rg_deg"
        );
        ensure!(
            p.logup_pow_bits < 27
                && p.mu_pow_bits < 27
                && p.folding_pow_bits < 27
                && p.query_pow_bits < 27
                && p.base_pow_bits < 27,
            "PoW bit count exceeds BabyBear two-adicity"
        );
        let num_rounds = p.num_whir_rounds();
        ensure!(
            num_rounds >= 2 && num_rounds <= MAX_ROUNDS,
            "invalid WHIR round count {num_rounds}"
        );
        ensure!(
            p.log_final + p.k_whir * num_rounds == p.m_stack,
            "WHIR round geometry mismatch"
        );
        ensure!(
            p.m_stack + p.log_blowup < 27 && p.m_stack + p.log_blowup >= num_rounds + p.k_whir,
            "RS domain bounds invalid"
        );
        ensure!(
            p.log_mask_domain >= 1 && p.log_mask_domain < 27,
            "invalid log_mask_domain"
        );
        ensure!(
            p.mask_queries >= 1 && p.mask_queries <= MAX_QUERIES,
            "invalid mask_queries"
        );
        for &q in &p.round_queries {
            ensure!(q >= 1 && q <= MAX_QUERIES, "invalid round query count");
        }
        ensure!(
            (1usize << p.m_stack) + p.initial_rand_len() <= (1usize << (p.m_stack + p.log_blowup)),
            "round 0 ZK RS randomness exceeds domain"
        );
        let log_final_dom = p.m_stack + p.log_blowup - (num_rounds - 1) - p.k_whir;
        ensure!(
            (1usize << p.log_final) + p.round_queries[num_rounds - 1] <= (1usize << log_final_dom),
            "final round ZK RS randomness exceeds domain"
        );
        let mask_dom = 1usize << p.log_mask_domain;
        for ml in p.all_mask_lens() {
            ensure!(
                ml + p.mask_queries <= mask_dom,
                "mask length + mask_queries exceeds mask domain"
            );
        }
        ensure!(
            self.main_layout.m_stack == p.m_stack
                && self.pre_layout.m_stack == p.m_stack
                && self.fr_layout.m_stack == p.m_stack,
            "layout m_stack mismatch"
        );
        ensure!(
            self.main_layout.width > 0 && self.main_layout.width <= MAX_WIDTH,
            "invalid main layout width"
        );
        ensure!(
            self.pre_layout.width > 0 && self.pre_layout.width <= MAX_WIDTH,
            "invalid pre layout width"
        );
        ensure!(
            self.fr_layout.width > 0 && self.fr_layout.width <= MAX_WIDTH,
            "invalid fr layout width"
        );

        let mut max_log_h = 0usize;
        let mut bus_weighted_heights: std::collections::BTreeMap<u16, u128> =
            std::collections::BTreeMap::new();
        let mut total_weighted_interactions: u128 = 0;

        for (i, a) in self.airs.iter().enumerate() {
            ensure!(a.air_id == i, "air_id mismatch at {i}");
            ensure!(a.log_height <= p.m_stack, "AIR {i} exceeds m_stack");
            ensure!(
                a.live_height.is_power_of_two()
                    && a.padded_height.is_power_of_two()
                    && a.padded_height >= 128,
                "AIR {i} heights must be powers of two with padded_height >= 128"
            );
            ensure!(
                a.padded_height == (1usize << a.log_height),
                "AIR {i} log_height mismatch"
            );
            ensure!(
                a.effective_live_height >= 1
                    && a.effective_live_height <= a.live_height
                    && a.effective_live_height + 64 <= a.padded_height,
                "AIR {i} invalid effective_live_height / padded_height"
            );
            ensure!(
                a.cached_widths.len() <= 1,
                "AIR {i} supports at most 1 cached main part"
            );
            let total_cached = a.total_cached_width();
            ensure!(
                total_cached <= MAX_WIDTH
                    && a.common_width <= MAX_WIDTH
                    && a.num_public_values <= MAX_WIDTH
                    && a.nodes.len() <= MAX_NODES
                    && a.constraints.len() <= MAX_CSTRS
                    && a.interactions.len() <= MAX_INTS,
                "AIR {i} dimensions exceed limits"
            );
            max_log_h = max_log_h.max(a.log_height);
            let num_cached_parts = a.cached_widths.len();
            // Validate DAG node indices in topological order (no out-of-bounds panic possible).
            for (nid, node) in a.nodes.iter().enumerate() {
                match *node {
                    DagNode::Main { part, is_next, col } => {
                        ensure!(
                            !is_next || a.need_rot,
                            "AIR {i} rotation node without need_rot"
                        );
                        if part < num_cached_parts {
                            ensure!(col < total_cached, "AIR {i} cached col OOB");
                        } else {
                            ensure!(
                                part == num_cached_parts && col < a.common_width,
                                "AIR {i} common col OOB"
                            );
                        }
                    }
                    DagNode::Public(pi) => ensure!(pi < a.num_public_values, "AIR {i} public OOB"),
                    DagNode::Const(c) => {
                        ensure!(c < BABYBEAR_MODULUS, "AIR {i} non-canonical const")
                    }
                    DagNode::Add(x, y) | DagNode::Sub(x, y) | DagNode::Mul(x, y) => {
                        ensure!(x < nid && y < nid, "AIR {i} non-topological DAG edge");
                    }
                    DagNode::Neg(x) => ensure!(x < nid, "AIR {i} non-topological DAG edge"),
                    DagNode::First | DagNode::Last | DagNode::Trans => {}
                }
            }
            for &cid in &a.constraints {
                ensure!(cid < a.nodes.len(), "AIR {i} constraint idx OOB");
            }
            let live_h_u128 = a.live_height as u128;
            total_weighted_interactions = total_weighted_interactions
                .saturating_add(live_h_u128.saturating_mul(a.interactions.len() as u128));
            for it in &a.interactions {
                ensure!(
                    !it.message.is_empty() && it.message.len() <= MAX_MSG_LEN,
                    "AIR {i} interaction message length {} out of range 1..={MAX_MSG_LEN}",
                    it.message.len()
                );
                ensure!(it.count < a.nodes.len(), "AIR {i} interaction count OOB");
                for &m in &it.message {
                    ensure!(m < a.nodes.len(), "AIR {i} interaction msg OOB");
                }
                let entry = bus_weighted_heights.entry(it.bus).or_insert(0);
                *entry = entry.saturating_add(live_h_u128.saturating_mul(it.weight as u128));
            }
            // Every interaction must appear in exactly one LogUp group of size <= 8.
            let mut covered = vec![false; a.interactions.len()];
            for g in &a.logup_groups {
                ensure!(
                    !g.interaction_indices.is_empty() && g.interaction_indices.len() <= 8,
                    "AIR {i} bad LogUp group size"
                );
                for &ii in &g.interaction_indices {
                    ensure!(
                        ii < a.interactions.len() && !covered[ii],
                        "AIR {i} bad LogUp group"
                    );
                    covered[ii] = true;
                }
            }
            ensure!(
                covered.into_iter().all(|b| b),
                "AIR {i} uncovered interaction"
            );
        }
        ensure!(
            max_log_h == p.n_max,
            "n_max mismatch with max AIR log_height"
        );
        ensure!(
            total_weighted_interactions < BABYBEAR_MODULUS as u128,
            "total weighted interaction count {total_weighted_interactions} >= BabyBear order"
        );
        for (bus, total) in bus_weighted_heights {
            ensure!(
                total < BABYBEAR_MODULUS as u128,
                "bus {bus} weighted height {total} >= BabyBear order"
            );
        }

        // Validate stacked layouts against AIR column counts, canonical ordering, and non-overlap.
        let check_layout = |layout: &StackedLayoutDesc, expected_widths: &[usize]| -> Result<()> {
            let stack_h = 1usize << p.m_stack;
            let expected_total: usize = expected_widths.iter().sum();
            ensure!(
                layout.sorted_cols.len() == expected_total,
                "layout total column count mismatch"
            );
            let mut intervals_by_col: Vec<Vec<(usize, usize)>> = vec![Vec::new(); layout.width];
            let mut cursor = 0usize;
            for (mat_idx, &w) in expected_widths.iter().enumerate() {
                let a = &self.airs[self.sorted_order[mat_idx]];
                for col_idx in 0..w {
                    let &(m, c, slice) = &layout.sorted_cols[cursor];
                    cursor += 1;
                    ensure!(
                        m == mat_idx && c == col_idx,
                        "layout sorted_cols not in canonical (mat_idx, col_idx) order"
                    );
                    ensure!(
                        slice.log_height == a.log_height,
                        "layout slice log_height mismatch"
                    );
                    ensure!(slice.col_idx < layout.width, "layout col_idx >= width");
                    let len = 1usize << slice.log_height;
                    let end = slice
                        .row_idx
                        .checked_add(len)
                        .ok_or_else(|| eyre::eyre!("layout slice end overflow"))?;
                    ensure!(
                        slice.row_idx % len == 0 && end <= stack_h,
                        "layout slice misaligned or OOB"
                    );
                    intervals_by_col[slice.col_idx].push((slice.row_idx, end));
                }
            }
            for intervals in &mut intervals_by_col {
                intervals.sort_unstable();
                for pair in intervals.windows(2) {
                    ensure!(
                        pair[0].1 <= pair[1].0,
                        "overlapping slices in stacked layout"
                    );
                }
            }
            Ok(())
        };
        let main_w: Vec<usize> = self
            .sorted_order
            .iter()
            .map(|&i| self.airs[i].common_width)
            .collect();
        let pre_w: Vec<usize> = self
            .sorted_order
            .iter()
            .map(|&i| self.airs[i].pre_width())
            .collect();
        let fr_w: Vec<usize> = self
            .sorted_order
            .iter()
            .map(|&i| self.airs[i].fr_base_width())
            .collect();
        check_layout(&self.main_layout, &main_w)?;
        check_layout(&self.pre_layout, &pre_w)?;
        check_layout(&self.fr_layout, &fr_w)?;

        let _ = crate::codec::checked_expected_proof_bytes_unchecked(self)?;

        Ok(())
    }

    /// Compute the canonical Poseidon2 digest committing to the entire verifying key:
    /// codec version, protocol parameters, `pre_commit`, heights, `effective_live_height`s,
    /// full symbolic constraint DAGs, full interaction lists, LogUp groups, and stacked layouts.
    pub fn compute_digest(&self) -> Digest {
        let mut elems: Vec<F> = Vec::with_capacity(4096);
        let push_usize = |buf: &mut Vec<F>, v: usize| {
            let v64 = v as u64;
            buf.push(F::from_u32((v64 & 0x3FFF_FFFF) as u32));
            buf.push(F::from_u32(((v64 >> 30) & 0x3FFF_FFFF) as u32));
            buf.push(F::from_u32((v64 >> 60) as u32));
        };
        let push_u32 = |buf: &mut Vec<F>, v: u32| {
            buf.push(F::from_u32(v & 0xFFFF));
            buf.push(F::from_u32(v >> 16));
        };

        for &t in VK_DOMAIN_TAG {
            elems.push(F::from_u32(t));
        }
        elems.push(F::from_u16(self.codec_version));

        // Params
        let p = &self.params;
        for &v in &[
            p.log_blowup,
            p.k_whir,
            p.log_final,
            p.m_stack,
            p.n_max,
            p.max_rg_deg,
            p.security_bits,
            p.logup_pow_bits,
            p.mu_pow_bits,
            p.folding_pow_bits,
            p.query_pow_bits,
            p.base_pow_bits,
            p.log_mask_domain,
            p.mask_queries,
            p.round_queries.len(),
        ] {
            push_usize(&mut elems, v);
        }
        for &q in &p.round_queries {
            push_usize(&mut elems, q);
        }

        // Preprocessed commitment
        for &w in &self.pre_commit {
            elems.push(F::from_u32(w));
        }

        // Sorted order
        push_usize(&mut elems, self.sorted_order.len());
        for &idx in &self.sorted_order {
            push_usize(&mut elems, idx);
        }

        // Every AIR's heights, widths, DAG, constraints, interactions, and LogUp groups
        push_usize(&mut elems, self.airs.len());
        for a in &self.airs {
            push_usize(&mut elems, a.air_id);
            push_usize(&mut elems, a.live_height);
            push_usize(&mut elems, a.effective_live_height);
            push_usize(&mut elems, a.padded_height);
            push_usize(&mut elems, a.log_height);
            push_usize(&mut elems, a.cached_widths.len());
            for &cw in &a.cached_widths {
                push_usize(&mut elems, cw);
            }
            push_usize(&mut elems, a.common_width);
            push_usize(&mut elems, a.num_public_values);
            elems.push(F::from_bool(a.need_rot));

            push_usize(&mut elems, a.nodes.len());
            for node in &a.nodes {
                match *node {
                    DagNode::Main { part, is_next, col } => {
                        elems.push(F::from_u32(1));
                        push_usize(&mut elems, part);
                        elems.push(F::from_bool(is_next));
                        push_usize(&mut elems, col);
                    }
                    DagNode::Public(i) => {
                        elems.push(F::from_u32(2));
                        push_usize(&mut elems, i);
                    }
                    DagNode::First => elems.push(F::from_u32(3)),
                    DagNode::Last => elems.push(F::from_u32(4)),
                    DagNode::Trans => elems.push(F::from_u32(5)),
                    DagNode::Const(c) => {
                        elems.push(F::from_u32(6));
                        elems.push(F::from_u32(c));
                    }
                    DagNode::Add(x, y) => {
                        elems.push(F::from_u32(7));
                        push_usize(&mut elems, x);
                        push_usize(&mut elems, y);
                    }
                    DagNode::Sub(x, y) => {
                        elems.push(F::from_u32(8));
                        push_usize(&mut elems, x);
                        push_usize(&mut elems, y);
                    }
                    DagNode::Neg(x) => {
                        elems.push(F::from_u32(9));
                        push_usize(&mut elems, x);
                    }
                    DagNode::Mul(x, y) => {
                        elems.push(F::from_u32(10));
                        push_usize(&mut elems, x);
                        push_usize(&mut elems, y);
                    }
                }
            }

            push_usize(&mut elems, a.constraints.len());
            for &c in &a.constraints {
                push_usize(&mut elems, c);
            }

            push_usize(&mut elems, a.interactions.len());
            for it in &a.interactions {
                elems.push(F::from_u16(it.bus));
                push_u32(&mut elems, it.weight);
                push_usize(&mut elems, it.count);
                push_usize(&mut elems, it.message.len());
                for &m in &it.message {
                    push_usize(&mut elems, m);
                }
            }

            push_usize(&mut elems, a.logup_groups.len());
            for g in &a.logup_groups {
                push_usize(&mut elems, g.interaction_indices.len());
                for &ii in &g.interaction_indices {
                    push_usize(&mut elems, ii);
                }
            }
        }

        // All three stacked layouts
        for layout in [&self.main_layout, &self.pre_layout, &self.fr_layout] {
            push_usize(&mut elems, layout.m_stack);
            push_usize(&mut elems, layout.width);
            push_usize(&mut elems, layout.sorted_cols.len());
            for &(m, c, s) in &layout.sorted_cols {
                push_usize(&mut elems, m);
                push_usize(&mut elems, c);
                push_usize(&mut elems, s.col_idx);
                push_usize(&mut elems, s.row_idx);
                push_usize(&mut elems, s.log_height);
            }
        }

        Poseidon2MerkleHasher::new().hash_slice(&elems)
    }

    /// Canonical `[u32; 8]` representation of `compute_digest()` for release pinning tests.
    pub fn digest_u32s(&self) -> [u32; 8] {
        self.compute_digest().map(|x| x.as_canonical_u32())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        air::{InteractionDesc, LogUpGroup, StackedSliceDesc},
        codec::expected_proof_bytes,
    };

    fn minimal_valid_vk() -> ZkVerifyingKey {
        let params = ZkSwirlParams::default_100_bit(19, 7, 3).expect("params");
        let air = AirVk {
            air_id: 0,
            live_height: 4,
            effective_live_height: 4,
            padded_height: 128,
            log_height: 7,
            cached_widths: vec![],
            common_width: 1,
            num_public_values: 0,
            need_rot: false,
            nodes: vec![
                DagNode::Main {
                    part: 0,
                    is_next: false,
                    col: 0,
                },
                DagNode::Const(0),
            ],
            constraints: vec![1],
            interactions: vec![InteractionDesc {
                message: vec![0],
                count: 1,
                bus: 0,
                weight: 1,
            }],
            logup_groups: vec![LogUpGroup {
                interaction_indices: vec![0],
            }],
        };
        let main_layout = StackedLayoutDesc::build(19, &[(1, 7)]).unwrap();
        let pre_layout = StackedLayoutDesc::build(19, &[(3, 7)]).unwrap();
        let fr_layout = StackedLayoutDesc::build(19, &[(4, 7)]).unwrap();
        ZkVerifyingKey {
            codec_version: CODEC_VERSION,
            params,
            sorted_order: vec![0],
            pre_commit: [0; 8],
            airs: vec![air],
            main_layout,
            pre_layout,
            fr_layout,
        }
    }

    #[test]
    fn test_aligned_slice_wraparound_and_vk_bounds() {
        let vk = minimal_valid_vk();
        vk.validate().expect("baseline valid");
        assert!(expected_proof_bytes(&vk).unwrap() > 0);

        // Aligned slice end wrap-around: row_idx = usize::MAX - 128 + 1 (multiple of 128!)
        let mut wrap = vk.clone();
        wrap.main_layout.sorted_cols[0].2 = StackedSliceDesc {
            col_idx: 0,
            row_idx: usize::MAX - 128 + 1,
            log_height: 7,
        };
        assert!(wrap.validate().is_err());
        assert!(crate::verify(&wrap, &[vec![]], &[]).is_err());

        // Shift overflow on log_height must return Err without panic
        let mut bad_shift = vk.clone();
        bad_shift.airs[0].log_height = 64;
        assert!(bad_shift.validate().is_err());
    }
}
