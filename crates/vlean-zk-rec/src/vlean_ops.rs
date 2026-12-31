//! `vlean` statement-transition AIRs for Option 2 (`ZStatementAir` ops `OpenWeaken` & `Rearrange`):
//! - `ZBranchAir`, `ZEntryAir` (opens BOTH `tag::ADDR_THM` = 50 and `tag::INFO_THM` = 66 from the
//!   same `(universes, ty)`, exact 3-bit standard axiom widening), `ZCopyAir` — matching `vlean-z0`
//!   bit-for-bit on `WeakenPairBus`.
//! - `ZItemAir`, `ZPathAir` (with explicit `depth <= 32` bound via `RangeCheckerBus(max_bits = 5)`
//!   served by `PowerCheckerAir<2, 32>`) — matching `vlean-join::ItemAir` / `vlean-link::PathAir`
//!   on `RearrangeBus`.
//!
//! All 5 AIRs are 100% parameter-independent of child VK dimensions (`frame(Z1) == frame(Z)`),
//! forbid unsafe code, read no next row, and have maximum constraint degree <= 3.

use core::{
    array::from_fn,
    borrow::{Borrow, BorrowMut},
};

use eyre::{ensure, Result};
use openvm_poseidon2_air::POSEIDON2_WIDTH;
use openvm_recursion_circuit::{
    bus::{Poseidon2CompressBus, Poseidon2CompressMessage},
    primitives::bus::{RangeCheckerBus, RangeCheckerBusMessage},
};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};
use vlean_hash::{tag, Digest, ZERO};
use vlean_zk_verify::transcript::{Poseidon2MerkleHasher, DIGEST_SIZE, F};

use crate::z_frame::{hash_start, RearrangeBus, WeakenPairBus};

/// Number of standard Lean axioms supported in `ZEntryAir`.
pub const AXIOMS: usize = 3;
/// Maximum Merkle path depth enforced in `ZPathAir` (`RangeCheckerBus` with `max_bits = 5`: `0..32`).
pub const MAX_REARRANGE_DEPTH: usize = 32;

/// Compute the 8 precomputed axiom-set digests from the 3 standard axiom addresses.
pub fn compute_axiom_sets(axioms: &[Digest; AXIOMS]) -> Result<[Digest; 1 << AXIOMS]> {
    let mut out = [ZERO; 1 << AXIOMS];
    for (bits, slot) in out.iter_mut().enumerate() {
        let subset: Vec<Digest> = (0..AXIOMS)
            .filter(|k| (bits >> k) & 1 == 1)
            .map(|k| axioms[k])
            .collect();
        *slot = vlean_hash::axiom_set(&subset)?;
    }
    Ok(out)
}

/// Davies-Meyer compression lookup helper matching `vlean_hash::hash_tagged` / `vlean_z0`.
fn lookup_dm_hash<AB: InteractionBuilder>(
    bus: Poseidon2CompressBus,
    b: &mut AB,
    x: [AB::Expr; DIGEST_SIZE],
    y: [AB::Expr; DIGEST_SIZE],
    output: [AB::Expr; DIGEST_SIZE],
    on: impl Into<AB::Expr>,
) {
    bus.lookup_key(
        b,
        Poseidon2CompressMessage {
            input: from_fn(|i| {
                if i < DIGEST_SIZE {
                    x[i].clone()
                } else {
                    y[i - DIGEST_SIZE].clone()
                }
            }),
            output: from_fn(|i| output[i].clone() - x[i].clone()),
        },
        on,
    );
}

/// Record one Davies-Meyer compression input `(x || y)` and return `perm(x || y)[0..8] + x`.
fn record_dm_hash(
    hasher: &Poseidon2MerkleHasher,
    compress_inputs: &mut Vec<[F; POSEIDON2_WIDTH]>,
    x: Digest,
    y: Digest,
) -> Digest {
    let mut inp = [F::ZERO; POSEIDON2_WIDTH];
    inp[..DIGEST_SIZE].copy_from_slice(&x);
    inp[DIGEST_SIZE..].copy_from_slice(&y);
    compress_inputs.push(inp);
    let raw = hasher.compress(x, y);
    from_fn(|i| raw[i] + x[i])
}

/// Internal bus connecting `ZItemAir` -> `ZPathAir`: `[item_id, rem_depth, current[8], target[8]]`.
#[derive(Clone, Copy, Debug)]
pub struct ZPathBus(pub PermutationCheckBus);
impl ZPathBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

/// Internal bus for recursive tree decomposition inside `ZItemAir`: `[i, n, x[8], target[8]]`.
#[derive(Clone, Copy, Debug)]
pub struct ZItemBus(pub PermutationCheckBus);
impl ZItemBus {
    pub fn new(bus_index: BusIndex) -> Self {
        Self(PermutationCheckBus::new(bus_index))
    }
}

// ============================================================================
// 1. OpenWeaken AIRs: ZBranchAir, ZEntryAir, ZCopyAir
// ============================================================================

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZBranchCols<T> {
    pub on: T,
    /// `[left, right, middle, node]` for source tree (0) and widened tree (1).
    pub trees: [[[T; DIGEST_SIZE]; 4]; 2],
}

#[derive(Clone, Debug)]
pub struct ZBranchAir {
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub pair_bus: WeakenPairBus,
}

impl BaseAir<F> for ZBranchAir {
    fn width(&self) -> usize {
        ZBranchCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZBranchAir {}
impl PartitionedBaseAir<F> for ZBranchAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZBranchAir {
    fn eval(&self, b: &mut AB) {
        let row = {
            let main = b.main();
            let loc = main.row_slice(0).expect("row");
            let r: &ZBranchCols<AB::Var> = (*loc).borrow();
            *r
        };
        b.assert_bool(row.on);
        let pair = |i: usize| -> Vec<AB::Expr> {
            row.trees
                .into_iter()
                .flat_map(move |t| t[i].into_iter().map(Into::into))
                .collect()
        };
        self.pair_bus.0.receive(b, pair(3), row.on);
        self.pair_bus.0.send(b, pair(0), row.on);
        self.pair_bus.0.send(b, pair(1), row.on);
        let node_start: [AB::Expr; DIGEST_SIZE] = hash_start(tag::NODE);
        for [left, right, middle, node] in row.trees {
            lookup_dm_hash(
                self.poseidon2_compress_bus,
                b,
                node_start.clone(),
                left.map(Into::into),
                middle.map(Into::into),
                row.on,
            );
            lookup_dm_hash(
                self.poseidon2_compress_bus,
                b,
                middle.map(Into::into),
                right.map(Into::into),
                node.map(Into::into),
                row.on,
            );
        }
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZEntryCols<T> {
    pub on: T,
    pub universes: T,
    pub name: [T; DIGEST_SIZE],
    pub ty: [T; DIGEST_SIZE],
    /// `[start, named, address]`
    pub address: [[T; DIGEST_SIZE]; 3],
    /// `[start, info]`
    pub info: [[T; DIGEST_SIZE]; 2],
    /// `[after_addr, after_info]`
    pub core: [[T; DIGEST_SIZE]; 2],
    /// `[incoming_bits, permitted_bits]`
    pub bits: [[T; AXIOMS]; 2],
    /// `[axiom_set, core, leaf]` for incoming (0) and permitted (1)
    pub leaves: [[[T; DIGEST_SIZE]; 3]; 2],
}

#[derive(Clone, Debug)]
pub struct ZEntryAir {
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub pair_bus: WeakenPairBus,
    pub axiom_sets: [Digest; 1 << AXIOMS],
}

impl BaseAir<F> for ZEntryAir {
    fn width(&self) -> usize {
        ZEntryCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZEntryAir {}
impl PartitionedBaseAir<F> for ZEntryAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZEntryAir {
    fn eval(&self, b: &mut AB) {
        let row = {
            let main = b.main();
            let loc = main.row_slice(0).expect("row");
            let r: &ZEntryCols<AB::Var> = (*loc).borrow();
            *r
        };
        b.assert_bool(row.on);
        let [incoming, permitted] = row.bits;
        for k in 0..AXIOMS {
            b.assert_bool(incoming[k]);
            b.assert_bool(permitted[k]);
            b.assert_zero(incoming[k] * (AB::Expr::ONE - permitted[k]));
        }

        let header = |tag_id: u32| -> [AB::Expr; DIGEST_SIZE] {
            from_fn(|i| match i {
                0 => AB::Expr::from_u32(tag_id),
                1 => row.universes.into(),
                _ => AB::Expr::ZERO,
            })
        };
        let zero = || -> [AB::Expr; DIGEST_SIZE] { from_fn(|_| AB::Expr::ZERO) };

        let [info_start, info] = row.info;
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            zero(),
            header(tag::INFO_THM),
            info_start.map(Into::into),
            row.on,
        );
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            info_start.map(Into::into),
            row.ty.map(Into::into),
            info.map(Into::into),
            row.on,
        );

        let [addr_start, named, address] = row.address;
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            zero(),
            header(tag::ADDR_THM),
            addr_start.map(Into::into),
            row.on,
        );
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            addr_start.map(Into::into),
            row.name.map(Into::into),
            named.map(Into::into),
            row.on,
        );
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            named.map(Into::into),
            row.ty.map(Into::into),
            address.map(Into::into),
            row.on,
        );

        let [first, second] = row.core;
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            hash_start(tag::CORE),
            address.map(Into::into),
            first.map(Into::into),
            row.on,
        );
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            first.map(Into::into),
            info.map(Into::into),
            second.map(Into::into),
            row.on,
        );

        let leaf_start: [AB::Expr; DIGEST_SIZE] = hash_start(tag::LEAF);
        for (bits, [set, core, leaf]) in row.bits.into_iter().zip(row.leaves) {
            for (j, limb) in set.into_iter().enumerate() {
                let mut value = AB::Expr::ZERO;
                for (i, constant) in self.axiom_sets.iter().enumerate() {
                    let mut term: AB::Expr = constant[j].into();
                    for (k, &bit) in bits.iter().enumerate() {
                        let bit: AB::Expr = bit.into();
                        term *= if (i >> k) & 1 == 1 {
                            bit
                        } else {
                            AB::Expr::ONE - bit
                        };
                    }
                    value += term;
                }
                b.assert_eq(limb, value);
            }
            lookup_dm_hash(
                self.poseidon2_compress_bus,
                b,
                second.map(Into::into),
                set.map(Into::into),
                core.map(Into::into),
                row.on,
            );
            lookup_dm_hash(
                self.poseidon2_compress_bus,
                b,
                leaf_start.clone(),
                core.map(Into::into),
                leaf.map(Into::into),
                row.on,
            );
        }
        let pair: Vec<AB::Expr> = row
            .leaves
            .into_iter()
            .flat_map(|[_, _, leaf]| leaf.into_iter().map(Into::into))
            .collect();
        self.pair_bus.0.receive(b, pair, row.on);
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZCopyCols<T> {
    pub on: T,
    pub root: [T; DIGEST_SIZE],
}

#[derive(Clone, Debug)]
pub struct ZCopyAir {
    pub pair_bus: WeakenPairBus,
}

impl BaseAir<F> for ZCopyAir {
    fn width(&self) -> usize {
        ZCopyCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZCopyAir {}
impl PartitionedBaseAir<F> for ZCopyAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZCopyAir {
    fn eval(&self, b: &mut AB) {
        let row = {
            let main = b.main();
            let loc = main.row_slice(0).expect("row");
            let r: &ZCopyCols<AB::Var> = (*loc).borrow();
            *r
        };
        b.assert_bool(row.on);
        let msg: Vec<AB::Expr> = [row.root; 2]
            .into_iter()
            .flatten()
            .map(Into::into)
            .collect();
        self.pair_bus.0.receive(b, msg, row.on);
    }
}

// ============================================================================
// 2. Rearrange AIRs: ZItemAir, ZPathAir (explicit depth <= 32)
// ============================================================================

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZItemCols<T> {
    /// `1` on the single root row receiving `(target, x)` from `RearrangeBus` (mutually exclusive with internal receive).
    pub is_root: T,
    /// Disjoint node kinds: `empty` (`x == EMPTY`), `open` (send to `ZPathAir`), `branch` (`x == node(left, right)`).
    pub empty: T,
    pub open: T,
    pub branch: T,
    /// Opening index `i` (unique leaf id) and path depth `k` (`0` unless `open == 1`).
    pub i: T,
    pub k: T,
    /// Left/right subtree counts minus 1 (split into 2 bytes each -> up to 65,536 items).
    pub lb: [T; 2],
    pub rb: [T; 2],
    pub x: [T; DIGEST_SIZE],
    pub left: [T; DIGEST_SIZE],
    pub right: [T; DIGEST_SIZE],
    pub mid: [T; DIGEST_SIZE],
    pub target: [T; DIGEST_SIZE],
}

#[derive(Clone, Debug)]
pub struct ZItemAir {
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub range_bus: RangeCheckerBus,
    pub rearrange_bus: RearrangeBus,
    pub item_bus: ZItemBus,
    pub path_bus: ZPathBus,
}

impl BaseAir<F> for ZItemAir {
    fn width(&self) -> usize {
        ZItemCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZItemAir {}
impl PartitionedBaseAir<F> for ZItemAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZItemAir {
    fn eval(&self, b: &mut AB) {
        let r = {
            let main = b.main();
            let loc = main.row_slice(0).expect("row");
            let lr: &ZItemCols<AB::Var> = (*loc).borrow();
            *lr
        };
        let leaf: AB::Expr = r.empty + r.open;
        let live: AB::Expr = leaf.clone() + r.branch;
        for bit in [r.is_root, r.empty, r.open, r.branch] {
            b.assert_bool(bit);
        }
        b.assert_bool(live.clone());
        b.when(r.is_root).assert_one(live.clone());
        b.when(r.is_root).assert_zero(r.i);

        for x in r.lb.into_iter().chain(r.rb) {
            b.when(leaf.clone()).assert_zero(x);
            self.range_bus.lookup_key(
                b,
                RangeCheckerBusMessage {
                    value: x.into(),
                    max_bits: AB::Expr::from_u8(8),
                },
                r.branch,
            );
        }
        let unpack = |[lo, hi]: [AB::Var; 2]| -> AB::Expr { lo + hi * AB::Expr::from_u32(256) };
        let m: AB::Expr = AB::Expr::ONE + unpack(r.lb);
        let q: AB::Expr = AB::Expr::ONE + unpack(r.rb);
        let n: AB::Expr = m.clone() + q.clone() - AB::Expr::ONE + r.branch;

        let item_msg =
            |i: AB::Expr, cnt: AB::Expr, node: [AB::Var; DIGEST_SIZE]| -> Vec<AB::Expr> {
                [i, cnt]
                    .into_iter()
                    .chain(node.into_iter().map(Into::into))
                    .chain(r.target.into_iter().map(Into::into))
                    .collect()
            };

        // Root row receives `(target, x)` from RearrangeBus; internal rows receive from ZItemBus!
        let root_msg: Vec<AB::Expr> = r.target.into_iter().chain(r.x).map(Into::into).collect();
        self.rearrange_bus.0.receive(b, root_msg, r.is_root);
        self.item_bus
            .0
            .receive(b, item_msg(r.i.into(), n, r.x), live - r.is_root);
        self.item_bus
            .0
            .send(b, item_msg(r.i.into(), m.clone(), r.left), r.branch);
        self.item_bus
            .0
            .send(b, item_msg(m + r.i, q, r.right), r.branch);
        self.path_bus
            .0
            .send(b, item_msg(r.i.into(), r.k.into(), r.x), r.open);

        b.when(r.branch + r.empty).assert_zero(r.k);
        for x in r.left.into_iter().chain(r.right).chain(r.mid) {
            b.when(leaf.clone()).assert_zero(x);
        }
        let empty_d: [AB::Expr; DIGEST_SIZE] =
            vlean_hash::to_u32s(&vlean_hash::empty()).map(AB::Expr::from_u32);
        for (x, e) in r.x.into_iter().zip(empty_d) {
            b.when(r.empty).assert_eq(x, e);
        }

        let node_start: [AB::Expr; DIGEST_SIZE] = hash_start(tag::NODE);
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            node_start,
            r.left.map(Into::into),
            r.mid.map(Into::into),
            r.branch,
        );
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            r.mid.map(Into::into),
            r.right.map(Into::into),
            r.x.map(Into::into),
            r.branch,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ZPathCols<T> {
    pub step: T,
    pub done: T,
    pub i: T,
    /// Remaining path steps (`0` on `done`, `1..=32` on `step`, checked via `max_bits = 5`!).
    pub r: T,
    pub dir: T,
    pub current: [T; DIGEST_SIZE],
    pub sibling: [T; DIGEST_SIZE],
    pub inner: [T; DIGEST_SIZE],
    pub out: [T; DIGEST_SIZE],
    pub context: [T; DIGEST_SIZE],
}

#[derive(Clone, Debug)]
pub struct ZPathAir {
    pub poseidon2_compress_bus: Poseidon2CompressBus,
    pub range_bus: RangeCheckerBus,
    pub path_bus: ZPathBus,
}

impl BaseAir<F> for ZPathAir {
    fn width(&self) -> usize {
        ZPathCols::<u8>::width()
    }
}
impl BaseAirWithPublicValues<F> for ZPathAir {}
impl PartitionedBaseAir<F> for ZPathAir {}

impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for ZPathAir {
    fn eval(&self, b: &mut AB) {
        let a = {
            let main = b.main();
            let loc = main.row_slice(0).expect("row");
            let lr: &ZPathCols<AB::Var> = (*loc).borrow();
            *lr
        };
        let live: AB::Expr = a.step + a.done;
        b.assert_bool(a.step);
        b.assert_bool(a.done);
        b.assert_bool(live.clone());

        let msg = |rem: AB::Expr, cur: [AB::Var; DIGEST_SIZE]| -> Vec<AB::Expr> {
            [a.i.into(), rem]
                .into_iter()
                .chain(cur.into_iter().map(Into::into))
                .chain(a.context.into_iter().map(Into::into))
                .collect()
        };
        self.path_bus.0.receive(b, msg(a.r.into(), a.current), live);

        // Enforce `0 <= r - 1 < 32` (`1 <= r <= 32`) via `PowerCheckerAir<2, 32>`'s 5-bit range bus!
        self.range_bus.lookup_key(
            b,
            RangeCheckerBusMessage {
                value: a.r - AB::Expr::ONE,
                max_bits: AB::Expr::from_u8(5),
            },
            a.step,
        );

        b.when(a.step).assert_bool(a.dir);
        b.when(a.done).assert_zero(a.dir);
        b.when(a.done).assert_zero(a.r);
        for j in 0..DIGEST_SIZE {
            b.when(a.done).assert_eq(a.current[j], a.context[j]);
            for x in [a.sibling[j], a.inner[j], a.out[j]] {
                b.when(a.done).assert_zero(x);
            }
        }

        let left: [AB::Expr; DIGEST_SIZE] =
            from_fn(|j| a.current[j] + a.dir * (a.sibling[j] - a.current[j]));
        let right: [AB::Expr; DIGEST_SIZE] =
            from_fn(|j| a.current[j] + a.sibling[j] - left[j].clone());
        let node_start: [AB::Expr; DIGEST_SIZE] = hash_start(tag::NODE);
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            node_start,
            left,
            a.inner.map(Into::into),
            a.step,
        );
        lookup_dm_hash(
            self.poseidon2_compress_bus,
            b,
            a.inner.map(Into::into),
            right,
            a.out.map(Into::into),
            a.step,
        );
        self.path_bus
            .0
            .send(b, msg(a.r - AB::Expr::ONE, a.out), a.step);
    }
}

// ============================================================================
// 3. Witness & Trace Generators for OpenWeaken and Rearrange
// ============================================================================

/// Theorem widening witness item for `OpenWeaken`.
#[derive(Clone, Copy, Debug)]
pub struct WeakenTheorem {
    pub universes: u64,
    pub name: Digest,
    pub ty: Digest,
    pub incoming_bits: u8,
    pub permitted_bits: u8,
}

/// Postorder tree specification for `OpenWeaken`.
#[derive(Clone, Copy, Debug)]
pub enum WeakenItem {
    Theorem(WeakenTheorem),
    Copy(Digest),
    Branch,
}

/// Generate padded `(ZBranchAir, ZEntryAir, ZCopyAir)` traces for `OpenWeaken` (or all-inactive
/// padding tables when `items` is empty). Returns `(branch_mat, entry_mat, copy_mat, pair_roots)`.
pub fn generate_weaken_traces(
    axiom_sets: &[Digest; 1 << AXIOMS],
    items: &[WeakenItem],
    branch_h: usize,
    entry_h: usize,
    copy_h: usize,
    compress_inputs: &mut Vec<[F; POSEIDON2_WIDTH]>,
) -> Result<(
    RowMajorMatrix<F>,
    RowMajorMatrix<F>,
    RowMajorMatrix<F>,
    Option<(Digest, Digest)>,
)> {
    let hasher = Poseidon2MerkleHasher::new();
    let node_start: Digest = hash_start(tag::NODE);
    let core_start: Digest = hash_start(tag::CORE);
    let leaf_start: Digest = hash_start(tag::LEAF);

    let mut branches: Vec<ZBranchCols<F>> = Vec::new();
    let mut entries: Vec<ZEntryCols<F>> = Vec::new();
    let mut copies: Vec<ZCopyCols<F>> = Vec::new();
    let mut stack: Vec<[Digest; 2]> = Vec::new();

    for &item in items {
        match item {
            WeakenItem::Copy(root) => {
                copies.push(ZCopyCols { on: F::ONE, root });
                stack.push([root, root]);
            }
            WeakenItem::Branch => {
                let right = stack
                    .pop()
                    .ok_or_else(|| eyre::eyre!("Branch stack underflow"))?;
                let left = stack
                    .pop()
                    .ok_or_else(|| eyre::eyre!("Branch stack underflow"))?;
                let mut trees = [[ZERO; 4]; 2];
                let mut out_pair = [ZERO; 2];
                for t in 0..2 {
                    let mid = record_dm_hash(&hasher, compress_inputs, node_start, left[t]);
                    let node = record_dm_hash(&hasher, compress_inputs, mid, right[t]);
                    trees[t] = [left[t], right[t], mid, node];
                    out_pair[t] = node;
                }
                branches.push(ZBranchCols { on: F::ONE, trees });
                stack.push(out_pair);
            }
            WeakenItem::Theorem(thm) => {
                ensure!(
                    thm.incoming_bits < (1 << AXIOMS) && thm.permitted_bits < (1 << AXIOMS),
                    "invalid axiom bitmask"
                );
                ensure!(
                    (thm.incoming_bits & !thm.permitted_bits) == 0,
                    "permitted axioms must contain incoming axioms"
                );
                let info_hdr = vlean_hash::header(tag::INFO_THM, &[thm.universes])
                    .map_err(|e| eyre::eyre!("invalid theorem universes {}: {e}", thm.universes))?;
                let addr_hdr = vlean_hash::header(tag::ADDR_THM, &[thm.universes])
                    .map_err(|e| eyre::eyre!("invalid theorem universes {}: {e}", thm.universes))?;
                let univ = info_hdr[1];
                let info_start = record_dm_hash(&hasher, compress_inputs, ZERO, info_hdr);
                let info = record_dm_hash(&hasher, compress_inputs, info_start, thm.ty);

                let addr_start = record_dm_hash(&hasher, compress_inputs, ZERO, addr_hdr);
                let named = record_dm_hash(&hasher, compress_inputs, addr_start, thm.name);
                let address = record_dm_hash(&hasher, compress_inputs, named, thm.ty);

                let first = record_dm_hash(&hasher, compress_inputs, core_start, address);
                let second = record_dm_hash(&hasher, compress_inputs, first, info);

                let mut bits_arr = [[F::ZERO; AXIOMS]; 2];
                let mut leaves = [[ZERO; 3]; 2];
                let mut out_pair = [ZERO; 2];
                for (slot, mask) in [(0, thm.incoming_bits), (1, thm.permitted_bits)] {
                    for k in 0..AXIOMS {
                        bits_arr[slot][k] = F::from_bool((mask >> k) & 1 == 1);
                    }
                    let set = axiom_sets[usize::from(mask)];
                    let core = record_dm_hash(&hasher, compress_inputs, second, set);
                    let leaf = record_dm_hash(&hasher, compress_inputs, leaf_start, core);
                    leaves[slot] = [set, core, leaf];
                    out_pair[slot] = leaf;
                }
                entries.push(ZEntryCols {
                    on: F::ONE,
                    universes: univ,
                    name: thm.name,
                    ty: thm.ty,
                    address: [addr_start, named, address],
                    info: [info_start, info],
                    core: [first, second],
                    bits: bits_arr,
                    leaves,
                });
                stack.push(out_pair);
            }
        }
    }

    let roots = if items.is_empty() {
        None
    } else {
        ensure!(stack.len() == 1, "OpenWeaken tree must reduce to 1 root");
        Some((stack[0][0], stack[0][1]))
    };

    ensure!(branches.len() <= branch_h, "ZBranchAir overflow");
    ensure!(entries.len() <= entry_h, "ZEntryAir overflow");
    ensure!(copies.len() <= copy_h, "ZCopyAir overflow");

    let mut b_flat = vec![F::ZERO; branch_h * ZBranchCols::<u8>::width()];
    let bw = ZBranchCols::<u8>::width();
    for (r, row) in branches.into_iter().enumerate() {
        let dst: &mut ZBranchCols<F> = b_flat[r * bw..(r + 1) * bw].borrow_mut();
        *dst = row;
    }

    // Padding rows of ZEntryAir must still satisfy axiom_set == axiom_sets[0] for bits == [0,0,0]!
    let mut e_pad = ZEntryCols::<F>::default();
    e_pad.leaves[0][0] = axiom_sets[0];
    e_pad.leaves[1][0] = axiom_sets[0];
    let ew = ZEntryCols::<u8>::width();
    let mut e_flat = vec![F::ZERO; entry_h * ew];
    for r in 0..entry_h {
        let dst: &mut ZEntryCols<F> = e_flat[r * ew..(r + 1) * ew].borrow_mut();
        *dst = if r < entries.len() { entries[r] } else { e_pad };
    }

    let cw = ZCopyCols::<u8>::width();
    let mut c_flat = vec![F::ZERO; copy_h * cw];
    for (r, row) in copies.into_iter().enumerate() {
        let dst: &mut ZCopyCols<F> = c_flat[r * cw..(r + 1) * cw].borrow_mut();
        *dst = row;
    }

    Ok((
        RowMajorMatrix::new(b_flat, bw),
        RowMajorMatrix::new(e_flat, ew),
        RowMajorMatrix::new(c_flat, cw),
        roots,
    ))
}

/// Tree node specification for `Rearrange` (projects/reorders leaves from `source_root` into `target`).
#[derive(Clone, Debug)]
pub enum RearrangeTree {
    Empty,
    /// Open `leaf` inside `source_root` via Merkle `path` (each `(sibling, is_left_sibling)` from leaf to root).
    Open {
        leaf: Digest,
        path: Vec<(Digest, bool)>,
    },
    Branch(Box<RearrangeTree>, Box<RearrangeTree>),
}

impl RearrangeTree {
    pub fn count_leaves(&self) -> usize {
        match self {
            RearrangeTree::Empty | RearrangeTree::Open { .. } => 1,
            RearrangeTree::Branch(l, r) => l.count_leaves() + r.count_leaves(),
        }
    }
}

/// Generate padded `(ZItemAir, ZPathAir)` traces for `Rearrange` (or inactive tables when `tree` is `None`).
pub fn generate_rearrange_traces(
    source_root: Digest,
    tree: Option<&RearrangeTree>,
    item_h: usize,
    path_h: usize,
    compress_inputs: &mut Vec<[F; POSEIDON2_WIDTH]>,
    range8_mults: &mut [usize; 256],
    range5_mults: &mut [usize; 32],
) -> Result<(RowMajorMatrix<F>, RowMajorMatrix<F>, Option<Digest>)> {
    let hasher = Poseidon2MerkleHasher::new();
    let node_start: Digest = hash_start(tag::NODE);
    let mut items: Vec<ZItemCols<F>> = Vec::new();
    let mut paths: Vec<ZPathCols<F>> = Vec::new();

    fn emit_node(
        node: &RearrangeTree,
        is_root: bool,
        start_i: usize,
        source_root: Digest,
        hasher: &Poseidon2MerkleHasher,
        node_start: Digest,
        items: &mut Vec<ZItemCols<F>>,
        paths: &mut Vec<ZPathCols<F>>,
        compress_inputs: &mut Vec<[F; POSEIDON2_WIDTH]>,
        range8_mults: &mut [usize; 256],
        range5_mults: &mut [usize; 32],
    ) -> Result<(Digest, usize)> {
        match node {
            RearrangeTree::Empty => {
                let e = vlean_hash::empty();
                items.push(ZItemCols {
                    is_root: F::from_bool(is_root),
                    empty: F::ONE,
                    open: F::ZERO,
                    branch: F::ZERO,
                    i: F::from_usize(start_i),
                    k: F::ZERO,
                    lb: [F::ZERO; 2],
                    rb: [F::ZERO; 2],
                    x: e,
                    left: ZERO,
                    right: ZERO,
                    mid: ZERO,
                    target: source_root,
                });
                Ok((e, 1))
            }
            RearrangeTree::Open { leaf, path } => {
                ensure!(
                    path.len() <= MAX_REARRANGE_DEPTH,
                    "Rearrange path depth {} exceeds cap {MAX_REARRANGE_DEPTH}",
                    path.len()
                );
                let mut cur = *leaf;
                for (step_idx, &(sib, is_left_sib)) in path.iter().enumerate() {
                    let rem = path.len() - step_idx;
                    let (l, r) = if is_left_sib { (sib, cur) } else { (cur, sib) };
                    let inner = record_dm_hash(hasher, compress_inputs, node_start, l);
                    let out = record_dm_hash(hasher, compress_inputs, inner, r);
                    range5_mults[rem - 1] += 1;
                    paths.push(ZPathCols {
                        step: F::ONE,
                        done: F::ZERO,
                        i: F::from_usize(start_i),
                        r: F::from_usize(rem),
                        dir: F::from_bool(is_left_sib),
                        current: cur,
                        sibling: sib,
                        inner,
                        out,
                        context: source_root,
                    });
                    cur = out;
                }
                ensure!(
                    cur == source_root,
                    "Rearrange path does not reach source_root"
                );
                paths.push(ZPathCols {
                    step: F::ZERO,
                    done: F::ONE,
                    i: F::from_usize(start_i),
                    r: F::ZERO,
                    dir: F::ZERO,
                    current: cur,
                    sibling: ZERO,
                    inner: ZERO,
                    out: ZERO,
                    context: source_root,
                });
                items.push(ZItemCols {
                    is_root: F::from_bool(is_root),
                    empty: F::ZERO,
                    open: F::ONE,
                    branch: F::ZERO,
                    i: F::from_usize(start_i),
                    k: F::from_usize(path.len()),
                    lb: [F::ZERO; 2],
                    rb: [F::ZERO; 2],
                    x: *leaf,
                    left: ZERO,
                    right: ZERO,
                    mid: ZERO,
                    target: source_root,
                });
                Ok((*leaf, 1))
            }
            RearrangeTree::Branch(l_tree, r_tree) => {
                let (l_dig, m) = emit_node(
                    l_tree,
                    false,
                    start_i,
                    source_root,
                    hasher,
                    node_start,
                    items,
                    paths,
                    compress_inputs,
                    range8_mults,
                    range5_mults,
                )?;
                let (r_dig, q) = emit_node(
                    r_tree,
                    false,
                    start_i + m,
                    source_root,
                    hasher,
                    node_start,
                    items,
                    paths,
                    compress_inputs,
                    range8_mults,
                    range5_mults,
                )?;
                ensure!(
                    (1..=65536).contains(&m) && (1..=65536).contains(&q),
                    "subtree count out of bounds"
                );
                let lm1 = m - 1;
                let rm1 = q - 1;
                let lb = [lm1 & 0xff, lm1 >> 8];
                let rb = [rm1 & 0xff, rm1 >> 8];
                for &byte in lb.iter().chain(rb.iter()) {
                    range8_mults[byte] += 1;
                }
                let mid = record_dm_hash(hasher, compress_inputs, node_start, l_dig);
                let x = record_dm_hash(hasher, compress_inputs, mid, r_dig);
                items.push(ZItemCols {
                    is_root: F::from_bool(is_root),
                    empty: F::ZERO,
                    open: F::ZERO,
                    branch: F::ONE,
                    i: F::from_usize(start_i),
                    k: F::ZERO,
                    lb: [F::from_usize(lb[0]), F::from_usize(lb[1])],
                    rb: [F::from_usize(rb[0]), F::from_usize(rb[1])],
                    x,
                    left: l_dig,
                    right: r_dig,
                    mid,
                    target: source_root,
                });
                Ok((x, m + q))
            }
        }
    }

    let out_root = if let Some(t) = tree {
        let (r, _) = emit_node(
            t,
            true,
            0,
            source_root,
            &hasher,
            node_start,
            &mut items,
            &mut paths,
            compress_inputs,
            range8_mults,
            range5_mults,
        )?;
        Some(r)
    } else {
        None
    };

    ensure!(items.len() <= item_h, "ZItemAir overflow");
    ensure!(paths.len() <= path_h, "ZPathAir overflow");

    let iw = ZItemCols::<u8>::width();
    let mut i_flat = vec![F::ZERO; item_h * iw];
    for (r, row) in items.into_iter().enumerate() {
        let dst: &mut ZItemCols<F> = i_flat[r * iw..(r + 1) * iw].borrow_mut();
        *dst = row;
    }

    let pw = ZPathCols::<u8>::width();
    let mut p_flat = vec![F::ZERO; path_h * pw];
    for (r, row) in paths.into_iter().enumerate() {
        let dst: &mut ZPathCols<F> = p_flat[r * pw..(r + 1) * pw].borrow_mut();
        *dst = row;
    }

    Ok((
        RowMajorMatrix::new(i_flat, iw),
        RowMajorMatrix::new(p_flat, pw),
        out_root,
    ))
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use openvm_poseidon2_air::{Poseidon2Config, Poseidon2SubChip};
    use openvm_recursion_circuit::{
        bus::Poseidon2PermuteBus,
        primitives::{pow::PowerCheckerAir, range::RangeCheckerAir},
        transcript::poseidon2::Poseidon2Air,
    };
    use openvm_stark_backend::{
        prover::{AirProvingContext, ProvingContext},
        AirRef,
    };
    use vlean_zk_prove::{
        salted_merkle::{os_rng, random_f},
        Circuit, Engine, ZkSwirlEngine,
    };

    use super::*;
    use crate::primitives_gen::{
        generate_poseidon2_trace, generate_power_checker_trace, generate_range_checker_trace,
    };

    fn rand_digest(rng: &mut rand::rngs::StdRng) -> Digest {
        from_fn(|_| random_f(rng))
    }

    #[test]
    fn test_open_weaken_and_rearrange_airs_balanced_end_to_end_zk_swirl() {
        let mut rng = os_rng().expect("os rng");
        let axioms: [Digest; AXIOMS] = from_fn(|_| rand_digest(&mut rng));
        let axiom_sets = compute_axiom_sets(&axioms).expect("axiom sets");

        // 1. Build a real 2-leaf OpenWeaken tree: branch(theorem(bits 0b001 -> 0b101), copy(d_copy))
        let name = rand_digest(&mut rng);
        let ty = rand_digest(&mut rng);
        let d_copy = rand_digest(&mut rng);
        let weaken_items = vec![
            WeakenItem::Theorem(WeakenTheorem {
                universes: 2,
                name,
                ty,
                incoming_bits: 0b001,
                permitted_bits: 0b101,
            }),
            WeakenItem::Copy(d_copy),
            WeakenItem::Branch,
        ];
        let mut compress_inputs = Vec::new();
        let (b_mat, e_mat, c_mat, w_roots) =
            generate_weaken_traces(&axiom_sets, &weaken_items, 4, 4, 4, &mut compress_inputs)
                .expect("weaken traces");
        let (w_src, w_dst) = w_roots.expect("weaken roots");
        assert_ne!(w_src, w_dst);

        // 2. Build a real Rearrange tree projecting/reordering leaves of `src = node(node(l0, l1), l2)`
        //    into `dst = node(EMPTY, node(l2, l0))`!
        let l0 = rand_digest(&mut rng);
        let l1 = rand_digest(&mut rng);
        let l2 = rand_digest(&mut rng);
        let n01 = vlean_hash::node(&l0, &l1);
        let src_tree = vlean_hash::node(&n01, &l2);
        let rearrange_tree = RearrangeTree::Branch(
            Box::new(RearrangeTree::Empty),
            Box::new(RearrangeTree::Branch(
                Box::new(RearrangeTree::Open {
                    leaf: l2,
                    path: vec![(n01, true)],
                }),
                Box::new(RearrangeTree::Open {
                    leaf: l0,
                    path: vec![(l1, false), (l2, false)],
                }),
            )),
        );
        let mut range8 = [0usize; 256];
        let mut range5 = [0usize; 32];
        let (i_mat, p_mat, r_dst) = generate_rearrange_traces(
            src_tree,
            Some(&rearrange_tree),
            8,
            8,
            &mut compress_inputs,
            &mut range8,
            &mut range5,
        )
        .expect("rearrange traces");
        let r_dst = r_dst.expect("rearrange root");
        assert_eq!(
            r_dst,
            vlean_hash::node(&vlean_hash::empty(), &vlean_hash::node(&l2, &l0))
        );

        // 3. Prove & verify ALL 5 vlean statement AIRs + real Poseidon2Air + PowerCheckerAir +
        //    RangeCheckerAir with zero mirrors on Poseidon2/Range/Path/Item buses!
        let p2_mat = generate_poseidon2_trace(&[], &compress_inputs, 32).expect("p2 trace");
        let pow_mat = generate_power_checker_trace(&[0; 32], &range5);
        let rng_mat = generate_range_checker_trace(&range8);

        // Tiny root emitter AIR sending the 2 test pairs onto WeakenPairBus & RearrangeBus
        struct PairSeedAir {
            w_bus: WeakenPairBus,
            r_bus: RearrangeBus,
            w_pair: [F; 16],
            r_pair: [F; 16],
        }
        impl BaseAir<F> for PairSeedAir {
            fn width(&self) -> usize {
                1
            }
        }
        impl BaseAirWithPublicValues<F> for PairSeedAir {}
        impl PartitionedBaseAir<F> for PairSeedAir {}
        impl<AB: AirBuilder<F = F> + InteractionBuilder> Air<AB> for PairSeedAir {
            fn eval(&self, b: &mut AB) {
                let on = {
                    let main = b.main();
                    let v = main.row_slice(0).unwrap()[0];
                    v
                };
                b.assert_bool(on);
                self.w_bus.0.send(b, self.w_pair.map(AB::Expr::from), on);
                self.r_bus.0.send(b, self.r_pair.map(AB::Expr::from), on);
            }
        }
        let mut w_pair = [F::ZERO; 16];
        w_pair[..8].copy_from_slice(&w_src);
        w_pair[8..].copy_from_slice(&w_dst);
        let mut r_pair = [F::ZERO; 16];
        r_pair[..8].copy_from_slice(&src_tree);
        r_pair[8..].copy_from_slice(&r_dst);

        let p2_sub = Poseidon2SubChip::<F, 1>::new(Poseidon2Config::default().constants).air;
        let airs: Vec<AirRef<vlean_zk_prove::SC>> = vec![
            Arc::new(PairSeedAir {
                w_bus: WeakenPairBus::new(10),
                r_bus: RearrangeBus::new(11),
                w_pair,
                r_pair,
            }),
            Arc::new(ZBranchAir {
                poseidon2_compress_bus: Poseidon2CompressBus::new(1),
                pair_bus: WeakenPairBus::new(10),
            }),
            Arc::new(ZEntryAir {
                poseidon2_compress_bus: Poseidon2CompressBus::new(1),
                pair_bus: WeakenPairBus::new(10),
                axiom_sets,
            }),
            Arc::new(ZCopyAir {
                pair_bus: WeakenPairBus::new(10),
            }),
            Arc::new(ZItemAir {
                poseidon2_compress_bus: Poseidon2CompressBus::new(1),
                range_bus: RangeCheckerBus::new(2),
                rearrange_bus: RearrangeBus::new(11),
                item_bus: ZItemBus::new(12),
                path_bus: ZPathBus::new(13),
            }),
            Arc::new(ZPathAir {
                poseidon2_compress_bus: Poseidon2CompressBus::new(1),
                range_bus: RangeCheckerBus::new(2),
                path_bus: ZPathBus::new(13),
            }),
            Arc::new(Poseidon2Air::<F, 1> {
                subair: p2_sub,
                poseidon2_permute_bus: Poseidon2PermuteBus::new(0),
                poseidon2_compress_bus: Poseidon2CompressBus::new(1),
            }),
            Arc::new(PowerCheckerAir::<2, 32> {
                pow_bus: openvm_recursion_circuit::primitives::bus::PowerCheckerBus::new(3),
                range_bus: RangeCheckerBus::new(2),
            }),
            Arc::new(RangeCheckerAir::<8> {
                bus: RangeCheckerBus::new(2),
            }),
        ];
        let seed_mat = RowMajorMatrix::new(vec![F::ONE], 1);
        let traces = vec![
            seed_mat, b_mat, e_mat, c_mat, i_mat, p_mat, p2_mat, pow_mat, rng_mat,
        ];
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
        let (mut pk, mut vk) = ZkSwirlEngine::keygen(&circuit).expect("keygen");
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
        let proof = ZkSwirlEngine::prove(&pk, ProvingContext::new(per_trace)).expect("prove");
        ZkSwirlEngine::verify(&vk, &vec![Vec::new(); num_airs], &proof).expect("verify");
    }

    #[test]
    fn test_weaken_rejects_universes_at_small_limit_and_64_rearrange_fits_default_heights() {
        let mk_dig = |seed: u32| -> Digest {
            let mut d = ZERO;
            d[0] = F::from_u32(seed);
            vlean_hash::compress(&ZERO, &d)
        };
        let axioms = [mk_dig(1), mk_dig(2), mk_dig(3)];
        let axiom_sets = compute_axiom_sets(&axioms).expect("axiom sets");
        let mut comp = Vec::new();
        let bad = generate_weaken_traces(
            &axiom_sets,
            &[WeakenItem::Theorem(WeakenTheorem {
                universes: u64::from(vlean_hash::SMALL_LIMIT),
                name: ZERO,
                ty: ZERO,
                incoming_bits: 0,
                permitted_bits: 0,
            })],
            4,
            4,
            4,
            &mut comp,
        );
        assert!(bad.is_err(), "universes >= SMALL_LIMIT must be rejected");

        // Build a balanced 64-leaf tree (depth 6), then extend by 26 ancestors -> depth 32!
        let leaves: Vec<Digest> = (0..64u32).map(|i| mk_dig(1000 + i)).collect();
        let mut levels: Vec<Vec<Digest>> = vec![leaves.clone()];
        while levels.last().unwrap().len() > 1 {
            let cur = levels.last().unwrap();
            let next: Vec<Digest> = cur
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| vlean_hash::node(&p[0], &p[1]))
                .collect();
            levels.push(next);
        }
        let balanced64 = levels[6][0];
        let mut anc_sibs = Vec::with_capacity(26);
        let mut deep_root = balanced64;
        for d in 0..26u32 {
            let sib = mk_dig(5000 + d);
            anc_sibs.push(sib);
            deep_root = vlean_hash::node(&deep_root, &sib);
        }
        // Build RearrangeTree for node(EMPTY, leaf_tree(64 leaves)) at depth 32!
        let make_leaf = |idx: usize| -> RearrangeTree {
            let mut path = Vec::with_capacity(32);
            let mut cur = idx;
            for lv in 0..6 {
                let is_right = (cur & 1) == 1;
                path.push((levels[lv][cur ^ 1], is_right));
                cur >>= 1;
            }
            for &sib in &anc_sibs {
                path.push((sib, false));
            }
            RearrangeTree::Open {
                leaf: leaves[idx],
                path,
            }
        };
        fn fold_tree(mut items: Vec<RearrangeTree>) -> RearrangeTree {
            while items.len() > 1 {
                let mut next = Vec::with_capacity(items.len() / 2);
                let mut it = items.into_iter();
                while let (Some(l), Some(r)) = (it.next(), it.next()) {
                    next.push(RearrangeTree::Branch(Box::new(l), Box::new(r)));
                }
                items = next;
            }
            items.pop().unwrap()
        }
        let proj64 = fold_tree((0..64).map(make_leaf).collect());
        let target = RearrangeTree::Branch(Box::new(RearrangeTree::Empty), Box::new(proj64));

        let mut comp2 = Vec::new();
        let mut r8 = [0usize; 256];
        let mut r5 = [0usize; 32];
        // Fits AIR 30 = 2^8 = 256 (129 items) and AIR 31 = 2^12 = 4,096 (2,112 paths)!
        let (_, _, dst) = generate_rearrange_traces(
            deep_root,
            Some(&target),
            1 << 8,
            1 << 12,
            &mut comp2,
            &mut r8,
            &mut r5,
        )
        .expect("64-assumption depth-32 Rearrange with EMPTY must fit 2^8 / 2^12");
        assert_eq!(
            dst.unwrap(),
            vlean_hash::node(&vlean_hash::empty(), &balanced64)
        );
    }
}
