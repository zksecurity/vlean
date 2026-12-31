//! The tables of Z0 next to the stock verifier. None of them reads a next row.
//!
//! The statement table sends the pair of the child's `after` root and the public one. Each other
//! row receives a pair and shows that the second root follows from the first: a branch sends the
//! pairs of its children, an entry widens the axioms of a theorem, and a copy has equal roots.
use openvm_continuations::circuit::inner::bus::{PvsAirConsistencyBus, PvsAirConsistencyMessage};
use openvm_recursion_circuit::{
    bus::{
        CachedCommitBusMessage, Poseidon2CompressMessage, PreHashMessage, PublicValuesBusMessage,
    },
    system::BusInventory,
};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilderWithPublicValues, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;
use std::{array::from_fn, borrow::Borrow};
use vlean_hash::{tag, Digest, F};

/// Public values of the child's first table: the keys of all layers below it.
pub const CHILD_KEYS: usize = 66;
/// The number of standard axioms.
pub const AXIOMS: usize = 3;

#[derive(Clone, Debug)]
pub struct Buses {
    pub stock: BusInventory,
    pub consistency: PvsAirConsistencyBus,
    /// Two roots, of which the second is to follow from the first.
    pub pair: PermutationCheckBus,
}

/// Checks that the child is a proof of the recursive join whose child is one, too. Then all keys
/// below it are constants.
#[derive(Debug)]
pub struct KeyAir {
    pub buses: Buses,
    pub child: [F; CHILD_KEYS],
}
#[derive(Debug)]
pub struct StatementAir(pub Buses);
#[derive(Debug)]
pub struct BranchAir(pub Buses);
#[derive(Debug)]
pub struct EntryAir {
    pub buses: Buses,
    /// The digests of all sets of standard axioms by their bits.
    pub axiom_sets: [Digest; 1 << AXIOMS],
}
#[derive(Debug)]
pub struct CopyAir(pub Buses);

type D<T> = [T; 8];

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy)]
pub struct KeyRow<T> {
    pub on: T,
}
#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy)]
pub struct StatementRow<T> {
    /// The child's `after`.
    pub joined: D<T>,
}
#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy)]
pub struct BranchRow<T> {
    pub on: T,
    /// The left and right child, the state between them, and the node, in both trees.
    pub trees: [[D<T>; 4]; 2],
}
#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy)]
pub struct EntryRow<T> {
    pub on: T,
    pub universes: T,
    pub name: D<T>,
    pub ty: D<T>,
    /// The states of the address hash, of which the last is the address.
    pub address: [D<T>; 3],
    /// The states of the info hash, of which the last is the info.
    pub info: [D<T>; 2],
    /// The states of the core hash after the address and the info.
    pub core: [D<T>; 2],
    /// The axioms of the child's leaf, and those of the wider one.
    pub bits: [[T; AXIOMS]; 2],
    /// For both: the axiom set, the core and the leaf.
    pub leaves: [[D<T>; 3]; 2],
}
#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy)]
pub struct CopyRow<T> {
    pub on: T,
    pub root: D<T>,
}

macro_rules! layout {
    ($air:ident, $row:ident, $pvs:expr) => {
        impl BaseAir<F> for $air {
            fn width(&self) -> usize {
                $row::<u8>::width()
            }
        }
        impl BaseAirWithPublicValues<F> for $air {
            fn num_public_values(&self) -> usize {
                $pvs
            }
        }
        impl PartitionedBaseAir<F> for $air {}
    };
}
layout!(KeyAir, KeyRow, 0);
layout!(StatementAir, StatementRow, 16);
layout!(BranchAir, BranchRow, 0);
layout!(EntryAir, EntryRow, 0);
layout!(CopyAir, CopyRow, 0);

/// The state of a hash after its header.
pub fn hash_start<E: PrimeCharacteristicRing>(tag: u32) -> D<E> {
    let state = vlean_hash::hash_tagged(tag, &[], &[]).expect("a header without fields");
    vlean_hash::to_u32s(&state).map(E::from_u32)
}

impl Buses {
    /// `output` is the compression of `x` and `y`.
    fn hash<AB: InteractionBuilder>(
        &self,
        b: &mut AB,
        x: D<AB::Expr>,
        y: D<AB::Expr>,
        output: D<AB::Expr>,
        on: impl Into<AB::Expr>,
    ) {
        self.stock.poseidon2_compress_bus.lookup_key(
            b,
            Poseidon2CompressMessage {
                input: from_fn(|i| {
                    if i < 8 {
                        x[i].clone()
                    } else {
                        y[i - 8].clone()
                    }
                }),
                output: from_fn(|i| output[i].clone() - x[i].clone()),
            },
            on,
        );
    }
}

fn digest<V: Copy + Into<E>, E>(limbs: D<V>) -> D<E> {
    limbs.map(Into::into)
}

impl<AB: InteractionBuilder<F = F>> Air<AB> for KeyAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let row: &KeyRow<AB::Var> = (*row).borrow();
        b.assert_one(row.on);
        let constants = |from: usize| from_fn(|k| self.child[from + k].into());
        for (i, value) in self.child.into_iter().enumerate() {
            self.buses.stock.public_values_bus.receive(
                b,
                AB::Expr::ZERO,
                PublicValuesBusMessage {
                    air_idx: AB::Expr::ZERO,
                    pv_idx: AB::Expr::from_usize(i),
                    value: value.into(),
                },
                row.on,
            );
        }
        // The child's own child is the recursive join as well, whose key ends the constants.
        self.buses.stock.cached_commit_bus.receive(
            b,
            AB::Expr::ZERO,
            CachedCommitBusMessage {
                air_idx: AB::Expr::from_u8(3),
                cached_idx: AB::Expr::ZERO,
                global_cached_idx: AB::Expr::ZERO,
                cached_commit: constants(CHILD_KEYS - 16),
            },
            row.on,
        );
        self.buses.stock.pre_hash_bus.receive(
            b,
            AB::Expr::ZERO,
            PreHashMessage {
                vk_pre_hash: constants(CHILD_KEYS - 8),
            },
            row.on,
        );
        self.buses.consistency.add_key_with_lookups(
            b,
            AB::Expr::ZERO,
            PvsAirConsistencyMessage {
                deferral_flag: AB::Expr::ZERO,
                has_verifier_pvs: AB::Expr::ONE,
            },
            row.on,
        );
    }
}

impl<AB: InteractionBuilder<F = F> + AirBuilderWithPublicValues> Air<AB> for StatementAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let row: &StatementRow<AB::Var> = (*row).borrow();
        let public: Vec<AB::Expr> = b.public_values().iter().map(|&x| x.into()).collect();
        let (before, after) = public.split_at(8);
        let joined: D<AB::Expr> = digest(row.joined);
        for (i, value) in before.iter().chain(&joined).enumerate() {
            self.0.stock.public_values_bus.receive(
                b,
                AB::Expr::ZERO,
                PublicValuesBusMessage {
                    air_idx: AB::Expr::ONE,
                    pv_idx: AB::Expr::from_usize(i),
                    value: value.clone(),
                },
                AB::Expr::ONE,
            );
        }
        self.0.consistency.lookup_key(
            b,
            AB::Expr::ZERO,
            PvsAirConsistencyMessage {
                deferral_flag: AB::Expr::ZERO,
                has_verifier_pvs: AB::Expr::ONE,
            },
            AB::Expr::ONE,
        );
        let pair = joined.into_iter().chain(after.iter().cloned());
        self.0.pair.send(b, pair, AB::Expr::ONE);
    }
}

impl<AB: InteractionBuilder<F = F>> Air<AB> for BranchAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let row: &BranchRow<AB::Var> = (*row).borrow();
        b.assert_bool(row.on);
        let pair = |i: usize| row.trees.into_iter().flat_map(move |tree| tree[i]);
        self.0.pair.receive(b, pair(3), row.on);
        self.0.pair.send(b, pair(0), row.on);
        self.0.pair.send(b, pair(1), row.on);
        for [left, right, middle, node] in row.trees {
            self.0.hash(
                b,
                hash_start(tag::NODE),
                digest(left),
                digest(middle),
                row.on,
            );
            self.0
                .hash(b, digest(middle), digest(right), digest(node), row.on);
        }
    }
}

impl<AB: InteractionBuilder<F = F>> Air<AB> for EntryAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let row: &EntryRow<AB::Var> = (*row).borrow();
        b.assert_bool(row.on);
        let [incoming, permitted] = row.bits;
        for k in 0..AXIOMS {
            b.assert_bool(incoming[k]);
            b.assert_bool(permitted[k]);
            b.assert_zero(incoming[k] * (AB::Expr::ONE - permitted[k]));
        }

        // Only theorems are widened. The tags are in the headers of the address and the info, which
        // have the same universes and type.
        let header = |tag: u32| -> D<AB::Expr> {
            from_fn(|i| match i {
                0 => AB::Expr::from_u32(tag),
                1 => row.universes.into(),
                _ => AB::Expr::ZERO,
            })
        };
        let zero = || from_fn(|_| AB::Expr::ZERO);
        let [start, info] = row.info;
        self.buses
            .hash(b, zero(), header(tag::INFO_THM), digest(start), row.on);
        self.buses
            .hash(b, digest(start), digest(row.ty), digest(info), row.on);
        let [start, named, address] = row.address;
        self.buses
            .hash(b, zero(), header(tag::ADDR_THM), digest(start), row.on);
        self.buses
            .hash(b, digest(start), digest(row.name), digest(named), row.on);
        self.buses
            .hash(b, digest(named), digest(row.ty), digest(address), row.on);

        let [first, second] = row.core;
        self.buses.hash(
            b,
            hash_start(tag::CORE),
            digest(address),
            digest(first),
            row.on,
        );
        self.buses
            .hash(b, digest(first), digest(info), digest(second), row.on);
        for (bits, [set, core, leaf]) in row.bits.into_iter().zip(row.leaves) {
            for (j, limb) in set.into_iter().enumerate() {
                let mut value = AB::Expr::ZERO;
                for (i, constant) in self.axiom_sets.iter().enumerate() {
                    let mut term: AB::Expr = constant[j].into();
                    for (k, &bit) in bits.iter().enumerate() {
                        let bit: AB::Expr = bit.into();
                        term *= if i >> k & 1 == 1 {
                            bit
                        } else {
                            AB::Expr::ONE - bit
                        };
                    }
                    value += term;
                }
                b.assert_eq(limb, value);
            }
            self.buses
                .hash(b, digest(second), digest(set), digest(core), row.on);
            self.buses
                .hash(b, hash_start(tag::LEAF), digest(core), digest(leaf), row.on);
        }
        let pair = row.leaves.into_iter().flat_map(|[_, _, leaf]| leaf);
        self.buses.pair.receive(b, pair, row.on);
    }
}

impl<AB: InteractionBuilder<F = F>> Air<AB> for CopyAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let row: &CopyRow<AB::Var> = (*row).borrow();
        b.assert_bool(row.on);
        self.0
            .pair
            .receive(b, [row.root; 2].into_iter().flatten(), row.on);
    }
}
