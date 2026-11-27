//! The two public statements and the Rearrange item table of section 10.7.
use openvm_continuations::circuit::inner::bus::{PvsAirConsistencyBus, PvsAirConsistencyMessage};
use openvm_recursion_circuit::{
    bus::{
        CachedCommitBusMessage, Poseidon2CompressMessage, PreHashMessage, PublicValuesBusMessage,
    },
    primitives::bus::RangeCheckerBusMessage,
    system::BusInventory,
};
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{InteractionBuilder, PermutationCheckBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;
use std::{array::from_fn, borrow::Borrow};
use vlean_spike::F;

pub(crate) struct KeyAir {
    pub stock: BusInventory,
    pub consistency: PvsAirConsistencyBus,
    pub flag: u8,
}
pub(crate) struct StatementAir {
    pub stock: BusInventory,
    pub consistency: PvsAirConsistencyBus,
    pub double: PermutationCheckBus,
    pub item: PermutationCheckBus,
}
pub(crate) struct ItemAir {
    pub stock: BusInventory,
    pub path: PermutationCheckBus,
    pub item: PermutationCheckBus,
}
#[repr(C)]
#[derive(AlignedBorrow)]
pub(crate) struct KeyRow<T> {
    pub i: T,
    pub v: T,
    pub l: T,
    pub j: T,
    pub u: T,
    pub child: [T; 66],
}
#[repr(C)]
#[derive(AlignedBorrow)]
pub(crate) struct StatementRow<T> {
    pub t: T,
    pub u: T,
    pub a: T,
    pub k: T,
    pub nb: [T; 3],
    pub a0: [T; 8],
    pub b0: [T; 8],
    pub a1: [T; 8],
    pub b1: [T; 8],
}
#[repr(C)]
#[derive(AlignedBorrow, Default)]
pub(crate) struct ItemRow<T> {
    pub empty: T,
    pub open: T,
    pub branch: T,
    pub i: T,
    pub k: T,
    pub lb: [T; 3],
    pub rb: [T; 3],
    pub x: [T; 8],
    pub target: [T; 8],
    pub left: [T; 8],
    pub right: [T; 8],
    pub mid: [T; 8],
}
macro_rules! layout {
    ($name:ident,$width:expr,$pvs:expr) => {
        impl BaseAir<F> for $name {
            fn width(&self) -> usize {
                $width
            }
        }
        impl BaseAirWithPublicValues<F> for $name {
            fn num_public_values(&self) -> usize {
                $pvs
            }
        }
        impl PartitionedBaseAir<F> for $name {}
    };
}
layout!(KeyAir, KeyRow::<u8>::width(), 66);
layout!(StatementAir, StatementRow::<u8>::width(), 16);
layout!(ItemAir, ItemRow::<u8>::width(), 0);
impl<AB: InteractionBuilder<F = F> + AirBuilderWithPublicValues> Air<AB> for KeyAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let local = main.row_slice(0).unwrap();
        let next = main.row_slice(1).unwrap();
        let r: &KeyRow<AB::Var> = (*local).borrow();
        let n: &KeyRow<AB::Var> = (*next).borrow();
        let p = b.public_values().to_vec();
        let c = &r.child;
        let f = c[0];
        let d = c[49];
        let depth = p[49];
        let h = r.v - r.l - r.j - r.u;
        for bit in [r.v, r.l, r.j, r.u] {
            b.assert_bool(bit);
        }
        b.assert_bool(h.clone());
        b.when_first_row().assert_one(r.v);
        b.when_first_row().assert_zero(r.i);
        b.when_transition().assert_bool(r.v - n.v);
        b.when_transition()
            .when(n.v)
            .assert_eq(n.i, r.i + AB::Expr::ONE);
        b.when(r.v).assert_bool(r.i);
        b.assert_eq(r.v * f, r.j + AB::Expr::TWO * (r.u + h.clone()));
        b.assert_eq(r.v * d, r.u + AB::Expr::TWO * h.clone());
        b.assert_eq(
            r.v * Into::<AB::Expr>::into(depth),
            r.j + AB::Expr::TWO * (r.u + h.clone()),
        );
        b.when_transition().when(n.v).assert_eq(n.child[0], f);
        b.assert_eq(p[0], AB::Expr::from_u8(self.flag));
        let g = AB::Expr::from_u8(self.flag - 1);
        b.assert_eq(r.l, (AB::Expr::ONE - g.clone()) * r.v);
        for (idx, &value) in c.iter().enumerate() {
            self.stock.public_values_bus.receive(
                b,
                r.i,
                PublicValuesBusMessage {
                    air_idx: AB::Expr::ZERO,
                    pv_idx: AB::Expr::from_usize(idx),
                    value: value.into(),
                },
                r.v,
            );
        }
        let join = r.u + h.clone();
        for k in 0..16 {
            b.when(r.v).assert_eq(p[1 + k], c[1 + k]);
            b.when(r.v - r.l).assert_eq(p[17 + k], c[17 + k]);
            b.when(join.clone()).assert_eq(p[33 + k], c[33 + k]);
            b.when(h.clone()).assert_eq(p[50 + k], c[50 + k]);
            b.when(r.l).assert_zero(c[17 + k]);
            b.when(r.l + r.j).assert_zero(c[33 + k]);
            b.when(r.v - h.clone()).assert_zero(c[50 + k]);
            b.when(r.l).assert_zero(p[33 + k]);
            b.when(r.l + r.j).assert_zero(p[50 + k]);
        }
        let cached_commit =
            from_fn(|k| r.l * c[1 + k] + r.j * c[17 + k] + r.u * c[33 + k] + h.clone() * c[50 + k]);
        self.stock.cached_commit_bus.receive(
            b,
            r.i,
            CachedCommitBusMessage {
                air_idx: AB::Expr::from_u8(3),
                cached_idx: AB::Expr::ZERO,
                global_cached_idx: AB::Expr::ZERO,
                cached_commit,
            },
            r.v,
        );
        let vk_pre_hash = from_fn(|k| {
            r.l * Into::<AB::Expr>::into(p[25 + k])
                + r.j * Into::<AB::Expr>::into(p[41 + k])
                + join.clone() * Into::<AB::Expr>::into(p[58 + k])
        });
        self.stock
            .pre_hash_bus
            .receive(b, r.i, PreHashMessage { vk_pre_hash }, r.v);
        self.consistency.add_key_with_lookups(
            b,
            r.i,
            PvsAirConsistencyMessage {
                deferral_flag: AB::Expr::ZERO,
                has_verifier_pvs: AB::Expr::ONE,
            },
            r.v,
        );
    }
}
impl<AB: InteractionBuilder<F = F> + AirBuilderWithPublicValues> Air<AB> for StatementAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let local = main.row_slice(0).unwrap();
        let next = main.row_slice(1).unwrap();
        let r: &StatementRow<AB::Var> = (*local).borrow();
        let n: &StatementRow<AB::Var> = (*next).borrow();
        let p = b.public_values().to_vec();
        let v = r.t + r.u + r.a;
        for bit in [r.t, r.u, r.a] {
            b.assert_bool(bit);
        }
        b.assert_bool(v.clone());
        b.when_first_row().assert_one(v.clone());
        b.when_transition().assert_zero(n.t + n.u + n.a);
        for (i, before, after, on) in [(0, r.a0, r.b0, v.clone()), (1, r.a1, r.b1, r.t.into())] {
            for (j, x) in before.into_iter().chain(after).enumerate() {
                self.stock.public_values_bus.receive(
                    b,
                    AB::Expr::from_usize(i),
                    PublicValuesBusMessage {
                        air_idx: AB::Expr::ONE,
                        pv_idx: AB::Expr::from_usize(j),
                        value: x.into(),
                    },
                    on.clone(),
                );
            }
            self.consistency.lookup_key(
                b,
                AB::Expr::from_usize(i),
                PvsAirConsistencyMessage {
                    deferral_flag: AB::Expr::ZERO,
                    has_verifier_pvs: AB::Expr::ONE,
                },
                on,
            );
        }
        for x in r.a1.into_iter().chain(r.b1) {
            b.when(r.u + r.a).assert_zero(x);
        }
        b.when(r.a).assert_zero(r.k);
        for x in r.nb {
            b.when(r.u + r.t).assert_zero(x);
            byte(b, &self.stock, x, r.a);
        }
        for (j, x) in r.a0.into_iter().enumerate() {
            b.when(r.t + r.a).assert_eq(x, p[j]);
        }
        let before: [AB::Expr; 8] = from_fn(|j| p[j].into());
        let after: [AB::Expr; 8] = from_fn(|j| p[8 + j].into());
        for (a, z, target, on) in [
            (r.a1, r.b1, r.b0.map(Into::into), r.t),
            (r.a0, r.b0, before, r.u),
        ] {
            self.double.send(
                b,
                [r.k.into()]
                    .into_iter()
                    .chain(a.map(Into::into))
                    .chain(z.map(Into::into))
                    .chain(target)
                    .chain(after.clone()),
                on,
            );
        }
        self.item.send(
            b,
            [AB::Expr::ZERO, unpack(r.nb.map(Into::into))]
                .into_iter()
                .chain(after)
                .chain(r.b0.map(Into::into)),
            r.a,
        );
    }
}

fn unpack<E: PrimeCharacteristicRing>([lo, mid, hi]: [E; 3]) -> E {
    lo + mid * E::from_u32(256) + hi * E::from_u32(65536)
}
fn byte<AB: InteractionBuilder>(b: &mut AB, stock: &BusInventory, x: AB::Var, on: AB::Var) {
    stock.range_checker_bus.lookup_key(
        b,
        RangeCheckerBusMessage {
            value: x.into(),
            max_bits: AB::Expr::from_u8(8),
        },
        on,
    );
}

impl<AB: InteractionBuilder<F = F>> Air<AB> for ItemAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let local = main.row_slice(0).unwrap();
        let r: &ItemRow<AB::Var> = (*local).borrow();
        let leaf = r.empty + r.open;
        let live = leaf.clone() + r.branch;
        for bit in [r.empty, r.open, r.branch] {
            b.assert_bool(bit);
        }
        b.assert_bool(live.clone());
        for x in r.lb.into_iter().chain(r.rb) {
            b.when(leaf.clone()).assert_zero(x);
            byte(b, &self.stock, x, r.branch);
        }
        let m = AB::Expr::ONE + unpack(r.lb.map(Into::into));
        let q = AB::Expr::ONE + unpack(r.rb.map(Into::into));
        let n = m.clone() + q.clone() - AB::Expr::ONE + r.branch;
        let msg = |i: AB::Expr, n: AB::Expr, x: [AB::Var; 8]| {
            [i, n]
                .into_iter()
                .chain(x.map(Into::into))
                .chain(r.target.map(Into::into))
        };
        self.item.receive(b, msg(r.i.into(), n, r.x), live);
        self.item
            .send(b, msg(r.i.into(), m.clone(), r.left), r.branch);
        self.item.send(b, msg(m + r.i, q, r.right), r.branch);
        self.path.send(b, msg(r.i.into(), r.k.into(), r.x), r.open);
        b.when(r.branch + r.empty).assert_zero(r.k);
        for x in r.left.into_iter().chain(r.right).chain(r.mid) {
            b.when(leaf.clone()).assert_zero(x);
        }
        for (x, e) in r.x.into_iter().zip(vlean_hash::empty()) {
            b.when(r.empty).assert_eq(x, e);
        }
        let header: [AB::Expr; 8] = vlean_hash::hash_tagged(vlean_hash::tag::NODE, &[], &[])
            .unwrap()
            .map(Into::into);
        for (left, right, out) in [
            (header, r.left, r.mid),
            (r.mid.map(Into::into), r.right, r.x),
        ] {
            self.stock.poseidon2_compress_bus.lookup_key(
                b,
                Poseidon2CompressMessage {
                    input: from_fn(|i| {
                        if i < 8 {
                            left[i].clone()
                        } else {
                            right[i - 8].into()
                        }
                    }),
                    output: from_fn(|i| out[i] - left[i].clone()),
                },
                r.branch,
            );
        }
    }
}
