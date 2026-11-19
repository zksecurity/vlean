//! The two public statements and the reserved table of section 10.7.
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
    pub path: PermutationCheckBus,
}
pub(crate) struct ZeroAir;
#[repr(C)]
#[derive(AlignedBorrow)]
pub(crate) struct KeyRow<T> {
    pub i: T,
    pub v: T,
    pub l: T,
    pub j: T,
    pub u: T,
    pub inv: T,
    pub gap: [T; 8],
    pub child: [T; 66],
}
#[repr(C)]
#[derive(AlignedBorrow)]
pub(crate) struct StatementRow<T> {
    pub a: T,
    pub b: T,
    pub v: T,
    pub w: T,
    pub k: T,
    pub x: [T; 8],
    pub y: [T; 8],
    pub half: [T; 4],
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
layout!(ZeroAir, 1, 0);

impl<AB: AirBuilder<F = F>> Air<AB> for ZeroAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        b.assert_zero(main.get(0, 0).unwrap());
    }
}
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
        b.when(AB::Expr::ONE - r.v).assert_zero(r.inv);
        b.when_first_row().assert_one(r.v);
        b.when_first_row().assert_zero(r.i);
        b.when_transition().assert_bool(r.v - n.v);
        b.when_transition()
            .when(n.v)
            .assert_eq(n.i, r.i + AB::Expr::ONE);
        b.when(r.v).assert_bool(r.i);
        b.assert_eq(r.v * f, r.j + AB::Expr::TWO * (r.u + h.clone()));
        b.when(r.l + r.j).assert_zero(d);
        b.when(r.u).assert_one(d);
        b.assert_eq(d * (d - AB::Expr::ONE) * r.inv, h.clone());
        b.when_transition().when(n.v).assert_eq(n.child[0], f);
        b.assert_eq(p[0], AB::Expr::from_u8(self.flag));
        let g = AB::Expr::from_u8(self.flag - 1);
        b.assert_eq(r.l, (AB::Expr::ONE - g.clone()) * r.v);
        b.when(r.l).assert_zero(depth);
        b.when(r.j).assert_one(depth);
        let diff = Into::<AB::Expr>::into(depth) - g.clone() - d;
        let other = Into::<AB::Expr>::into(depth) - g - n.child[49];
        let mut gap = AB::Expr::ZERO;
        for (k, bit) in r.gap.into_iter().enumerate() {
            b.assert_bool(bit);
            gap += bit * AB::Expr::from_usize(1 << k);
        }
        b.when(r.v).assert_eq(diff.clone(), gap);
        b.when_first_row().assert_zero(diff.clone() * other);
        b.when_first_row().assert_zero((AB::Expr::ONE - n.v) * diff);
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
        self.stock.range_checker_bus.lookup_key(
            b,
            RangeCheckerBusMessage {
                value: d.into(),
                max_bits: AB::Expr::from_u8(8),
            },
            r.v,
        );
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
        for bit in [r.a, r.b, r.v, r.w] {
            b.assert_bool(bit);
        }
        b.assert_bool(r.a + r.b);
        b.when_first_row().assert_one(r.a);
        b.when_first_row().assert_zero(r.b);
        b.when_transition().assert_zero(n.a);
        b.when_transition().assert_eq(n.b, r.a);
        b.when_last_row().assert_zero(r.a);
        b.when(r.a).assert_one(r.v);
        b.when(AB::Expr::ONE - r.a - r.b).assert_zero(r.v);
        b.when(r.w).assert_one(r.v);
        b.when(AB::Expr::ONE - r.w).assert_zero(r.k);
        let empty = vlean_hash::empty();
        for k in 0..8 {
            b.when(r.v - r.w).assert_eq(r.y[k], p[8 + k]);
            b.when(r.b * (AB::Expr::ONE - r.v))
                .assert_eq(r.x[k], empty[k]);
            b.when(r.a * (AB::Expr::ONE - n.v)).assert_eq(r.x[k], p[k]);
        }
        for (idx, value) in r.x.into_iter().chain(r.y).enumerate() {
            self.stock.public_values_bus.receive(
                b,
                r.b,
                PublicValuesBusMessage {
                    air_idx: AB::Expr::ONE,
                    pv_idx: AB::Expr::from_usize(idx),
                    value: value.into(),
                },
                r.v,
            );
        }
        self.consistency.lookup_key(
            b,
            r.b,
            PvsAirConsistencyMessage {
                deferral_flag: AB::Expr::ZERO,
                has_verifier_pvs: AB::Expr::ONE,
            },
            r.v,
        );
        self.stock.range_checker_bus.lookup_key(
            b,
            RangeCheckerBusMessage {
                value: r.k - AB::Expr::ONE,
                max_bits: AB::Expr::from_u8(8),
            },
            r.w,
        );
        self.path.send(
            b,
            [-AB::Expr::ONE - r.b, r.k.into()]
                .into_iter()
                .chain(r.y.map(Into::into))
                .chain(p[8..].iter().map(|x| (*x).into())),
            r.w,
        );
        let inner: [AB::Expr; 8] = from_fn(|k| {
            if k < 4 {
                r.half[k].into()
            } else {
                n.half[k - 4].into()
            }
        });
        let on = r.a * n.v;
        self.stock.poseidon2_compress_bus.lookup_key(
            b,
            Poseidon2CompressMessage {
                input: from_fn(|k| {
                    if k < 8 {
                        r.x[k].into()
                    } else {
                        n.x[k - 8].into()
                    }
                }),
                output: inner.clone(),
            },
            on.clone(),
        );
        self.stock.poseidon2_compress_bus.lookup_key(
            b,
            Poseidon2CompressMessage {
                input: from_fn(|k| match k {
                    0 => AB::Expr::from_u32(vlean_hash::tag::NODE),
                    1..8 => AB::Expr::ZERO,
                    _ => inner[k - 8].clone(),
                }),
                output: from_fn(|k| p[k].into()),
            },
            on,
        );
    }
}
