//! Link row layouts and interactions, in key order (DESIGN section 10.5).
use openvm_continuations::circuit::inner::bus::{PvsAirConsistencyBus, PvsAirConsistencyMessage};
use openvm_recursion_circuit::{
    bus::{
        Poseidon2CompressBus, Poseidon2CompressMessage, PublicValuesBus, PublicValuesBusMessage,
    },
    primitives::bus::{
        PowerCheckerBus, PowerCheckerBusMessage, RangeCheckerBus, RangeCheckerBusMessage,
    },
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
use vlean_hash::tag;
use vlean_spike::F;

#[derive(Clone, Copy, Debug)]
pub(crate) struct Buses {
    pub consistency: PvsAirConsistencyBus,
    pub pv: PublicValuesBus,
    pub range: RangeCheckerBus,
    pub power: PowerCheckerBus,
    pub compress: Poseidon2CompressBus,
    pub end: PermutationCheckBus,
    pub path: PermutationCheckBus,
    pub tree: PermutationCheckBus,
}

macro_rules! table {
    ($air:ident, $cols:ident, $pvs:expr, { $($col:ident: $ty:ty),+ $(,)? }) => {
        #[repr(C)]
        #[derive(AlignedBorrow, Default, Clone, Copy)]
        pub(crate) struct $cols<T> { $(pub $col: $ty),+ }
        #[derive(Debug)]
        pub(crate) struct $air(pub Buses);
        impl BaseAir<F> for $air {
            fn width(&self) -> usize { $cols::<u8>::width() }
        }
        impl BaseAirWithPublicValues<F> for $air {
            fn num_public_values(&self) -> usize { $pvs }
        }
        impl PartitionedBaseAir<F> for $air {}
    };
}

type D<T> = [T; 8];
type Bytes<T> = [T; 3];

table!(StatementAir, Statement, 16, {
    v: T,
    b: T,
    n_inv: T,
    imports: D<T>,
    exports: D<T>,
    s: Bytes<T>,
    n: Bytes<T>,
});

table!(ImportAir, ImportRow, 0, {
    short: T,
    long: T,
    end: T,
    i: T,
    s: T,
    d: T,
    t: Bytes<T>,
    gap: Bytes<T>,
    context: D<T>,
    acc: D<T>,
    core: D<T>,
    next_acc: D<T>,
    leaf: D<T>,
});

table!(PathAir, PathRow, 0, {
    more: T,
    last: T,
    i: T,
    r: T,
    dir: T,
    context: D<T>,
    current: D<T>,
    sibling: D<T>,
    inner: D<T>,
    out: D<T>,
});

table!(LeafAir, LeafRow, 0, {
    v: T,
    i: T,
    s: T,
    q: D<T>,
    k: D<T>,
    subject: D<T>,
});

table!(BranchAir, BranchRow, 0, {
    v: T,
    i: T,
    s: T,
    e: T,
    m: T,
    n: Bytes<T>,
    gap: Bytes<T>,
    slack: Bytes<T>,
    kl: D<T>,
    kr: D<T>,
    sl: D<T>,
    sr: D<T>,
    ki: D<T>,
    si: D<T>,
    k: D<T>,
    subject: D<T>,
});

fn unpack<E: PrimeCharacteristicRing>(bytes: Bytes<E>) -> E {
    let [lo, mid, hi] = bytes;
    lo + mid * E::from_u32(256) + hi * E::from_u32(65536)
}
pub(crate) fn header<E: PrimeCharacteristicRing>(tag: u32, s: E) -> D<E> {
    let mut h = from_fn(|_| E::ZERO);
    h[0] = E::from_u32(tag);
    h[1] = s;
    h
}
fn message<E, const N: usize>(fields: [E; N], a: D<E>, b: D<E>) -> impl Iterator<Item = E> {
    fields.into_iter().chain(a).chain(b)
}
impl Buses {
    fn byte<AB: InteractionBuilder>(&self, b: &mut AB, value: AB::Expr, on: impl Into<AB::Expr>) {
        self.range.lookup_key(
            b,
            RangeCheckerBusMessage {
                value,
                max_bits: AB::Expr::from_u32(8),
            },
            on,
        );
    }
    fn hash<AB: InteractionBuilder>(
        &self,
        b: &mut AB,
        x: D<AB::Expr>,
        y: D<AB::Expr>,
        output: D<AB::Expr>,
        on: impl Into<AB::Expr>,
    ) {
        self.compress.lookup_key(
            b,
            Poseidon2CompressMessage {
                input: from_fn(|i| {
                    if i < 8 {
                        x[i].clone()
                    } else {
                        y[i - 8].clone()
                    }
                }),
                output,
            },
            on,
        );
    }
}
impl<AB: InteractionBuilder<F = F> + AirBuilderWithPublicValues> Air<AB> for StatementAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &Statement<AB::Var> = (*row).borrow();
        let next = main.row_slice(1).unwrap();
        let next: &Statement<AB::Var> = (*next).borrow();
        let sub: D<AB::Expr> = from_fn(|j| b.public_values()[j].into());
        let ctx: D<AB::Expr> = from_fn(|j| b.public_values()[8 + j].into());
        b.assert_bool(a.v);
        b.when_first_row().assert_one(a.v);
        b.when_transition().assert_zero(next.v);
        self.0.consistency.lookup_key(
            b,
            AB::Expr::ZERO,
            PvsAirConsistencyMessage {
                deferral_flag: AB::Expr::ZERO,
                has_verifier_pvs: AB::Expr::ZERO,
            },
            a.v,
        );
        for (id, limbs) in [
            (vlean_circuit::IMPORTS_AIR, a.imports),
            (vlean_circuit::EXPORTS_AIR, a.exports),
        ] {
            for (j, value) in limbs.into_iter().enumerate() {
                self.0.pv.receive(
                    b,
                    AB::Expr::ZERO,
                    PublicValuesBusMessage {
                        air_idx: AB::Expr::from_usize(id),
                        pv_idx: AB::Expr::from_usize(j),
                        value: value.into(),
                    },
                    a.v,
                );
            }
        }
        for x in a.s.into_iter().chain(a.n) {
            self.0.byte(b, x.into(), a.v);
        }
        let s = unpack(a.s.map(Into::into));
        let n: AB::Expr = unpack(a.n.map(Into::into));
        b.assert_bool(a.b);
        b.when(a.b).assert_one(a.v);
        b.when(a.v).assert_eq(n.clone() * a.n_inv, a.b);
        let empty = a.v - a.b;
        b.when(empty.clone()).assert_zero(n.clone());
        let empty_k = vlean_hash::export_empty();
        let empty_s = vlean_hash::empty();
        for j in 0..8 {
            b.when(empty.clone()).assert_eq(a.exports[j], empty_k[j]);
            b.when(empty.clone()).assert_eq(sub[j].clone(), empty_s[j]);
        }
        self.0
            .end
            .send(b, message([s.clone()], ctx, a.imports.map(Into::into)), a.v);
        self.0.tree.send(
            b,
            message([AB::Expr::ZERO, n, s], a.exports.map(Into::into), sub),
            a.b,
        );
    }
}
impl<AB: InteractionBuilder<F = F>> Air<AB> for ImportAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &ImportRow<AB::Var> = (*row).borrow();
        let next = main.row_slice(1).unwrap();
        let z: &ImportRow<AB::Var> = (*next).borrow();
        for f in [a.short, a.long, a.end] {
            b.assert_bool(f);
        }
        let item = a.short + a.long;
        let live = item.clone() + a.end;
        b.assert_bool(live.clone());
        b.when_first_row().when(live.clone()).assert_zero(a.i);
        b.when_transition()
            .assert_eq(z.short + z.long + z.end, item.clone());
        b.when_last_row().assert_zero(item.clone());
        b.when_transition()
            .when(item.clone())
            .assert_eq(z.i, a.i + AB::Expr::ONE);
        b.when_transition().when(item.clone()).assert_eq(z.s, a.s);
        for j in 0..8 {
            b.when_first_row().when(live.clone()).assert_zero(a.acc[j]);
            b.when_transition()
                .when(item.clone())
                .assert_eq(z.acc[j], a.next_acc[j]);
            b.when_transition()
                .when(item.clone())
                .assert_eq(z.context[j], a.context[j]);
            b.when(a.short).assert_eq(a.leaf[j], a.context[j]);
        }
        let t: AB::Expr = unpack(a.t.map(Into::into));
        b.when(item.clone()).assert_eq(
            a.s,
            t.clone() + AB::Expr::ONE + unpack::<AB::Expr>(a.gap.map(Into::into)),
        );
        for x in a.t.into_iter().chain(a.gap) {
            self.0.byte(b, x.into(), item.clone());
        }
        self.0.hash(
            b,
            a.acc.map(Into::into),
            a.core.map(Into::into),
            a.next_acc.map(Into::into),
            item.clone(),
        );
        self.0.hash(
            b,
            header(tag::LEAF, t),
            a.core.map(Into::into),
            a.leaf.map(Into::into),
            item,
        );
        b.when(a.short).assert_zero(a.d);
        self.0.byte(b, a.d - AB::Expr::ONE, a.long);
        self.0
            .path
            .send(b, message([a.i, a.d], a.leaf, a.context), a.long);
        self.0
            .end
            .receive(b, message([a.s], a.context, a.acc), a.end);
    }
}
impl<AB: InteractionBuilder<F = F>> Air<AB> for PathAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &PathRow<AB::Var> = (*row).borrow();
        let live = a.more + a.last;
        b.assert_bool(a.more);
        b.assert_bool(a.last);
        b.assert_bool(live.clone());
        b.when(live.clone()).assert_bool(a.dir);
        b.when(a.last).assert_one(a.r);
        self.0.byte(b, a.r - AB::Expr::TWO, a.more);
        self.0
            .path
            .receive(b, message([a.i, a.r], a.current, a.context), live.clone());
        self.0.path.send(
            b,
            message(
                [a.i.into(), a.r - AB::Expr::ONE],
                a.out.map(Into::into),
                a.context.map(Into::into),
            ),
            a.more,
        );
        let left: D<AB::Expr> = from_fn(|j| a.current[j] + a.dir * (a.sibling[j] - a.current[j]));
        let right = from_fn(|j| a.current[j] + a.sibling[j] - left[j].clone());
        self.0
            .hash(b, left, right, a.inner.map(Into::into), live.clone());
        self.0.hash(
            b,
            header(tag::NODE, AB::Expr::ZERO),
            a.inner.map(Into::into),
            a.out.map(Into::into),
            live,
        );
        for j in 0..8 {
            b.when(a.last).assert_eq(a.out[j], a.context[j]);
        }
    }
}
impl<AB: InteractionBuilder<F = F>> Air<AB> for LeafAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &LeafRow<AB::Var> = (*row).borrow();
        b.assert_bool(a.v);
        self.0.hash(
            b,
            header(tag::CORE, AB::Expr::ZERO),
            a.q.map(Into::into),
            a.k.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            header(tag::LEAF, a.s.into()),
            a.k.map(Into::into),
            a.subject.map(Into::into),
            a.v,
        );
        self.0.tree.receive(
            b,
            message(
                [a.i.into(), AB::Expr::ONE, a.s.into()],
                a.k.map(Into::into),
                a.subject.map(Into::into),
            ),
            a.v,
        );
    }
}
impl<AB: InteractionBuilder<F = F>> Air<AB> for BranchAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &BranchRow<AB::Var> = (*row).borrow();
        b.assert_bool(a.v);
        for x in a.n.into_iter().chain(a.gap).chain(a.slack) {
            self.0.byte(b, x.into(), a.v);
        }
        let n: AB::Expr = unpack(a.n.map(Into::into));
        b.when(a.v).assert_eq(
            unpack::<AB::Expr>(a.gap.map(Into::into)),
            n.clone() - a.m - AB::Expr::ONE,
        );
        b.when(a.v).assert_eq(
            unpack::<AB::Expr>(a.slack.map(Into::into)),
            a.m + a.m - n.clone(),
        );
        self.0.byte(b, AB::Expr::from_u32(23) - a.e, a.v);
        self.0
            .power
            .lookup_key(b, PowerCheckerBusMessage { log: a.e, exp: a.m }, a.v);
        self.0.tree.receive(
            b,
            message(
                [a.i.into(), n.clone(), a.s.into()],
                a.k.map(Into::into),
                a.subject.map(Into::into),
            ),
            a.v,
        );
        self.0
            .tree
            .send(b, message([a.i, a.m, a.s], a.kl, a.sl), a.v);
        self.0.tree.send(
            b,
            message(
                [a.i + a.m, n - a.m, a.s.into()],
                a.kr.map(Into::into),
                a.sr.map(Into::into),
            ),
            a.v,
        );
        for (l, r, h, out, tag) in [
            (a.kl, a.kr, a.ki, a.k, tag::EXPORT_NODE),
            (a.sl, a.sr, a.si, a.subject, tag::NODE),
        ] {
            self.0.hash(
                b,
                l.map(Into::into),
                r.map(Into::into),
                h.map(Into::into),
                a.v,
            );
            self.0.hash(
                b,
                header(tag, AB::Expr::ZERO),
                h.map(Into::into),
                out.map(Into::into),
                a.v,
            );
        }
    }
}
