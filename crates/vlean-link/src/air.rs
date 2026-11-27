//! Link row layouts and interactions, in key order (DESIGN section 10.6).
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
    pub double: PermutationCheckBus,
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
    n: Bytes<T>,
    append: T,
    depth: T,
    imports: D<T>,
    exports: D<T>,
    subtree: D<T>,
    anchor: D<T>,
    inner: D<T>,
    replacement: D<T>,
});

table!(ImportAir, ImportRow, 0, {
    item: T,
    end: T,
    total: T,
    i: T,
    d: T,
    context: D<T>,
    acc: D<T>,
    core: D<T>,
    next_acc: D<T>,
    leaf: D<T>,
    first: T,
});

table!(PathAir, PathRow, 0, {
    step: T,
    done: T,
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
    address: D<T>,
    info: D<T>,
    axioms: D<T>,
    first: D<T>,
    second: D<T>,
    k: D<T>,
    subject: D<T>,
});

table!(BranchAir, BranchRow, 0, {
    v: T,
    i: T,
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

table!(DoubleAir, DoubleRow, 0, {
    step: T, done: T, r: T, dir: T,
    before: D<T>, after: D<T>, a: D<T>, b: D<T>, sibling: D<T>,
    m0: D<T>, m1: D<T>, o0: D<T>, o1: D<T>,
});

fn double_message<T>(r: T, a: D<T>, b: D<T>, t: D<T>, s: D<T>) -> impl Iterator<Item = T> {
    [r].into_iter().chain(a).chain(b).chain(t).chain(s)
}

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
pub(crate) fn hash_start<E: PrimeCharacteristicRing>(tag: u32) -> D<E> {
    vlean_hash::to_u32s(&vlean_hash::hash_tagged(tag, &[], &[]).unwrap()).map(E::from_u32)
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
                output: from_fn(|i| output[i].clone() - x[i].clone()),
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
        let before: D<AB::Expr> = from_fn(|j| b.public_values()[j].into());
        let after: D<AB::Expr> = from_fn(|j| b.public_values()[8 + j].into());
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
        for x in a.n {
            self.0.byte(b, x.into(), a.v);
        }
        let n: AB::Expr = unpack(a.n.map(Into::into));
        b.assert_bool(a.b);
        b.when(a.b).assert_one(a.v);
        b.when(a.v).assert_eq(n.clone() * a.n_inv, a.b);
        let empty = a.v - a.b;
        b.when(empty.clone()).assert_zero(n.clone());
        b.when(empty.clone()).assert_zero(a.n_inv);
        let empty_k = vlean_hash::export_empty();
        let empty_s = vlean_hash::empty();
        for j in 0..8 {
            b.when(empty.clone()).assert_eq(a.exports[j], empty_k[j]);
            b.when(empty.clone()).assert_eq(a.subtree[j], empty_s[j]);
        }
        self.0.end.send(
            b,
            message([], before.clone(), a.imports.map(Into::into)),
            a.v,
        );
        self.0.tree.send(
            b,
            message(
                [AB::Expr::ZERO, n],
                a.exports.map(Into::into),
                a.subtree.map(Into::into),
            ),
            a.b,
        );
        b.assert_bool(a.append);
        b.when(a.append).assert_one(a.v);
        self.0.hash(
            b,
            hash_start(tag::NODE),
            a.anchor.map(Into::into),
            a.inner.map(Into::into),
            a.append,
        );
        self.0.hash(
            b,
            a.inner.map(Into::into),
            a.subtree.map(Into::into),
            a.replacement.map(Into::into),
            a.append,
        );
        for j in 0..8 {
            b.when(a.v - a.append).assert_zero(a.inner[j]);
            b.when(a.v - a.append)
                .assert_eq(a.replacement[j], a.subtree[j]);
        }
        self.0.double.send(
            b,
            double_message(
                a.depth.into(),
                a.anchor.map(Into::into),
                a.replacement.map(Into::into),
                before,
                after,
            ),
            a.v,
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
        for f in [a.item, a.end] {
            b.assert_bool(f);
        }
        let item: AB::Expr = a.item.into();
        let live = item.clone() + a.end;
        b.assert_bool(live.clone());
        b.when_first_row().when(live.clone()).assert_zero(a.i);
        b.when_transition().assert_eq(z.item + z.end, item.clone());
        b.when_last_row().assert_zero(item.clone());
        b.when_transition()
            .when(item.clone())
            .assert_eq(z.i, a.i + AB::Expr::ONE);
        b.when(a.end).assert_eq(a.i, a.total);
        b.when_transition()
            .when(item.clone())
            .assert_eq(z.total, a.total);
        b.when_first_row().assert_one(a.first);
        b.when_transition().assert_zero(z.first);
        self.0.hash(
            b,
            from_fn(|_| AB::Expr::ZERO),
            header(tag::IMPORTS, a.total.into()),
            a.acc.map(Into::into),
            a.first,
        );
        for j in 0..8 {
            b.when_transition()
                .when(item.clone())
                .assert_eq(z.acc[j], a.next_acc[j]);
            b.when_transition()
                .when(item.clone())
                .assert_eq(z.context[j], a.context[j]);
            for x in [a.core[j], a.next_acc[j], a.leaf[j]] {
                b.when(a.end).assert_zero(x);
            }
        }
        b.when(a.end).assert_zero(a.d);
        self.0.hash(
            b,
            a.acc.map(Into::into),
            a.core.map(Into::into),
            a.next_acc.map(Into::into),
            item.clone(),
        );
        self.0.hash(
            b,
            hash_start(tag::LEAF),
            a.core.map(Into::into),
            a.leaf.map(Into::into),
            item,
        );
        self.0
            .path
            .send(b, message([a.i, a.d], a.leaf, a.context), a.item);
        self.0.end.receive(b, message([], a.context, a.acc), a.end);
    }
}
impl<AB: InteractionBuilder<F = F>> Air<AB> for PathAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &PathRow<AB::Var> = (*row).borrow();
        let live = a.step + a.done;
        b.assert_bool(a.step);
        b.assert_bool(a.done);
        b.assert_bool(live.clone());
        self.0
            .path
            .receive(b, message([a.i, a.r], a.current, a.context), live);
        self.0.byte(b, a.r - AB::Expr::ONE, a.step);
        b.when(a.step).assert_bool(a.dir);
        b.when(a.done).assert_zero(a.dir);
        b.when(a.done).assert_zero(a.r);
        for j in 0..8 {
            b.when(a.done).assert_eq(a.current[j], a.context[j]);
            for x in [a.sibling[j], a.inner[j], a.out[j]] {
                b.when(a.done).assert_zero(x);
            }
        }
        self.0
            .path_node(b, a.step, a.dir, a.sibling, a.current, a.inner, a.out);
        self.0.path.send(
            b,
            message(
                [a.i.into(), a.r - AB::Expr::ONE],
                a.out.map(Into::into),
                a.context.map(Into::into),
            ),
            a.step,
        );
    }
}

impl Buses {
    #[allow(clippy::too_many_arguments)]
    fn path_node<AB: InteractionBuilder>(
        &self,
        b: &mut AB,
        step: AB::Var,
        dir: AB::Var,
        sibling: D<AB::Var>,
        current: D<AB::Var>,
        inner: D<AB::Var>,
        out: D<AB::Var>,
    ) {
        let left: D<AB::Expr> = from_fn(|j| current[j] + dir * (sibling[j] - current[j]));
        let right = from_fn(|j| current[j] + sibling[j] - left[j].clone());
        self.hash(b, hash_start(tag::NODE), left, inner.map(Into::into), step);
        self.hash(b, inner.map(Into::into), right, out.map(Into::into), step);
    }
}
impl<AB: InteractionBuilder<F = F>> Air<AB> for DoubleAir {
    fn eval(&self, b: &mut AB) {
        let main = b.main();
        let row = main.row_slice(0).unwrap();
        let a: &DoubleRow<AB::Var> = (*row).borrow();
        let live = a.step + a.done;
        b.assert_bool(a.step);
        b.assert_bool(a.done);
        b.assert_bool(live.clone());
        self.0
            .double
            .receive(b, double_message(a.r, a.a, a.b, a.before, a.after), live);
        self.0.byte(b, a.r - AB::Expr::ONE, a.step);
        b.when(a.step).assert_bool(a.dir);
        b.when(a.done).assert_zero(a.dir);
        b.when(a.done).assert_zero(a.r);
        for j in 0..8 {
            b.when(a.done).assert_eq(a.a[j], a.before[j]);
            b.when(a.done).assert_eq(a.b[j], a.after[j]);
            for x in [a.sibling[j], a.m0[j], a.m1[j], a.o0[j], a.o1[j]] {
                b.when(a.done).assert_zero(x);
            }
        }
        self.0
            .path_node(b, a.step, a.dir, a.sibling, a.a, a.m0, a.o0);
        self.0
            .path_node(b, a.step, a.dir, a.sibling, a.b, a.m1, a.o1);
        self.0.double.send(
            b,
            double_message(
                a.r - AB::Expr::ONE,
                a.o0.map(Into::into),
                a.o1.map(Into::into),
                a.before.map(Into::into),
                a.after.map(Into::into),
            ),
            a.step,
        );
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
            hash_start(tag::CORE),
            a.address.map(Into::into),
            a.first.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            a.first.map(Into::into),
            a.info.map(Into::into),
            a.second.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            a.second.map(Into::into),
            a.axioms.map(Into::into),
            a.k.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            hash_start(tag::LEAF),
            a.k.map(Into::into),
            a.subject.map(Into::into),
            a.v,
        );
        self.0.tree.receive(
            b,
            message(
                [a.i.into(), AB::Expr::ONE],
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
                [a.i.into(), n.clone()],
                a.k.map(Into::into),
                a.subject.map(Into::into),
            ),
            a.v,
        );
        self.0.tree.send(b, message([a.i, a.m], a.kl, a.sl), a.v);
        self.0.tree.send(
            b,
            message(
                [a.i + a.m, n - a.m],
                a.kr.map(Into::into),
                a.sr.map(Into::into),
            ),
            a.v,
        );
        self.0.hash(
            b,
            hash_start(tag::EXPORT_NODE),
            a.kl.map(Into::into),
            a.ki.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            a.ki.map(Into::into),
            a.kr.map(Into::into),
            a.k.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            hash_start(tag::NODE),
            a.sl.map(Into::into),
            a.si.map(Into::into),
            a.v,
        );
        self.0.hash(
            b,
            a.si.map(Into::into),
            a.sr.map(Into::into),
            a.subject.map(Into::into),
            a.v,
        );
    }
}
