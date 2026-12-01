use std::{array::from_fn, borrow::Borrow, sync::Arc};

use openvm_poseidon2_air::Poseidon2SubAir;
use openvm_recursion_circuit::transcript::poseidon2::Poseidon2Air;
use openvm_recursion_circuit_derive::AlignedBorrow;
use openvm_stark_backend::{
    interaction::{BusIndex, InteractionBuilder, LookupBus},
    BaseAirWithPublicValues, PartitionedBaseAir,
};
use p3_air::{Air, AirBuilder, AirBuilderWithPublicValues, BaseAir};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::Matrix;

use super::{bus, kind, N_EXPR_AIRS, TAG_LEAF, TAG_NODE};

pub const DIGEST: usize = 8;

pub type KernelPoseidon2Air<F> = Poseidon2Air<F, 1>;

pub fn kernel_poseidon2_air<F: Field>(subair: Arc<Poseidon2SubAir<F, 1>>) -> KernelPoseidon2Air<F> {
    use openvm_recursion_circuit::bus::{Poseidon2CompressBus, Poseidon2PermuteBus};
    Poseidon2Air {
        subair,
        poseidon2_permute_bus: Poseidon2PermuteBus::new(bus::P2_PERMUTE),
        poseidon2_compress_bus: Poseidon2CompressBus::new(bus::P2_COMPRESS),
    }
}

fn lookup<AB: InteractionBuilder>(
    builder: &mut AB,
    bus: BusIndex,
    msg: impl IntoIterator<Item = AB::Expr>,
    enabled: impl Into<AB::Expr>,
) {
    LookupBus::new(bus).lookup_key(builder, msg, enabled);
}

fn provide<AB: InteractionBuilder>(
    builder: &mut AB,
    bus: BusIndex,
    msg: impl IntoIterator<Item = AB::Expr>,
    mult: impl Into<AB::Expr>,
) {
    LookupBus::new(bus).add_key_with_lookups(builder, msg, mult);
}

fn range<AB: InteractionBuilder>(
    builder: &mut AB,
    value: impl Into<AB::Expr>,
    enabled: impl Into<AB::Expr>,
) {
    lookup(builder, bus::RANGE, [value.into()], enabled);
}

fn c<AB: AirBuilder>(x: u32) -> AB::Expr {
    AB::Expr::from_u32(x)
}

fn mult_only_if_valid<AB: AirBuilder>(builder: &mut AB, valid: AB::Var, mult: AB::Var) {
    builder.assert_zero((AB::Expr::ONE - valid.into()) * mult.into());
}

fn eval_seq<AB: InteractionBuilder>(
    builder: &mut AB,
    valid: AB::Var,
    has_next: AB::Var,
    seq: AB::Var,
    next_valid: AB::Var,
    next_seq: AB::Var,
) {
    builder.assert_bool(valid);
    builder.assert_bool(has_next);
    builder
        .when_transition()
        .assert_bool(valid.into() - next_valid.into());
    builder.when_transition().assert_eq(has_next, next_valid);
    builder.when_last_row().assert_zero(has_next);
    range(builder, seq, valid);
    range(
        builder,
        next_seq.into() - seq.into() - AB::Expr::ONE,
        has_next,
    );
}

macro_rules! air_traits {
    ($air:ty, $cols:ident, $npv:expr) => {
        impl<F> BaseAir<F> for $air {
            fn width(&self) -> usize {
                $cols::<u8>::width()
            }
        }
        impl<F> BaseAirWithPublicValues<F> for $air {
            fn num_public_values(&self) -> usize {
                $npv
            }
        }
        impl<F> PartitionedBaseAir<F> for $air {}
    };
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct RangeCols<T> {
    pub value: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct RangeAir {
    pub bus: BusIndex,
    pub bits: usize,
}
air_traits!(RangeAir, RangeCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for RangeAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let local: &RangeCols<AB::Var> = (*local).borrow();
        let next: &RangeCols<AB::Var> = (*next).borrow();
        builder.when_first_row().assert_zero(local.value);
        builder
            .when_transition()
            .assert_eq(next.value, local.value.into() + AB::Expr::ONE);
        builder
            .when_last_row()
            .assert_eq(local.value, c::<AB>((1u32 << self.bits) - 1));
        provide(builder, self.bus, [local.value.into()], local.mult);
    }
}

fn eval_chain<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues>(
    builder: &mut AB,
    valid: AB::Var,
    prev: &[AB::Var; DIGEST],
    acc: &[AB::Var; DIGEST],
    next_prev: &[AB::Var; DIGEST],
    core: [AB::Expr; DIGEST],
) {
    let pvs: [AB::Expr; DIGEST] = from_fn(|j| builder.public_values()[j].into());
    for j in 0..DIGEST {
        builder.when_first_row().assert_zero(prev[j]);
        builder.when_transition().assert_eq(next_prev[j], acc[j]);
        builder
            .when(AB::Expr::ONE - valid.into())
            .assert_eq(acc[j], prev[j]);
        builder.when_last_row().assert_eq(acc[j], pvs[j].clone());
    }
    let msg = prev
        .iter()
        .map(|&v| v.into())
        .chain(core)
        .chain(acc.iter().zip(prev).map(|(&out, &left)| out - left));
    lookup(builder, bus::P2_COMPRESS, msg, valid);
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ImportCols<T> {
    pub valid: T,
    pub slot: T,
    pub value: T,
    pub core: [T; DIGEST],
    pub prev: [T; DIGEST],
    pub acc: [T; DIGEST],
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct ImportAir;
air_traits!(ImportAir, ImportCols, DIGEST);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for ImportAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let local: &ImportCols<AB::Var> = (*local).borrow();
        let next: &ImportCols<AB::Var> = (*next).borrow();
        builder.assert_bool(local.valid);
        builder
            .when(local.valid)
            .assert_eq(local.core[0], local.slot);
        builder
            .when(local.valid)
            .assert_eq(local.core[1], local.value);
        eval_chain(
            builder,
            local.valid,
            &local.prev,
            &local.acc,
            &next.prev,
            local.core.map(Into::into),
        );
        mult_only_if_valid(builder, local.valid, local.mult);
        provide(
            builder,
            bus::CONST,
            [local.slot.into(), local.value.into(), AB::Expr::ZERO],
            local.mult,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ExportCols<T> {
    pub valid: T,
    pub e: T,
    pub out: T,
    pub rank: T,
    pub prev: [T; DIGEST],
    pub acc: [T; DIGEST],
}

#[derive(Clone, Copy, Debug)]
pub struct ExportAir;
air_traits!(ExportAir, ExportCols, DIGEST);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for ExportAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let local: &ExportCols<AB::Var> = (*local).borrow();
        let next: &ExportCols<AB::Var> = (*next).borrow();
        builder.assert_bool(local.valid);
        lookup(
            builder,
            bus::RED,
            [local.e.into(), local.out.into(), local.rank.into()],
            local.valid,
        );
        let core = from_fn(|j| match j {
            0 => local.e.into(),
            1 => local.out.into(),
            _ => AB::Expr::ZERO,
        });
        eval_chain(
            builder,
            local.valid,
            &local.prev,
            &local.acc,
            &next.prev,
            core,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ExprLeafCols<T> {
    pub valid: T,
    pub has_next: T,
    pub seq: T,
    pub is_bvar: T,
    pub f1: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct ExprLeafAir;
air_traits!(ExprLeafAir, ExprLeafCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for ExprLeafAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let local: &ExprLeafCols<AB::Var> = (*local).borrow();
        let next: &ExprLeafCols<AB::Var> = (*next).borrow();
        eval_seq(
            builder,
            local.valid,
            local.has_next,
            local.seq,
            next.valid,
            next.seq,
        );
        builder.assert_bool(local.is_bvar);
        range(builder, local.f1, local.valid * local.is_bvar);
        mult_only_if_valid(builder, local.valid, local.mult);

        let id = local.seq.into() * c::<AB>(N_EXPR_AIRS) + c::<AB>(TAG_LEAF);
        let is_bvar: AB::Expr = local.is_bvar.into();
        let kind = is_bvar.clone() * c::<AB>(kind::BVAR)
            + (AB::Expr::ONE - is_bvar.clone()) * c::<AB>(kind::CONST);
        let lbr = is_bvar * (local.f1.into() + AB::Expr::ONE);
        provide(
            builder,
            bus::EXPR,
            [id, kind, local.f1.into(), AB::Expr::ZERO, lbr],
            local.mult,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct ExprNodeCols<T> {
    pub valid: T,
    pub has_next: T,
    pub seq: T,
    pub is_lam: T,
    pub f1: T,
    pub f2: T,
    pub k1: T,
    pub x1: T,
    pub y1: T,
    pub l1: T,
    pub k2: T,
    pub x2: T,
    pub y2: T,
    pub l2: T,
    pub nz2: T,
    pub inv2: T,
    pub lb2: T,
    pub sel: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct ExprNodeAir;
air_traits!(ExprNodeAir, ExprNodeCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for ExprNodeAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let (local, next) = (main.row_slice(0).unwrap(), main.row_slice(1).unwrap());
        let l: &ExprNodeCols<AB::Var> = (*local).borrow();
        let n: &ExprNodeCols<AB::Var> = (*next).borrow();
        eval_seq(builder, l.valid, l.has_next, l.seq, n.valid, n.seq);
        builder.assert_bool(l.is_lam);
        builder.assert_bool(l.nz2);
        builder.assert_bool(l.sel);
        mult_only_if_valid(builder, l.valid, l.mult);

        let id = l.seq.into() * c::<AB>(N_EXPR_AIRS) + c::<AB>(TAG_NODE);
        range(builder, id.clone() - l.f1.into() - AB::Expr::ONE, l.valid);
        range(builder, id.clone() - l.f2.into() - AB::Expr::ONE, l.valid);
        lookup(
            builder,
            bus::EXPR,
            [l.f1, l.k1, l.x1, l.y1, l.l1].map(Into::into),
            l.valid,
        );
        lookup(
            builder,
            bus::EXPR,
            [l.f2, l.k2, l.x2, l.y2, l.l2].map(Into::into),
            l.valid,
        );

        builder.assert_zero((AB::Expr::ONE - l.nz2.into()) * l.l2.into());
        builder.assert_zero(l.nz2.into() * (l.l2.into() * l.inv2.into() - AB::Expr::ONE));
        builder.assert_eq(l.lb2, l.l2.into() - l.is_lam.into() * l.nz2.into());
        let sel: AB::Expr = l.sel.into();
        let diff = sel.clone() * (l.l1.into() - l.lb2.into())
            + (AB::Expr::ONE - sel.clone()) * (l.lb2.into() - l.l1.into());
        range(builder, diff, l.valid);
        let lbr = sel.clone() * l.l1.into() + (AB::Expr::ONE - sel) * l.lb2.into();

        let kind = c::<AB>(kind::APP) + l.is_lam.into() * c::<AB>(kind::LAM - kind::APP);
        provide(
            builder,
            bus::EXPR,
            [id, kind, l.f1.into(), l.f2.into(), lbr],
            l.mult,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct InstCols<T> {
    pub valid: T,
    pub s_skip: T,
    pub s_var: T,
    pub s_app: T,
    pub s_lam: T,
    pub e: T,
    pub x: T,
    pub k: T,
    pub out: T,
    pub ke: T,
    pub c1: T,
    pub c2: T,
    pub le: T,
    pub r1: T,
    pub r2: T,
    pub lo: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct InstAir;
air_traits!(InstAir, InstCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for InstAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let l: &InstCols<AB::Var> = (*local).borrow();
        for s in [l.valid, l.s_skip, l.s_var, l.s_app, l.s_lam] {
            builder.assert_bool(s);
        }
        builder.assert_eq(
            l.valid,
            l.s_skip.into() + l.s_var.into() + l.s_app.into() + l.s_lam.into(),
        );
        mult_only_if_valid(builder, l.valid, l.mult);

        lookup(
            builder,
            bus::EXPR,
            [l.e, l.ke, l.c1, l.c2, l.le].map(Into::into),
            l.valid,
        );
        range(builder, l.k, l.valid);

        builder.when(l.s_skip).assert_eq(l.out, l.e);
        range(builder, l.k.into() - l.le.into(), l.s_skip);
        builder.when(l.s_var).assert_eq(l.ke, c::<AB>(kind::BVAR));
        builder.when(l.s_var).assert_eq(l.c1, l.k);
        builder.when(l.s_var).assert_eq(l.out, l.x);
        builder.when(l.s_app).assert_eq(l.ke, c::<AB>(kind::APP));
        builder.when(l.s_lam).assert_eq(l.ke, c::<AB>(kind::LAM));
        let bin = l.s_app.into() + l.s_lam.into();
        lookup(
            builder,
            bus::INST,
            [l.c1, l.x, l.k, l.r1].map(Into::into),
            bin.clone(),
        );
        lookup(
            builder,
            bus::INST,
            [
                l.c2.into(),
                l.x.into(),
                l.k.into() + l.s_lam.into(),
                l.r2.into(),
            ],
            bin.clone(),
        );
        lookup(
            builder,
            bus::EXPR,
            [l.out, l.ke, l.r1, l.r2, l.lo].map(Into::into),
            bin,
        );

        provide(
            builder,
            bus::INST,
            [l.e, l.x, l.k, l.out].map(Into::into),
            l.mult,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct RedBetaCols<T> {
    pub valid: T,
    pub e: T,
    pub f: T,
    pub a: T,
    pub ta: T,
    pub b: T,
    pub out: T,
    pub rank: T,
    pub ka: T,
    pub a1: T,
    pub a2: T,
    pub lf: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct RedBetaAir;
air_traits!(RedBetaAir, RedBetaCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for RedBetaAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let l: &RedBetaCols<AB::Var> = (*local).borrow();
        builder.assert_bool(l.valid);
        mult_only_if_valid(builder, l.valid, l.mult);
        lookup(
            builder,
            bus::EXPR,
            [
                l.e.into(),
                c::<AB>(kind::APP),
                l.f.into(),
                l.a.into(),
                AB::Expr::ZERO,
            ],
            l.valid,
        );
        lookup(
            builder,
            bus::EXPR,
            [
                l.f.into(),
                c::<AB>(kind::LAM),
                l.ta.into(),
                l.b.into(),
                l.lf.into(),
            ],
            l.valid,
        );
        lookup(
            builder,
            bus::EXPR,
            [
                l.a.into(),
                l.ka.into(),
                l.a1.into(),
                l.a2.into(),
                AB::Expr::ZERO,
            ],
            l.valid,
        );
        lookup(
            builder,
            bus::INST,
            [l.b.into(), l.a.into(), AB::Expr::ZERO, l.out.into()],
            l.valid,
        );
        range(builder, l.rank.into() - AB::Expr::ONE, l.valid);
        provide(
            builder,
            bus::RED,
            [l.e, l.out, l.rank].map(Into::into),
            l.mult,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct RedStepCols<T> {
    pub valid: T,
    pub s_trans: T,
    pub s_head: T,
    pub s_delta: T,
    pub e: T,
    pub out: T,
    pub rank: T,
    pub w1: T,
    pub w2: T,
    pub w3: T,
    pub q1: T,
    pub q2: T,
    pub lo: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct RedStepAir {
    pub check_ranks: bool,
    pub check_rank_width: bool,
}
air_traits!(RedStepAir, RedStepCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for RedStepAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let l: &RedStepCols<AB::Var> = (*local).borrow();
        for s in [l.valid, l.s_trans, l.s_head, l.s_delta] {
            builder.assert_bool(s);
        }
        builder.assert_eq(
            l.valid,
            l.s_trans.into() + l.s_head.into() + l.s_delta.into(),
        );
        mult_only_if_valid(builder, l.valid, l.mult);
        let (st, sh, sd): (AB::Expr, AB::Expr, AB::Expr) =
            (l.s_trans.into(), l.s_head.into(), l.s_delta.into());

        lookup(
            builder,
            bus::RED,
            [
                st.clone() * l.e.into() + sh.clone() * l.w1.into(),
                st.clone() * l.w1.into() + sh.clone() * l.w3.into(),
                l.q1.into(),
            ],
            st.clone() + sh.clone(),
        );
        lookup(
            builder,
            bus::RED,
            [l.w1, l.out, l.q2].map(Into::into),
            st.clone(),
        );
        lookup(
            builder,
            bus::EXPR,
            [
                l.e.into(),
                sh.clone() * c::<AB>(kind::APP) + sd.clone() * c::<AB>(kind::CONST),
                l.w1.into(),
                sh.clone() * l.w2.into(),
                AB::Expr::ZERO,
            ],
            sh.clone() + sd.clone(),
        );
        lookup(
            builder,
            bus::EXPR,
            [
                l.out.into(),
                c::<AB>(kind::APP),
                l.w3.into(),
                l.w2.into(),
                l.lo.into(),
            ],
            sh,
        );
        lookup(builder, bus::CONST, [l.w1, l.out, l.q1].map(Into::into), sd);
        if self.check_ranks {
            range(
                builder,
                l.rank.into() - l.q1.into() - AB::Expr::ONE,
                l.valid,
            );
            range(builder, l.rank.into() - l.q2.into() - AB::Expr::ONE, st);
        }
        if self.check_rank_width {
            range(builder, l.rank, l.valid);
        }
        provide(
            builder,
            bus::RED,
            [l.e, l.out, l.rank].map(Into::into),
            l.mult,
        );
    }
}

#[repr(C)]
#[derive(AlignedBorrow, Clone, Copy, Debug, Default)]
pub struct PadCols<T> {
    pub a: T,
    pub b: T,
    pub c: T,
    pub mult: T,
}

#[derive(Clone, Copy, Debug)]
pub struct PadAir {
    pub idx: u32,
}
air_traits!(PadAir, PadCols, 0);

impl<AB: AirBuilder + InteractionBuilder + AirBuilderWithPublicValues> Air<AB> for PadAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.row_slice(0).unwrap();
        let l: &PadCols<AB::Var> = (*local).borrow();
        builder.assert_eq(l.a.into() * l.b.into(), l.c);
        provide(builder, bus::PAD, [c::<AB>(self.idx), l.a.into()], l.mult);
        lookup(
            builder,
            bus::PAD,
            [c::<AB>(self.idx), l.c.into()],
            AB::Expr::ONE,
        );
    }
}
