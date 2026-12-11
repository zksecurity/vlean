//! Search for apartness and row selection, after
//! `fv/Proof/Families/NestedPublicApartCertificate.lean` and `NestedPublicRowCertificate.lean`.

use super::core::{infer, level_shape, Fuel};
use crate::classes::{self, BlockShape, TargetMajor};
use crate::context::Context;
use crate::expr::{self, Expr};
use crate::judgment::apart::{
    ApartArgsAt, ApartAt, ApartHeadData, ApartHeadsAt, ApartInert, ApartPairAt, DirectApart,
};
use crate::judgment::norm::{ends_in_sort, non_proof_head, Typed};
use crate::judgment::select::{
    abs_of, key_match, param_pair_lit, Abs, KeyApartAt, ParamApartAt, ParamsApartAt, RowSelectAt,
};
use crate::judgment::At;
use crate::level::{self, Level};
use crate::positivity::NestCtorNf;
use crate::{len, Nat};

fn typed_fact(stage: &Context, i: Nat) -> Option<Typed> {
    stage
        .env
        .const_type
        .iter()
        .find(|(c, ..)| *c == i)
        .map(|(_, arity, template, p)| Typed {
            arity: *arity,
            provider: match p {
                crate::context::Provider::At(q) => *q,
                crate::context::Provider::Any => 0,
            },
            template: template.clone(),
        })
}

// fv/Proof/Families/NestedPublicApartCertificate.lean apartInertB
pub fn apart_inert(stage: &Context, e: &Expr) -> Option<ApartInert> {
    match e {
        Expr::FVar(..) => Some(ApartInert::Fvar),
        Expr::Const(n, _) if *n < crate::MOTIVE && stage.decls.is_ind.at(*n) => {
            Some(ApartInert::Family(typed_fact(stage, *n)?))
        }
        Expr::App(f, _) => Some(ApartInert::App(Box::new(apart_inert(stage, f)?))),
        _ => None,
    }
}

// fv/Proof/Families/NestedPublicApartCertificate.lean directAtB
pub fn direct(x: &Expr, y: &Expr) -> Option<DirectApart> {
    use DirectApart as D;
    use Expr::{App, Const, FVar};
    match (x, y) {
        (FVar(i, _), FVar(k, _)) => (i != k).then_some(D::Fvars),
        (Const(c, _), Const(c2, _)) => (c != c2).then_some(D::Consts),
        (FVar(..), Const(..)) => Some(D::FvarConst),
        (Const(..), FVar(..)) => Some(D::ConstFvar),
        (FVar(..), App(..)) => Some(D::FvarApp),
        (App(..), FVar(..)) => Some(D::AppFvar),
        (Const(..), App(..)) => Some(D::ConstApp),
        (App(..), Const(..)) => Some(D::AppConst),
        (App(..), App(..)) => {
            (expr::get_app_args(x).len() != expr::get_app_args(y).len()).then_some(D::Lengths)
        }
        _ => None,
    }
}

fn sort_typed(
    at: At,
    fuel: Fuel,
    d: Nat,
    e: &Expr,
) -> Option<(Level, crate::judgment::infer::InferAt)> {
    match infer(at, fuel, fuel.infer, d, e)? {
        (Expr::Sort(u), t) => Some((u, t)),
        _ => None,
    }
}

// fv/Proof/Families/NestedPublicApartCertificate.lean pairAtB
pub fn pair(at: At, fuel: Fuel, d: Nat, x: &Expr, y: &Expr) -> Option<ApartPairAt> {
    let left = apart_inert(at.stage, x)?;
    let right = apart_inert(at.stage, y)?;
    if x == y || !(non_proof_head(at.view, x) || non_proof_head(at.view, y)) {
        return None;
    }
    let (u, left_typed) = sort_typed(at, fuel, d, x)?;
    let (v, right_typed) = sort_typed(at, fuel, d, y)?;
    Some(ApartPairAt {
        left,
        right,
        u,
        left_typed,
        v,
        right_typed,
    })
}

// fv/Proof/Families/NestedPublicApartCertificate.lean headDataAtB
pub fn head_data(at: At, fuel: Fuel, d: Nat, h: &Expr) -> Option<ApartHeadData> {
    let (ty, head) = infer(at, fuel, fuel.infer, d, h)?;
    if !ends_in_sort(&ty) {
        return None;
    }
    let (u, sort) = sort_typed(at, fuel, d, &ty)?;
    (level::is_equiv(&u, &Level::Zero) == Some(false)).then_some(ApartHeadData {
        ty,
        u,
        head,
        sort,
    })
}

// fv/Proof/Families/NestedPublicApartCertificate.lean headsAtB
pub fn heads(at: At, fuel: Fuel, d: Nat, h1: &Expr, h2: &Expr) -> Option<ApartHeadsAt> {
    let left = apart_inert(at.stage, h1)?;
    let right = apart_inert(at.stage, h2)?;
    if h1 == h2 || !(non_proof_head(at.view, h1) || non_proof_head(at.view, h2)) {
        return None;
    }
    let direct = direct(h1, h2)?;
    Some(ApartHeadsAt {
        left,
        right,
        direct,
        left_data: head_data(at, fuel, d, h1)?,
        right_data: head_data(at, fuel, d, h2)?,
    })
}

// fv/Proof/Families/NestedPublicApartCertificate.lean apartAtB
pub fn apart(at: At, fuel: Fuel, d: Nat, n: Nat, x: &Expr, y: &Expr) -> Option<ApartAt> {
    if n == 0 {
        return None;
    }
    let p = pair(at, fuel, d, x, y);
    if let (Some(p), Some(shape)) = (&p, direct(x, y)) {
        return Some(ApartAt::Direct(Box::new(p.clone()), shape));
    }
    let p = p?;
    if let (Expr::App(..), Expr::App(..)) = (x, y) {
        if expr::get_app_args(x).len() == expr::get_app_args(y).len() {
            if let Some(h) = heads(at, fuel, d, expr::get_app_fn(x), expr::get_app_fn(y)) {
                return Some(ApartAt::Heads(Box::new(p), Box::new(h)));
            }
        }
    }
    let (xs, ys) = (expr::get_app_args(x), expr::get_app_args(y));
    if expr::get_app_fn(x) == expr::get_app_fn(y) && xs.len() == ys.len() {
        let args = apart_args(at, fuel, d, n - 1, &xs, &ys)?;
        return Some(ApartAt::Spine(Box::new(p), Box::new(args)));
    }
    None
}

// fv/Proof/Families/NestedPublicApartCertificate.lean argsApartAtB
pub fn apart_args(
    at: At,
    fuel: Fuel,
    d: Nat,
    n: Nat,
    xs: &[Expr],
    ys: &[Expr],
) -> Option<ApartArgsAt> {
    if n == 0 {
        return None;
    }
    let ((a, as_), (b, bs)) = (xs.split_first()?, ys.split_first()?);
    if let Some(t) = apart(at, fuel, d, n - 1, a, b) {
        return Some(ApartArgsAt::Here(t));
    }
    let same = level_shape(a, b)?;
    Some(ApartArgsAt::Skip(
        same,
        Box::new(apart_args(at, fuel, d, n - 1, as_, bs)?),
    ))
}

// fv/Proof/Families/NestedPublicApartCertificate.lean paramsApartAtB
fn params_apart(
    at: At,
    fuel: Fuel,
    abs: Abs,
    pfvs: &[Expr],
    d: Nat,
    xs: &[Expr],
    ys: &[Expr],
) -> Option<ParamsApartAt> {
    match (xs.split_first(), ys.split_first()) {
        (None, None) => None,
        (None, Some(_)) => Some(ParamsApartAt::ShortL),
        (Some(_), None) => Some(ParamsApartAt::ShortR),
        (Some((a, as_)), Some((b, bs))) => {
            let n = len(pfvs.len());
            let scoped = expr::bvar_b(a) == 0
                && expr::bvar_b(b) == 0
                && expr::fvar_b(a) <= n
                && expr::fvar_b(b) <= n;
            if !scoped {
                return Some(ParamsApartAt::Here(ParamApartAt::Open));
            }
            let ia = abs(&classes::target_canon_params(pfvs, a));
            let ib = abs(&classes::target_canon_params(pfvs, b));
            if let Some(t) = apart(at, fuel, d, fuel.apart, &ia, &ib) {
                return Some(ParamsApartAt::Here(ParamApartAt::Rigid(t)));
            }
            if param_pair_lit(at.view, abs, pfvs, a, b) {
                return Some(ParamsApartAt::Skip(Box::new(params_apart(
                    at, fuel, abs, pfvs, d, as_, bs,
                )?)));
            }
            None
        }
    }
}

// fv/Proof/Families/NestedPublicApartCertificate.lean keyApartAtB
pub fn key_apart(
    at: At,
    fuel: Fuel,
    p: &BlockShape,
    former_tys: &[Expr],
    m: &TargetMajor,
    us: &[Level],
    ds: &[Expr],
) -> Option<KeyApartAt> {
    match level::is_equiv_list(&m.lvls, us) {
        Some(false) => Some(KeyApartAt::Levels),
        Some(true) => {
            let n = len(m.pfvs.len());
            let abs = abs_of(p, former_tys, n);
            let d = n + len(former_tys.len());
            Some(KeyApartAt::Params(params_apart(
                at, fuel, &abs, &m.pfvs, d, &m.ds, ds,
            )?))
        }
        None => None,
    }
}

/// A `RowSelectAt` tree: the apartness of every non-matching class carrying the row's
/// constructor.
pub fn row_select(
    at: At,
    fuel: Fuel,
    p: &BlockShape,
    ms: &[TargetMajor],
    e: &NestCtorNf,
) -> Option<RowSelectAt> {
    let former_tys: Vec<Expr> = p.formers().iter().map(|f| f.ty.clone()).collect();
    let apart = ms
        .iter()
        .map(|m| {
            if !m.ctors.iter().any(|c| c.0.name == e.ctor)
                || key_match(at.view, p, &former_tys, m, &e.lvls, &e.ds)
            {
                Some(None)
            } else {
                key_apart(at, fuel, p, &former_tys, m, &e.lvls, &e.ds).map(Some)
            }
        })
        .collect::<Option<Vec<_>>>()?;
    Some(RowSelectAt { apart })
}
