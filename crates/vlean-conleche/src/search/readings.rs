//! Search for the stream comparison and the readings, after
//! `fv/Proof/Families/NestedPublicStreamCertificate.lean`, `NestedPublicTailCertificate.lean` and
//! `NestedPublicIotaCertificate.lean`.

use super::core::{compare_at, infer, Fuel};
use crate::context::{Environment, StringPin};
use crate::env::{ConstantInfo, ConstantVal, Env, RecRule, RecRuleFire};
use crate::expr::{self, Expr, Literal};
use crate::iota::{self, IotaParts};
use crate::judgment::compare::COMPARISON_LIMIT;
use crate::judgment::infer::LitSlot;
use crate::judgment::readings::{AnnotationEqAt, Annotations, Find, IotaRelationAt, ResolvesAt};
use crate::judgment::stream::{LambdaTeleAt, StreamCompareAt};
use crate::judgment::At;
use crate::Nat;

// fv/Proof/Families/NestedPublicStreamCertificate.lean lambdaTeleAtB (with the peel count)
#[allow(clippy::too_many_arguments)]
fn lambda_tele(
    at: At,
    fuel: Fuel,
    f: Nat,
    depth: Nat,
    fvs: &[Expr],
    t1: &Expr,
    b1: &Expr,
    t2: &Expr,
    b2: &Expr,
) -> Option<(Nat, LambdaTeleAt)> {
    let d1 = expr::instantiate_list(t1, fvs, 0);
    let d2 = expr::instantiate_list(t2, fvs, 0);
    let mut fvs2 = vec![expr::fvar(depth, d2.clone())];
    fvs2.extend(fvs.iter().cloned());
    let domain = compare_at(at, depth, &d1, &d2)?;
    match (b1, b2) {
        (Expr::Lam(a, c), Expr::Lam(a2, c2)) => {
            if f == 0 {
                return None;
            }
            let (n, rest) = lambda_tele(at, fuel, f - 1, depth + 1, &fvs2, a, c, a2, c2)?;
            Some((n + 1, LambdaTeleAt::Peel(domain, Box::new(rest))))
        }
        _ => {
            let o1 = expr::instantiate_list(b1, &fvs2, 0);
            let o2 = expr::instantiate_list(b2, &fvs2, 0);
            if o1 != o2 {
                return None;
            }
            let (ty, t) = infer(at, fuel, fuel.infer, depth + 1, &o1)?;
            Some((0, LambdaTeleAt::Stop(domain, ty, Box::new(t))))
        }
    }
}

// fv/Proof/Families/NestedPublicStreamCertificate.lean streamCompareAtB
pub fn stream_compare(
    at: At,
    fuel: Fuel,
    depth: Nat,
    a: &Expr,
    b: &Expr,
) -> Option<StreamCompareAt> {
    if let Some(c) = compare_at(at, depth, a, b) {
        return Some(StreamCompareAt::Compare(c));
    }
    match (a, b) {
        (Expr::Lam(t, x), Expr::Lam(t2, x2)) => {
            let (n, tele) = lambda_tele(at, fuel, COMPARISON_LIMIT, depth, &[], t, x, t2, x2)?;
            Some(StreamCompareAt::Lambda(n, tele))
        }
        _ => None,
    }
}

fn lit_slot(source: &Environment, f: &dyn Fn(Nat) -> bool) -> Option<LitSlot> {
    source
        .const_type
        .iter()
        .find(|(c, n, ..)| *n == 0 && f(*c))
        .map(|(c, _, t, p)| LitSlot {
            slot: *c,
            provider: match p {
                crate::context::Provider::At(q) => *q,
                crate::context::Provider::Any => 0,
            },
            ty: t.clone(),
        })
}

// fv/Proof/Families/NestedPublicTailCertificate.lean resolvesAtB
pub fn resolves(source: &Environment, view: &Env, e: &Expr) -> Option<ResolvesAt> {
    let r = |x| resolves(source, view, x).map(Box::new);
    Some(match e {
        Expr::Sort(_) => ResolvesAt::Sort,
        Expr::BVar(_) => ResolvesAt::Bvar,
        Expr::Const(c, _) => {
            view.find(*c)?;
            ResolvesAt::Const
        }
        Expr::App(a, b) => ResolvesAt::App(r(a)?, r(b)?),
        Expr::ForallE(a, b) => ResolvesAt::Pi(r(a)?, r(b)?),
        Expr::Lam(a, b) => ResolvesAt::Lam(r(a)?, r(b)?),
        Expr::LetE(a, b, c) => ResolvesAt::LetE(r(a)?, r(b)?, r(c)?),
        Expr::Proj(c, _, a) => {
            view.find(*c)?;
            ResolvesAt::Proj(r(a)?)
        }
        Expr::Lit(Literal::NatVal(_)) => {
            ResolvesAt::Nat(lit_slot(source, &|c| source.nat_address.at(c))?)
        }
        Expr::Lit(Literal::StrVal(_)) => ResolvesAt::String(lit_slot(source, &|c| {
            source.string_address.at(c) == Some(StringPin::StringType)
        })?),
        Expr::FVar(..) => return None,
    })
}

// fv/Proof/Families/NestedPublicTailCertificate.lean projectionAtB (the bodies' readings)
pub fn projection(source: &Environment, view: &Env, bodies: &[Expr]) -> Option<Vec<ResolvesAt>> {
    bodies.iter().map(|b| resolves(source, view, b)).collect()
}

// fv/Proof/Families/NestedPublicIotaCertificate.lean annotationEqAtB
pub fn annotation_eq(ann: &Annotations, fuel: Nat, s: &Expr, c: &Expr) -> Option<AnnotationEqAt> {
    if expr::lvl_eq(s, c) {
        return Some(AnnotationEqAt::Levels);
    }
    if fuel == 0 {
        return None;
    }
    let role = |h: &Expr, k: Nat| match h {
        Expr::Const(n, us) => us.len() == 1 && *n < crate::MOTIVE && ann.get(n) == Some(&k),
        _ => false,
    };
    match c {
        Expr::App(h, a) if matches!(&**h, Expr::Const(..)) => {
            role(h, 1).then_some(())?;
            Some(AnnotationEqAt::Unary(Box::new(annotation_eq(
                ann,
                fuel - 1,
                s,
                a,
            )?)))
        }
        Expr::App(f, _) => {
            match &**f {
                Expr::App(h, a) if role(h, 2) => Some(AnnotationEqAt::Binary(Box::new(
                    annotation_eq(ann, fuel - 1, s, a)?,
                ))),
                _ => None,
            }
        }
        _ => None,
    }
}

// fv/Proof/Families/NestedPublicIotaCertificate.lean annotationListAtB
pub fn annotation_list(
    ann: &Annotations,
    fuel: Nat,
    ss: &[Expr],
    cs: &[Expr],
) -> Option<Vec<AnnotationEqAt>> {
    if ss.len() != cs.len() {
        return None;
    }
    ss.iter()
        .zip(cs)
        .map(|(s, c)| annotation_eq(ann, fuel, s, c))
        .collect()
}

// fv/Proof/Families/NestedPublicIotaCertificate.lean iotaRelationAtB
#[allow(clippy::too_many_arguments)]
pub fn iota_relation(
    ann: &Annotations,
    fuel: Nat,
    cvj: &ConstantVal,
    np: Nat,
    cv: &ConstantVal,
    rl: &RecRule,
    minor: &IotaParts,
    ctor: &IotaParts,
) -> Option<IotaRelationAt> {
    if minor.idx != ctor.idx || minor.us != ctor.us || minor.params != ctor.params {
        return None;
    }
    if expr::list_rel(
        &|a, b| expr::lvl_eq(a, b),
        &minor.field_doms,
        &ctor.field_doms,
    ) {
        return Some(IotaRelationAt::Levels);
    }
    if rl.fire != RecRuleFire::Plain {
        return None;
    }
    let (rd, _) = expr::strip_pis(np, &cv.ty)?;
    let inst = expr::instantiate_level_params(
        &cvj.level_params,
        &iota::rec_rule_ctor_levels(rl, &cvj.level_params),
        &cvj.ty,
    );
    let (pd, _) = expr::strip_pis(np, &inst)?;
    Some(IotaRelationAt::Annotated(
        annotation_list(ann, fuel, &rd, &pd)?,
        annotation_list(ann, fuel, &minor.field_doms, &ctor.field_doms)?,
    ))
}

// fv/Proof/Families/NestedPublicIotaCertificate.lean rulePartsAtB
#[allow(clippy::too_many_arguments)]
pub fn rule_parts(
    ann: &Annotations,
    fuel: Nat,
    find: Find,
    cv: &ConstantVal,
    major: Nat,
    pre: Nat,
    i: Nat,
    rl: &RecRule,
) -> Option<IotaRelationAt> {
    let minor = iota::iota_parts_of(cv, major, pre, i, rl)?;
    let Some(ConstantInfo::CtorInfo(cvj, np, _, _)) = find(rl.ctor) else {
        return None;
    };
    let ctor = iota::iota_parts_at(&cvj, np, major, pre, rl)?;
    iota_relation(ann, fuel, &cvj, np, cv, rl, &minor, &ctor)
}
