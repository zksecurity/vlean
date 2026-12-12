//! Search for head reduction, inertness, rigidity, comparison, inference and spines.

use crate::context::{Context, SlotKind, StringPin};
use crate::env::ConstantInfo;
use crate::expr::{self, Expr, Literal};
use crate::judgment::compare::{
    value_alias_at, wrapper_at, CompareAt, CompareDerivation, LevelShape, ScalarCompare,
    TelescopeComparison, COMPARISON_LIMIT,
};
use crate::judgment::infer::{nat_bounded, InferAt, LitSlot, SpineAt};
use crate::judgment::norm::{
    non_proof_head, vspine, EncodedRigid, HeadNormal, HeadReduction, Inert, RawInert, RigidTerm,
    Typed,
};
use crate::judgment::At;
use crate::level::{self, Level};
use crate::vlean::{Expr as VExpr, Level as VLevel};
use crate::{len, Name, Nat};

/// Fuels of the search (the Lean gate's `nfuel` and `ifuel`).
#[derive(Clone, Copy, Debug)]
pub struct Fuel {
    pub norm: Nat,
    pub infer: Nat,
    /// The apartness descent's fuel (`afuel`).
    pub apart: Nat,
}

impl Default for Fuel {
    fn default() -> Fuel {
        Fuel {
            norm: 64,
            infer: 256,
            apart: 8,
        }
    }
}

// fv/Proof/Families/NestedDecodeView.lean decodeLevel
pub fn decode_level(ps: &[Name], u: &Level) -> Option<VLevel> {
    Some(match u {
        Level::Zero => VLevel::Zero,
        Level::Param(n) => VLevel::Param(len(ps.iter().position(|p| p == n)?)),
        Level::Succ(u) => VLevel::Succ(Box::new(decode_level(ps, u)?)),
        Level::Max(u, v) => VLevel::Max(
            Box::new(decode_level(ps, u)?),
            Box::new(decode_level(ps, v)?),
        ),
        Level::IMax(u, v) => VLevel::IMax(
            Box::new(decode_level(ps, u)?),
            Box::new(decode_level(ps, v)?),
        ),
    })
}

fn decode_const(n: Name) -> Option<Nat> {
    (n < crate::MOTIVE).then_some(n)
}

// fv/Proof/Families/NestedDecodeView.lean decodeExpr
pub fn decode(ps: &[Name], e: &Expr) -> Option<VExpr> {
    use std::rc::Rc;
    let d = |x: &Expr| decode(ps, x).map(Rc::new);
    Some(match e {
        Expr::BVar(i) => VExpr::BVar(*i),
        Expr::FVar(i, t) => VExpr::FVar(*i, d(t)?),
        Expr::Sort(u) => VExpr::Sort(decode_level(ps, u)?),
        Expr::Const(n, us) => VExpr::Const(
            decode_const(*n)?,
            us.iter()
                .map(|u| decode_level(ps, u))
                .collect::<Option<_>>()?,
        ),
        Expr::App(f, a) => VExpr::App(d(f)?, d(a)?),
        Expr::Lam(a, b) => VExpr::Lam(d(a)?, d(b)?),
        Expr::ForallE(a, b) => VExpr::Pi(d(a)?, d(b)?),
        Expr::LetE(t, v, b) => VExpr::LetE(d(t)?, d(v)?, d(b)?),
        Expr::Lit(Literal::NatVal(n)) => VExpr::NatLit(n.clone()),
        Expr::Lit(Literal::StrVal(s)) => VExpr::StrLit(s.clone()),
        Expr::Proj(s, i, x) => VExpr::Proj(decode_const(*s)?, *i, d(x)?),
    })
}

fn trans(mid: Expr, a: HeadReduction, b: HeadReduction) -> HeadReduction {
    match (&a, &b) {
        (HeadReduction::Refl, _) => b,
        (_, HeadReduction::Refl) => a,
        _ => HeadReduction::Trans(mid, Box::new(a), Box::new(b)),
    }
}

// fv/Proof/Families/NestedDefinitionChain.lean headReduce
pub fn head_reduce(fuel: Nat, e: &Expr) -> Option<(Expr, HeadReduction)> {
    if fuel == 0 {
        return None;
    }
    match e {
        Expr::LetE(_, v, b) => {
            let mid = expr::instantiate1(b, v, 0);
            let (nf, rest) = head_reduce(fuel - 1, &mid)?;
            Some((nf, trans(mid, HeadReduction::Zeta, rest)))
        }
        Expr::App(f, a) => {
            let (f2, tf) = head_reduce(fuel - 1, f)?;
            let applied = expr::app(f2.clone(), (**a).clone());
            let step = match tf {
                HeadReduction::Refl => HeadReduction::Refl,
                t => HeadReduction::App(Box::new(t)),
            };
            match &f2 {
                Expr::Lam(_, body) => {
                    let mid = expr::instantiate1(body, a, 0);
                    let (nf, rest) = head_reduce(fuel - 1, &mid)?;
                    let beta = trans(mid, HeadReduction::Beta, rest);
                    Some((nf, trans(applied, step, beta)))
                }
                _ => Some((applied, step)),
            }
        }
        _ => Some((e.clone(), HeadReduction::Refl)),
    }
}

/// The first type fact of slot `i` at `stage`.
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

/// An `Inert` tree for a raw term.
pub fn inert(stage: &Context, r: &VExpr) -> Option<Inert> {
    match r {
        VExpr::Sort(_) => return Some(Inert::Sort),
        VExpr::Pi(..) => return Some(Inert::Pi),
        VExpr::Lam(..) => return Some(Inert::Lam),
        _ => {}
    }
    match vspine(r).0 {
        VExpr::FVar(..) => Some(Inert::Fvar),
        VExpr::Const(i, _) => {
            let t = typed_fact(stage, *i)?;
            if stage.decls.is_ind.at(*i) {
                return Some(Inert::Family(t));
            }
            let k = stage.env.kind.at(*i);
            let stuck = (k == SlotKind::AxiomSlot || k == SlotKind::OpaqueSlot)
                && !stage.env.eliminator.at(*i)
                && stage.env.nat_op_class.at(*i) == 0;
            stuck.then_some(Inert::Constant(t))
        }
        _ => None,
    }
}

/// A `RigidTerm` tree for a raw term.
pub fn rigid(stage: &Context, r: &VExpr) -> Option<RigidTerm> {
    if let VExpr::Pi(..) = r {
        return Some(RigidTerm::Pi);
    }
    match vspine(r).0 {
        VExpr::FVar(..) => Some(RigidTerm::Fvar),
        VExpr::Const(i, _) if stage.decls.is_ind.at(*i) => {
            Some(RigidTerm::Family(typed_fact(stage, *i)?))
        }
        _ => None,
    }
}

// fv/Proof/Families/NestedDecodeView.lean encodedRigidB
pub fn encoded_rigid(stage: &Context, ps: &[Name], e: &Expr) -> Option<EncodedRigid> {
    if !expr::loose_bvars_bounded(0, e) {
        return None;
    }
    let raw = decode(ps, e)?;
    let rigid = rigid(stage, &raw)?;
    Some(EncodedRigid { raw, rigid })
}

// fv/Proof/Families/NestedPublicNormalCertificate.lean headNormAt
pub fn head_norm(stage: &Context, ps: &[Name], fuel: Nat, e: &Expr) -> Option<(Expr, HeadNormal)> {
    let (nf, red) = head_reduce(fuel, e)?;
    let raw = decode(ps, &nf)?;
    let inert = inert(stage, &raw)?;
    Some((
        nf,
        HeadNormal {
            red,
            inert: RawInert { raw, inert },
        },
    ))
}

// fv/Proof/Families/NestedPublicCompareCertificate.lean levelShapeB
pub fn level_shape(a: &Expr, b: &Expr) -> Option<LevelShape> {
    if a == b {
        return Some(LevelShape::Refl);
    }
    match (a, b) {
        (Expr::Sort(u), Expr::Sort(v)) => {
            (level::is_equiv(u, v) == Some(true)).then_some(LevelShape::Sort)
        }
        (Expr::ForallE(a1, b1), Expr::ForallE(a2, b2)) => Some(LevelShape::Pi(
            Box::new(level_shape(a1, a2)?),
            Box::new(level_shape(b1, b2)?),
        )),
        _ => None,
    }
}

// fv/Proof/Families/NestedPublicCompareCertificate.lean scalarFuel
const SCALAR_FUEL: Nat = 256;

/// `ty` against a stored wrapper application `w` of it (`wrapperSideB`).
fn wrapper_side(at: At, ty: &Expr, w: &Expr, rev: bool) -> Option<ScalarCompare> {
    let Expr::App(f, value) = w else { return None };
    let Expr::App(h, t2) = &**f else { return None };
    let Expr::Const(c, us) = &**h else {
        return None;
    };
    let [l] = us.as_slice() else { return None };
    if **t2 != *ty {
        return None;
    }
    let Some(ConstantInfo::DefnInfo(cv, v, _)) = at.view.find(*c) else {
        return None;
    };
    let [u] = cv.level_params.as_slice() else {
        return None;
    };
    let Expr::Lam(_, inner) = v else { return None };
    let Expr::Lam(second, _) = &*inner else {
        return None;
    };
    if !wrapper_at(at.view, *c, *u, second) {
        return None;
    }
    if let Some(rigid) = encoded_rigid(at.stage, at.ps, ty) {
        let rule = if rev {
            ScalarCompare::WrapperRev
        } else {
            ScalarCompare::Wrapper
        };
        return Some(rule(
            *c,
            *u,
            (**second).clone(),
            l.clone(),
            (**value).clone(),
            rigid,
        ));
    }
    let Expr::Const(alias, levels) = ty else {
        return None;
    };
    let ConstantInfo::DefnInfo(_, body, _) = at.view.find(*alias)? else {
        return None;
    };
    if !levels.is_empty() || !value_alias_at(at.view, *alias, &body) {
        return None;
    }
    let rigid = encoded_rigid(at.stage, at.ps, &body)?;
    let rule = if rev {
        ScalarCompare::WrapperAliasRev
    } else {
        ScalarCompare::WrapperAlias
    };
    Some(rule(
        *c,
        *u,
        (**second).clone(),
        l.clone(),
        (**value).clone(),
        body,
        rigid,
    ))
}

// fv/Proof/Families/NestedPublicCompareCertificate.lean scalarB
pub fn scalar(at: At, a: &Expr, b: &Expr) -> Option<ScalarCompare> {
    if let Some(s) = level_shape(a, b) {
        return Some(ScalarCompare::Levels(s));
    }
    if let Some(w) = wrapper_side(at, a, b, false).or_else(|| wrapper_side(at, b, a, true)) {
        return Some(w);
    }
    for (x, y, rev) in [(a, b, false), (b, a, true)] {
        if let Expr::Const(c, us) = x {
            if us.is_empty() && value_alias_at(at.view, *c, y) {
                if let Some(r) = encoded_rigid(at.stage, at.ps, y) {
                    return Some(if rev {
                        ScalarCompare::AliasRev(*c, r)
                    } else {
                        ScalarCompare::Alias(*c, r)
                    });
                }
            }
        }
    }
    let (na, ra) = head_reduce(SCALAR_FUEL, a)?;
    let (nb, rb) = head_reduce(SCALAR_FUEL, b)?;
    if na == nb && (non_proof_head(at.view, a) || non_proof_head(at.view, b)) {
        let rigid = encoded_rigid(at.stage, at.ps, &na)?;
        return Some(ScalarCompare::Head(na, rigid, ra, rb));
    }
    None
}

// fv/Proof/Families/NestedPublicCompareCertificate.lean compareB
pub fn compare(at: At, fuel: Nat, d: Nat, a: &Expr, b: &Expr) -> Option<CompareDerivation> {
    if let Some(s) = scalar(at, a, b) {
        return Some(CompareDerivation::Scalar(s));
    }
    match (a, b) {
        (Expr::ForallE(t, x), Expr::ForallE(t2, x2)) if fuel >= 1 => Some(CompareDerivation::Pi(
            Box::new(telescope(at, fuel - 1, d, &[], t, x, t2, x2)?),
        )),
        _ => None,
    }
}

// fv/Proof/Families/NestedPublicCompareCertificate.lean telescopeB
#[allow(clippy::too_many_arguments)]
pub fn telescope(
    at: At,
    fuel: Nat,
    d: Nat,
    fvs: &[Expr],
    a: &Expr,
    b: &Expr,
    a2: &Expr,
    b2: &Expr,
) -> Option<TelescopeComparison> {
    let da = expr::instantiate_list(a, fvs, 0);
    let da2 = expr::instantiate_list(a2, fvs, 0);
    let mut fvs2 = vec![expr::fvar(d, da2.clone())];
    fvs2.extend(fvs.iter().cloned());
    match (b, b2) {
        (Expr::ForallE(t, x), Expr::ForallE(t2, x2)) => {
            if fuel == 0 {
                return None;
            }
            let domain = compare(at, fuel, d, &da, &da2)?;
            let rest = telescope(at, fuel - 1, d + 1, &fvs2, t, x, t2, x2)?;
            Some(TelescopeComparison::Next(Box::new(domain), Box::new(rest)))
        }
        _ => {
            let domain = compare(at, fuel, d, &da, &da2)?;
            let body = compare(
                at,
                fuel,
                d + 1,
                &expr::instantiate_list(b, &fvs2, 0),
                &expr::instantiate_list(b2, &fvs2, 0),
            )?;
            Some(TelescopeComparison::Last(Box::new(domain), Box::new(body)))
        }
    }
}

// fv/Proof/Families/NestedPublicCompareCertificate.lean compareAtB
pub fn compare_at(at: At, d: Nat, a: &Expr, b: &Expr) -> Option<CompareAt> {
    Some(CompareAt {
        fuel: COMPARISON_LIMIT,
        deriv: compare(at, COMPARISON_LIMIT, d, a, b)?,
    })
}

/// The literal slot of the source with the given address test, typed at arity 0.
fn lit_slot(at: At, f: &dyn Fn(Nat) -> bool) -> Option<LitSlot> {
    at.source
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

/// The inference fuel that [`infer`] needs on `e`: it spends one unit per level of its own
/// recursion, and a `let` body is inferred after its value is substituted, so the bound adds the
/// value's depth there. Any fuel at least this large never runs out on `e`.
pub fn infer_depth(e: &Expr) -> Nat {
    1 + match e {
        Expr::App(f, a) => infer_depth(f).max(infer_depth(a)),
        Expr::ForallE(dom, body) | Expr::Lam(dom, body) => infer_depth(dom).max(infer_depth(body)),
        Expr::LetE(t, v, b) => {
            let dv = infer_depth(v);
            infer_depth(t).max(dv).max(infer_depth(b) + dv)
        }
        _ => 0,
    }
}

/// [`infer`] from the top of `e`, with the fuel `fuel.infer` raised to what `e` needs
/// ([`infer_depth`]): the fuel is a producer parameter, and the derivations do not record it.
pub fn infer_top(at: At, fuel: Fuel, d: Nat, e: &Expr) -> Option<(Expr, InferAt)> {
    infer(at, fuel, fuel.infer.max(infer_depth(e)), d, e)
}

// fv/Proof/Families/NestedPublicInferCertificate.lean inferAtTypeG
pub fn infer(at: At, fuel: Fuel, ifuel: Nat, d: Nat, e: &Expr) -> Option<(Expr, InferAt)> {
    if ifuel == 0 {
        return None;
    }
    let i = ifuel - 1;
    let hn = |t: &Expr| head_norm(at.stage, at.ps, fuel.norm, t);
    match e {
        Expr::Sort(u) => Some((Expr::Sort(level::succ(u.clone())), InferAt::Sort)),
        Expr::FVar(j, ty) => (*j < d).then(|| ((**ty).clone(), InferAt::Fvar)),
        Expr::Const(c, us) => {
            let ci = at.view.find(*c)?;
            let cv = ci.to_constant_val();
            (us.len() == cv.level_params.len()).then(|| {
                (
                    expr::instantiate_level_params(&cv.level_params, us, &cv.ty),
                    InferAt::Const,
                )
            })
        }
        Expr::Lit(Literal::NatVal(v)) => {
            let l = lit_slot(at, &|c| at.source.nat_address.at(c))?;
            nat_bounded(v).then(|| (lit_ty(l.slot), InferAt::Nat(l)))
        }
        Expr::Lit(Literal::StrVal(_)) => {
            let l = lit_slot(at, &|c| {
                at.source.string_address.at(c) == Some(StringPin::StringType)
            })?;
            Some((lit_ty(l.slot), InferAt::String(l)))
        }
        Expr::App(f, a) => {
            let (tf, fun) = infer(at, fuel, i, d, f)?;
            let (nf, norm) = hn(&tf)?;
            let Expr::ForallE(dom, body) = nf else {
                return None;
            };
            let (ta, arg) = infer(at, fuel, i, d, a)?;
            let agree = compare_at(at, d, &ta, &dom)?;
            Some((
                expr::instantiate1(&body, a, 0),
                InferAt::App {
                    tf,
                    dom: (*dom).clone(),
                    body: (*body).clone(),
                    ta,
                    fun: Box::new(fun),
                    norm,
                    arg: Box::new(arg),
                    agree,
                },
            ))
        }
        Expr::ForallE(dom, body) => {
            let (td, domain) = infer(at, fuel, i, d, dom)?;
            let (Expr::Sort(u), dn) = hn(&td)? else {
                return None;
            };
            let opened = expr::instantiate1(body, &expr::fvar(d, (**dom).clone()), 0);
            let (tr, range) = infer(at, fuel, i, d + 1, &opened)?;
            let (Expr::Sort(v), rn) = hn(&tr)? else {
                return None;
            };
            Some((
                Expr::Sort(level::imax(u.clone(), v.clone())),
                InferAt::Pi {
                    td,
                    tr,
                    u,
                    v,
                    domain: Box::new(domain),
                    dn,
                    range: Box::new(range),
                    rn,
                },
            ))
        }
        Expr::Lam(dom, body) => {
            let (td, domain) = infer(at, fuel, i, d, dom)?;
            let (Expr::Sort(u), dn) = hn(&td)? else {
                return None;
            };
            let opened = expr::instantiate1(body, &expr::fvar(d, (**dom).clone()), 0);
            let (ty, range) = infer(at, fuel, i, d + 1, &opened)?;
            Some((
                expr::pi((**dom).clone(), expr::abstract1(&ty, d, 0)),
                InferAt::Lam {
                    td,
                    ty,
                    u,
                    domain: Box::new(domain),
                    dn,
                    range: Box::new(range),
                },
            ))
        }
        Expr::LetE(lty, v, b) => {
            let (tty, annot) = infer(at, fuel, i, d, lty)?;
            let (Expr::Sort(u), tn) = hn(&tty)? else {
                return None;
            };
            let (tv, value) = infer(at, fuel, i, d, v)?;
            let agree = compare_at(at, d, &tv, lty)?;
            let (bty, body) = infer(at, fuel, i, d, &expr::instantiate1(b, v, 0))?;
            Some((
                bty,
                InferAt::LetE {
                    tty,
                    tv,
                    u,
                    annot: Box::new(annot),
                    tn,
                    value: Box::new(value),
                    agree,
                    body: Box::new(body),
                },
            ))
        }
        _ => None,
    }
}

fn lit_ty(slot: Nat) -> Expr {
    Expr::Const(crate::layout::constant_name(slot), vec![])
}

// fv/Proof/Families/NestedPublicInferCertificate.lean spineAtB
pub fn spine(at: At, fuel: Fuel, d: Nat, ty: &Expr, args: &[Expr]) -> Option<SpineAt> {
    let Some((a, rest)) = args.split_first() else {
        return Some(SpineAt::Nil);
    };
    let Expr::ForallE(dom, body) = ty else {
        return None;
    };
    let (ta, arg) = infer_top(at, fuel, d, a)?;
    let agree = compare_at(at, d, &ta, dom)?;
    let rest = spine(at, fuel, d, &expr::instantiate1(body, a, 0), rest)?;
    Some(SpineAt::Cons(ta, Box::new(arg), agree, Box::new(rest)))
}
