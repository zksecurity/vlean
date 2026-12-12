//! Positive comparisons (`fv/Spec/Rules/Families/NestedPublicComparison.lean`).

use super::norm::{encoded_rigid, head_reduction, non_proof_head, EncodedRigid, HeadReduction};
use super::{need, At, Check};
use crate::env::{ConstantInfo, Env};
use crate::expr::{self, Expr};
use crate::level::{self, Level};
use crate::{Name, Nat};

/// fv/Spec/Rules/Families/NestedPublicComparison.lean LevelShape
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LevelShape {
    Refl,
    Sort,
    Pi(Box<LevelShape>, Box<LevelShape>),
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean LevelShape
pub fn level_shape(a: &Expr, b: &Expr, t: &LevelShape) -> Check {
    super::observe::judge(super::observe::Seen::LevelShape { a, b, t }, || {
        level_shape_unobserved(a, b, t)
    })
}

fn level_shape_unobserved(a: &Expr, b: &Expr, t: &LevelShape) -> Check {
    const J: &str = "LevelShape";
    match t {
        LevelShape::Refl => need(a == b, J, "refl", "conclusion"),
        LevelShape::Sort => match (a, b) {
            (Expr::Sort(u), Expr::Sort(v)) => {
                need(level::is_equiv(u, v) == Some(true), J, "sort", "levels")
            }
            _ => need(false, J, "sort", "conclusion"),
        },
        LevelShape::Pi(d, body) => match (a, b) {
            (Expr::ForallE(a1, b1), Expr::ForallE(a2, b2)) => {
                level_shape(a1, a2, d)?;
                level_shape(b1, b2, body)
            }
            _ => need(false, J, "pi", "conclusion"),
        },
    }
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean WrapperAt
pub fn wrapper_at(view: &Env, c: Name, u: Name, second: &Expr) -> bool {
    match view.find(c) {
        Some(ConstantInfo::DefnInfo(cv, value, _)) => {
            let body = expr::lam(
                Expr::Sort(Level::Param(u)),
                expr::lam(second.clone(), Expr::BVar(1)),
            );
            let shape = match &cv.ty {
                Expr::ForallE(_, b) => {
                    matches!(&**b, Expr::ForallE(_, s) if matches!(&**s, Expr::Sort(_)))
                }
                _ => false,
            };
            value == body && cv.level_params == [u] && shape
        }
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean wrapperApp
pub fn wrapper_app(c: Name, u: &Level, ty: &Expr, value: &Expr) -> Expr {
    expr::app(
        expr::app(Expr::Const(c, vec![u.clone()]), ty.clone()),
        value.clone(),
    )
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean ValueAliasAt
pub fn value_alias_at(view: &Env, c: Name, value: &Expr) -> bool {
    match view.find(c) {
        Some(ConstantInfo::DefnInfo(cv, v, _)) => {
            v == *value && cv.level_params.is_empty() && matches!(cv.ty, Expr::Sort(_))
        }
        _ => false,
    }
}

/// fv/Spec/Rules/Families/NestedPublicComparison.lean ScalarCompare
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ScalarCompare {
    Levels(LevelShape),
    /// `c u second level value` and the rigidity of the type.
    Wrapper(Name, Name, Expr, Level, Expr, EncodedRigid),
    WrapperRev(Name, Name, Expr, Level, Expr, EncodedRigid),
    /// As above, with the type alias's stored body and its rigidity.
    WrapperAlias(Name, Name, Expr, Level, Expr, Expr, EncodedRigid),
    WrapperAliasRev(Name, Name, Expr, Level, Expr, Expr, EncodedRigid),
    /// `c` and the rigidity of the type.
    Alias(Name, EncodedRigid),
    AliasRev(Name, EncodedRigid),
    /// The common reduct, its rigidity and the two reductions.
    Head(Expr, EncodedRigid, HeadReduction, HeadReduction),
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean ScalarCompare
pub fn scalar_compare(at: At, a: &Expr, b: &Expr, t: &ScalarCompare) -> Check {
    const J: &str = "ScalarCompare";
    match t {
        ScalarCompare::Levels(s) => level_shape(a, b, s),
        ScalarCompare::Wrapper(c, u, second, l, value, rigid)
        | ScalarCompare::WrapperRev(c, u, second, l, value, rigid) => {
            let rev = matches!(t, ScalarCompare::WrapperRev(..));
            let r = if rev { "wrapperRev" } else { "wrapper" };
            let (ty, app) = if rev { (b, a) } else { (a, b) };
            need(*app == wrapper_app(*c, l, ty, value), J, r, "conclusion")?;
            need(wrapper_at(at.view, *c, *u, second), J, r, "stored")?;
            encoded_rigid(at.stage, at.ps, ty, rigid)
        }
        ScalarCompare::WrapperAlias(c, u, second, l, value, body, rigid)
        | ScalarCompare::WrapperAliasRev(c, u, second, l, value, body, rigid) => {
            let rev = matches!(t, ScalarCompare::WrapperAliasRev(..));
            let r = if rev {
                "wrapperAliasRev"
            } else {
                "wrapperAlias"
            };
            let (ty, app) = if rev { (b, a) } else { (a, b) };
            let Expr::Const(alias, us) = ty else {
                return need(false, J, r, "conclusion");
            };
            need(
                us.is_empty() && *app == wrapper_app(*c, l, ty, value),
                J,
                r,
                "conclusion",
            )?;
            need(wrapper_at(at.view, *c, *u, second), J, r, "stored")?;
            need(value_alias_at(at.view, *alias, body), J, r, "alias")?;
            encoded_rigid(at.stage, at.ps, body, rigid)
        }
        ScalarCompare::Alias(c, rigid) | ScalarCompare::AliasRev(c, rigid) => {
            let rev = matches!(t, ScalarCompare::AliasRev(..));
            let r = if rev { "aliasRev" } else { "alias" };
            let (cst, ty) = if rev { (b, a) } else { (a, b) };
            need(*cst == Expr::Const(*c, vec![]), J, r, "conclusion")?;
            need(value_alias_at(at.view, *c, ty), J, r, "stored")?;
            encoded_rigid(at.stage, at.ps, ty, rigid)
        }
        ScalarCompare::Head(ty, rigid, left, right) => {
            encoded_rigid(at.stage, at.ps, ty, rigid)?;
            head_reduction(a, ty, left)?;
            head_reduction(b, ty, right)?;
            need(
                non_proof_head(at.view, a) || non_proof_head(at.view, b),
                J,
                "head",
                "nonProof",
            )
        }
    }
}

/// fv/Spec/Rules/Families/NestedPublicComparison.lean CompareDerivation
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CompareDerivation {
    Scalar(ScalarCompare),
    Pi(Box<TelescopeComparison>),
}

/// fv/Spec/Rules/Families/NestedPublicComparison.lean TelescopeComparison
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum TelescopeComparison {
    Next(Box<CompareDerivation>, Box<TelescopeComparison>),
    Last(Box<CompareDerivation>, Box<CompareDerivation>),
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean CompareDerivation
pub fn compare_derivation(
    at: At,
    fuel: Nat,
    depth: Nat,
    a: &Expr,
    b: &Expr,
    t: &CompareDerivation,
) -> Check {
    match t {
        CompareDerivation::Scalar(s) => scalar_compare(at, a, b, s),
        CompareDerivation::Pi(tele) => match (a, b) {
            (Expr::ForallE(a1, b1), Expr::ForallE(a2, b2)) if fuel >= 1 => {
                telescope_comparison(at, fuel - 1, depth, &[], a1, b1, a2, b2, tele)
            }
            _ => need(false, "CompareDerivation", "pi", "conclusion"),
        },
    }
}

/// The fresh variable of a telescope step: `fvar depth (a'.instantiateList fvs)`, the right
/// domain.
fn fresh(depth: Nat, a2: &Expr, fvs: &[Expr]) -> Expr {
    expr::fvar(depth, expr::instantiate_list(a2, fvs, 0))
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean TelescopeComparison
#[allow(clippy::too_many_arguments)]
pub fn telescope_comparison(
    at: At,
    fuel: Nat,
    depth: Nat,
    fvs: &[Expr],
    a: &Expr,
    b: &Expr,
    a2: &Expr,
    b2: &Expr,
    t: &TelescopeComparison,
) -> Check {
    const J: &str = "TelescopeComparison";
    let da = expr::instantiate_list(a, fvs, 0);
    let da2 = expr::instantiate_list(a2, fvs, 0);
    let mut fvs2 = vec![fresh(depth, a2, fvs)];
    fvs2.extend(fvs.iter().cloned());
    match t {
        TelescopeComparison::Next(domain, rest) => match (b, b2) {
            (Expr::ForallE(t1, c1), Expr::ForallE(t2, c2)) if fuel >= 1 => {
                compare_derivation(at, fuel, depth, &da, &da2, domain)?;
                telescope_comparison(at, fuel - 1, depth + 1, &fvs2, t1, c1, t2, c2, rest)
            }
            _ => need(false, J, "next", "conclusion"),
        },
        TelescopeComparison::Last(domain, body) => {
            compare_derivation(at, fuel, depth, &da, &da2, domain)?;
            let terminal = !matches!((b, b2), (Expr::ForallE(..), Expr::ForallE(..)));
            need(terminal, J, "last", "terminal")?;
            compare_derivation(
                at,
                fuel,
                depth + 1,
                &expr::instantiate_list(b, &fvs2, 0),
                &expr::instantiate_list(b2, &fvs2, 0),
                body,
            )
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean comparisonLimit
pub const COMPARISON_LIMIT: Nat = 4096;

/// fv/Spec/Rules/Families/NestedPublicComparison.lean CompareAt: the fuel and the derivation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CompareAt {
    pub fuel: Nat,
    pub deriv: CompareDerivation,
}

// fv/Spec/Rules/Families/NestedPublicComparison.lean CompareAt
pub fn compare_at(at: At, depth: Nat, a: &Expr, b: &Expr, t: &CompareAt) -> Check {
    super::observe::judge(
        super::observe::Seen::Compare {
            at,
            d: depth,
            a,
            b,
            t,
        },
        || compare_at_unobserved(at, depth, a, b, t),
    )
}

fn compare_at_unobserved(at: At, depth: Nat, a: &Expr, b: &Expr, t: &CompareAt) -> Check {
    need(t.fuel <= COMPARISON_LIMIT, "CompareAt", "", "limit")?;
    compare_derivation(at, t.fuel, depth, a, b, &t.deriv)
}
