//! Rigid apartness (`fv/Spec/Rules/Families/NestedPublicApartness.lean`).

use super::compare::{level_shape, LevelShape};
use super::infer::{infer_at, InferAt};
use super::norm::{ends_in_sort, non_proof_head, Typed};
use super::{need, At, Check};
use crate::context::Context;
use crate::expr::{self, Expr};
use crate::level::{self, Level};
use crate::premise::PremiseId;
use crate::Nat;

/// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartInert
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ApartInert {
    Fvar,
    Family(Typed),
    App(Box<ApartInert>),
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartInert
pub fn apart_inert(stage: &Context, e: &Expr, t: &ApartInert) -> Check {
    const J: &str = "ApartInert";
    match (t, e) {
        (ApartInert::Fvar, Expr::FVar(..)) => Ok(()),
        (ApartInert::Family(ty), Expr::Const(n, _)) if *n < crate::MOTIVE => {
            need(
                stage
                    .env
                    .const_type_at(*n, ty.arity, &ty.template, ty.provider),
                J,
                "family",
                "typed",
            )?;
            need(stage.decls.is_ind.at(*n), J, "family", "inductiveSlot")
        }
        (ApartInert::App(head), Expr::App(f, _)) => apart_inert(stage, f, head),
        (ApartInert::Fvar, _) => need(false, J, "fvar", "conclusion"),
        (ApartInert::Family(_), _) => need(false, J, "family", "conclusion"),
        (ApartInert::App(_), _) => need(false, J, "app", "conclusion"),
    }
}

/// fv/Spec/Rules/Families/NestedPublicApartness.lean DirectApart
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirectApart {
    Fvars,
    Consts,
    FvarConst,
    ConstFvar,
    FvarApp,
    AppFvar,
    ConstApp,
    AppConst,
    Lengths,
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean DirectApart
pub fn direct_apart(x: &Expr, y: &Expr, t: DirectApart) -> Check {
    const J: &str = "DirectApart";
    use DirectApart as D;
    use Expr::{App, Const, FVar};
    match (t, x, y) {
        (D::Fvars, FVar(i, _), FVar(k, _)) => need(i != k, J, "fvars", "different"),
        (D::Consts, Const(c, _), Const(c2, _)) => need(c != c2, J, "consts", "different"),
        (D::FvarConst, FVar(..), Const(..))
        | (D::ConstFvar, Const(..), FVar(..))
        | (D::FvarApp, FVar(..), App(..))
        | (D::AppFvar, App(..), FVar(..))
        | (D::ConstApp, Const(..), App(..))
        | (D::AppConst, App(..), Const(..)) => Ok(()),
        (D::Lengths, App(..), App(..)) => need(
            expr::get_app_args(x).len() != expr::get_app_args(y).len(),
            J,
            "lengths",
            "different",
        ),
        (t, ..) => need(false, J, direct_rule(t), "conclusion"),
    }
}

fn direct_rule(t: DirectApart) -> &'static str {
    match t {
        DirectApart::Fvars => "fvars",
        DirectApart::Consts => "consts",
        DirectApart::FvarConst => "fvarConst",
        DirectApart::ConstFvar => "constFvar",
        DirectApart::FvarApp => "fvarApp",
        DirectApart::AppFvar => "appFvar",
        DirectApart::ConstApp => "constApp",
        DirectApart::AppConst => "appConst",
        DirectApart::Lengths => "lengths",
    }
}

/// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartPairAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ApartPairAt {
    pub left: ApartInert,
    pub right: ApartInert,
    pub u: Level,
    pub left_typed: InferAt,
    pub v: Level,
    pub right_typed: InferAt,
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartPairAt
pub fn apart_pair_at(at: At, d: Nat, x: &Expr, y: &Expr, t: &ApartPairAt) -> Check {
    const J: &str = "ApartPairAt";
    apart_inert(at.stage, x, &t.left)?;
    apart_inert(at.stage, y, &t.right)?;
    need(x != y, J, "", "different")?;
    infer_at(at, d, x, &Expr::Sort(t.u.clone()), &t.left_typed)?;
    infer_at(at, d, y, &Expr::Sort(t.v.clone()), &t.right_typed)?;
    need(
        non_proof_head(at.view, x) || non_proof_head(at.view, y),
        J,
        "",
        "nonProof",
    )
}

/// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartHeadData: the head's type, the type's
/// sort and the two inferences.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ApartHeadData {
    pub ty: Expr,
    pub u: Level,
    pub head: InferAt,
    pub sort: InferAt,
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartHeadData
pub fn apart_head_data(at: At, d: Nat, head: &Expr, t: &ApartHeadData) -> Check {
    const J: &str = "ApartHeadData";
    infer_at(at, d, head, &t.ty, &t.head)?;
    need(ends_in_sort(&t.ty), J, "", "endsInSort")?;
    infer_at(at, d, &t.ty, &Expr::Sort(t.u.clone()), &t.sort)?;
    need(
        level::is_equiv(&t.u, &Level::Zero) == Some(false),
        J,
        "",
        "nonProp",
    )
}

/// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartHeadsAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ApartHeadsAt {
    pub left: ApartInert,
    pub right: ApartInert,
    pub direct: DirectApart,
    pub left_data: ApartHeadData,
    pub right_data: ApartHeadData,
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartHeadsAt
pub fn apart_heads_at(at: At, d: Nat, x: &Expr, y: &Expr, t: &ApartHeadsAt) -> Check {
    const J: &str = "ApartHeadsAt";
    apart_inert(at.stage, x, &t.left)?;
    apart_inert(at.stage, y, &t.right)?;
    need(x != y, J, "", "different")?;
    direct_apart(x, y, t.direct)?;
    need(
        non_proof_head(at.view, x) || non_proof_head(at.view, y),
        J,
        "",
        "nonProof",
    )?;
    apart_head_data(at, d, x, &t.left_data)?;
    apart_head_data(at, d, y, &t.right_data)
}

/// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ApartAt {
    Direct(Box<ApartPairAt>, DirectApart),
    Spine(Box<ApartPairAt>, Box<ApartArgsAt>),
    Heads(Box<ApartPairAt>, Box<ApartHeadsAt>),
}

/// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartArgsAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ApartArgsAt {
    Here(ApartAt),
    Skip(LevelShape, Box<ApartArgsAt>),
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartAt
pub fn apart_at(at: At, d: Nat, x: &Expr, y: &Expr, t: &ApartAt) -> Check {
    super::observe::judge(super::observe::Seen::Apart { at, d, x, y, t }, || {
        apart_at_unobserved(at, d, x, y, t)
    })
}

fn apart_at_unobserved(at: At, d: Nat, x: &Expr, y: &Expr, t: &ApartAt) -> Check {
    const J: &str = "ApartAt";
    match t {
        ApartAt::Direct(pair, shape) => {
            apart_pair_at(at, d, x, y, pair)?;
            direct_apart(x, y, *shape)
        }
        ApartAt::Spine(pair, args) => {
            apart_pair_at(at, d, x, y, pair)?;
            need(
                expr::get_app_fn(x) == expr::get_app_fn(y),
                J,
                "spine",
                "heads",
            )?;
            let (xs, ys) = (expr::get_app_args(x), expr::get_app_args(y));
            need(xs.len() == ys.len(), J, "spine", "lengths")?;
            apart_args_at(at, d, &xs, &ys, args)
        }
        ApartAt::Heads(pair, atoms) => {
            if !matches!((x, y), (Expr::App(..), Expr::App(..))) {
                return need(false, J, "heads", "conclusion");
            }
            apart_pair_at(at, d, x, y, pair)?;
            need(
                expr::get_app_args(x).len() == expr::get_app_args(y).len(),
                J,
                "heads",
                "lengths",
            )?;
            apart_heads_at(at, d, expr::get_app_fn(x), expr::get_app_fn(y), atoms)
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicApartness.lean ApartArgsAt
pub fn apart_args_at(at: At, d: Nat, xs: &[Expr], ys: &[Expr], t: &ApartArgsAt) -> Check {
    const J: &str = "ApartArgsAt";
    let (Some((a, as_)), Some((b, bs))) = (xs.split_first(), ys.split_first()) else {
        let r = match t {
            ApartArgsAt::Here(_) => "here",
            ApartArgsAt::Skip(..) => "skip",
        };
        return Err(PremiseId::J(J, r, "conclusion"));
    };
    match t {
        ApartArgsAt::Here(apart) => apart_at(at, d, a, b, apart),
        ApartArgsAt::Skip(same, rest) => {
            level_shape(a, b, same)?;
            apart_args_at(at, d, as_, bs, rest)
        }
    }
}
