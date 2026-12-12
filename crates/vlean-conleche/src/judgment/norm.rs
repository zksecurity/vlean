//! Head reduction, inert and rigid terms and normal forms
//! (`fv/Spec/Rules/Families/NestedPublicNormalization.lean`, `NestedLiteral.lean`,
//! `NestedPublicWalk.lean` `RawInert`).

use super::{need, At, Check};
use crate::context::{Context, SlotKind};
use crate::env::{ConstantInfo, ConstantVal, Env, ReducibilityHint};
use crate::expr::{self, Expr};
use crate::layout::encode;
use crate::level::Level;
use crate::vlean::Expr as VExpr;
use crate::{len, Name, Nat};

/// The head and arguments of a vlean term (`fv/Spec/Rules/Substitution.lean` `Spine`, which
/// relates each term to exactly this decomposition).
pub fn vspine(e: &VExpr) -> (&VExpr, Vec<&VExpr>) {
    match e {
        VExpr::App(f, a) => {
            let (h, mut args) = vspine(f);
            args.push(a);
            (h, args)
        }
        _ => (e, vec![]),
    }
}

/// fv/Spec/Rules/Families/NestedPublicNormalization.lean HeadReduction
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum HeadReduction {
    Refl,
    Beta,
    Zeta,
    /// The reduction of the function.
    App(Box<HeadReduction>),
    /// The middle term, then the two reductions.
    Trans(Expr, Box<HeadReduction>, Box<HeadReduction>),
}

const HR: &str = "HeadReduction";

// fv/Spec/Rules/Families/NestedPublicNormalization.lean HeadReduction
pub fn head_reduction(e: &Expr, nf: &Expr, t: &HeadReduction) -> Check {
    match t {
        HeadReduction::Refl => need(e == nf, HR, "refl", "conclusion"),
        HeadReduction::Beta => match e {
            Expr::App(f, a) => match &**f {
                Expr::Lam(_, body) => need(
                    *nf == expr::instantiate1(body, a, 0),
                    HR,
                    "beta",
                    "conclusion",
                ),
                _ => need(false, HR, "beta", "conclusion"),
            },
            _ => need(false, HR, "beta", "conclusion"),
        },
        HeadReduction::Zeta => match e {
            Expr::LetE(_, v, body) => need(
                *nf == expr::instantiate1(body, v, 0),
                HR,
                "zeta",
                "conclusion",
            ),
            _ => need(false, HR, "zeta", "conclusion"),
        },
        HeadReduction::App(step) => match (e, nf) {
            (Expr::App(f, a), Expr::App(g, a2)) if a == a2 => head_reduction(f, g, step),
            _ => need(false, HR, "app", "conclusion"),
        },
        HeadReduction::Trans(b, first, rest) => {
            head_reduction(e, b, first)?;
            head_reduction(b, nf, rest)
        }
    }
}

/// The type fact a family or constant head carries: `stage.1.constType i arity template provider`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Typed {
    pub arity: Nat,
    pub provider: Nat,
    pub template: VExpr,
}

/// fv/Spec/Rules/Families/NestedLiteral.lean Inert
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Inert {
    Sort,
    Pi,
    Lam,
    Fvar,
    Family(Typed),
    Constant(Typed),
}

/// The constant head `i` of a vlean spine, or `None`.
fn const_head(r: &VExpr) -> Option<Nat> {
    match vspine(r).0 {
        VExpr::Const(i, _) => Some(*i),
        _ => None,
    }
}

// fv/Spec/Rules/Families/NestedLiteral.lean Inert
pub fn inert(stage: &Context, r: &VExpr, t: &Inert) -> Check {
    const J: &str = "Inert";
    match t {
        Inert::Sort => need(matches!(r, VExpr::Sort(_)), J, "sort", "conclusion"),
        Inert::Pi => need(matches!(r, VExpr::Pi(..)), J, "pi", "conclusion"),
        Inert::Lam => need(matches!(r, VExpr::Lam(..)), J, "lam", "conclusion"),
        Inert::Fvar => need(matches!(vspine(r).0, VExpr::FVar(..)), J, "fvar", "spine"),
        Inert::Family(ty) => {
            let i = const_head(r).ok_or(crate::premise::PremiseId::J(J, "family", "spine"))?;
            typed(stage, i, ty, J, "family")?;
            need(stage.decls.is_ind.at(i), J, "family", "inductiveSlot")
        }
        Inert::Constant(ty) => {
            let i = const_head(r).ok_or(crate::premise::PremiseId::J(J, "constant", "spine"))?;
            typed(stage, i, ty, J, "constant")?;
            let k = stage.env.kind.at(i);
            need(
                k == SlotKind::AxiomSlot || k == SlotKind::OpaqueSlot,
                J,
                "constant",
                "stuck",
            )?;
            need(!stage.env.eliminator.at(i), J, "constant", "noEliminator")?;
            need(stage.env.nat_op_class.at(i) == 0, J, "constant", "noNatOp")
        }
    }
}

fn typed(stage: &Context, i: Nat, t: &Typed, j: &'static str, r: &'static str) -> Check {
    need(
        stage.env.const_type_at(i, t.arity, &t.template, t.provider),
        j,
        r,
        "typed",
    )
}

/// fv/Spec/Rules/Families/NestedPublicNormalization.lean RigidTerm
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RigidTerm {
    Pi,
    Fvar,
    Family(Typed),
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean RigidTerm
pub fn rigid_term(stage: &Context, r: &VExpr, t: &RigidTerm) -> Check {
    const J: &str = "RigidTerm";
    match t {
        RigidTerm::Pi => need(matches!(r, VExpr::Pi(..)), J, "pi", "conclusion"),
        RigidTerm::Fvar => need(matches!(vspine(r).0, VExpr::FVar(..)), J, "fvar", "spine"),
        RigidTerm::Family(ty) => {
            let i = const_head(r).ok_or(crate::premise::PremiseId::J(J, "family", "spine"))?;
            typed(stage, i, ty, J, "family")?;
            need(stage.decls.is_ind.at(i), J, "family", "inductiveSlot")
        }
    }
}

/// fv/Spec/Rules/Families/NestedPublicWalk.lean RawInert: the raw term and its `Inert` tree.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RawInert {
    pub raw: VExpr,
    pub inert: Inert,
}

// fv/Spec/Rules/Families/NestedPublicWalk.lean RawInert
pub fn raw_inert(stage: &Context, ps: &[Name], e: &Expr, t: &RawInert) -> Check {
    need(encode(ps, &t.raw) == *e, "RawInert", "", "encode")?;
    inert(stage, &t.raw, &t.inert)
}

/// fv/Spec/Rules/Families/NestedPublicNormalization.lean EncodedRigid: the raw term and its
/// `RigidTerm` tree.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct EncodedRigid {
    pub raw: VExpr,
    pub rigid: RigidTerm,
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean EncodedRigid
pub fn encoded_rigid(stage: &Context, ps: &[Name], e: &Expr, t: &EncodedRigid) -> Check {
    const J: &str = "EncodedRigid";
    need(expr::loose_bvars_bounded(0, e), J, "", "looseBVarsBounded")?;
    need(encode(ps, &t.raw) == *e, J, "", "encode")?;
    rigid_term(stage, &t.raw, &t.rigid)
}

/// fv/Spec/Rules/Families/NestedPublicNormalization.lean HeadNormalAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HeadNormal {
    pub red: HeadReduction,
    pub inert: RawInert,
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean HeadNormalAt
pub fn head_normal(stage: &Context, ps: &[Name], e: &Expr, nf: &Expr, t: &HeadNormal) -> Check {
    super::observe::judge(
        super::observe::Seen::HeadNormal {
            stage,
            ps,
            e,
            nf,
            t,
        },
        || head_normal_unobserved(stage, ps, e, nf, t),
    )
}

fn head_normal_unobserved(
    stage: &Context,
    ps: &[Name],
    e: &Expr,
    nf: &Expr,
    t: &HeadNormal,
) -> Check {
    head_reduction(e, nf, &t.red)?;
    raw_inert(stage, ps, nf, &t.inert)
}

/// fv/Spec/Rules/Families/NestedPublicNormalization.lean DefinitionPath
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DefinitionPath {
    Stop {
        steps: HeadReduction,
        rigid: EncodedRigid,
    },
    Delta {
        h: Expr,
        steps: HeadReduction,
        c: Name,
        us: Vec<Level>,
        args: Vec<Expr>,
        cv: ConstantVal,
        value: Expr,
        hint: ReducibilityHint,
        rest: Box<DefinitionPath>,
    },
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean DefinitionPath
pub fn definition_path(
    stage: &Context,
    ps: &[Name],
    view: &Env,
    n: Nat,
    e: &Expr,
    nf: &Expr,
    t: &DefinitionPath,
) -> Check {
    const J: &str = "DefinitionPath";
    match t {
        DefinitionPath::Stop { steps, rigid } => {
            need(n == 0, J, "stop", "conclusion")?;
            head_reduction(e, nf, steps)?;
            encoded_rigid(stage, ps, nf, rigid)
        }
        DefinitionPath::Delta {
            h,
            steps,
            c,
            us,
            args,
            cv,
            value,
            hint,
            rest,
        } => {
            need(n >= 1, J, "delta", "conclusion")?;
            head_reduction(e, h, steps)?;
            need(
                *h == expr::mk_app_n(Expr::Const(*c, us.clone()), args),
                J,
                "delta",
                "head",
            )?;
            need(
                view.find(*c)
                    == Some(ConstantInfo::DefnInfo(
                        cv.clone(),
                        value.clone(),
                        hint.clone(),
                    )),
                J,
                "delta",
                "stored",
            )?;
            need(us.len() == cv.level_params.len(), J, "delta", "arity")?;
            let next = expr::mk_app_n(
                expr::instantiate_level_params(&cv.level_params, us, value),
                args,
            );
            definition_path(stage, ps, view, n - 1, &next, nf, rest)
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean normalizationLimit
pub const NORMALIZATION_LIMIT: Nat = 4096;

/// fv/Spec/Rules/Families/NestedPublicNormalization.lean NormalAt
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NormalAt {
    Head(HeadNormal),
    Path(Nat, DefinitionPath),
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean NormalAt
pub fn normal_at(at: At, e: &Expr, nf: &Expr, t: &NormalAt) -> Check {
    super::observe::judge(super::observe::Seen::Normal { at, e, nf, t }, || {
        normal_at_unobserved(at, e, nf, t)
    })
}

fn normal_at_unobserved(at: At, e: &Expr, nf: &Expr, t: &NormalAt) -> Check {
    match t {
        NormalAt::Head(h) => head_normal(at.stage, at.ps, e, nf, h),
        NormalAt::Path(n, p) => {
            need(*n <= NORMALIZATION_LIMIT, "NormalAt", "", "limit")?;
            definition_path(at.stage, at.ps, at.view, *n, e, nf, p)
        }
    }
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean endsInSort
pub fn ends_in_sort(e: &Expr) -> bool {
    match e {
        Expr::Sort(_) => true,
        Expr::ForallE(_, body) => ends_in_sort(body),
        _ => false,
    }
}

// fv/Spec/Rules/Families/NestedPublicNormalization.lean nonProofHead
pub fn non_proof_head(view: &Env, e: &Expr) -> bool {
    match e {
        Expr::Sort(_) | Expr::ForallE(..) | Expr::Lit(_) => true,
        Expr::FVar(_, ty) => ends_in_sort(ty),
        Expr::Const(c, us) => match view.find(*c) {
            Some(ci) => {
                let cv = ci.to_constant_val();
                len(us.len()) == len(cv.level_params.len()) && ends_in_sort(&cv.ty)
            }
            None => false,
        },
        Expr::App(f, _) => non_proof_head(view, f),
        Expr::Lam(_, body) | Expr::LetE(_, _, body) => non_proof_head(view, body),
        Expr::BVar(_) | Expr::Proj(..) => false,
    }
}
