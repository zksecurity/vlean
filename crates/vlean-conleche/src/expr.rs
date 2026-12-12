//! Expressions and the expression operations the nested premises mention
//! (`Kernel/Expr.lean`, `Kernel/ExprOps.lean`, `Kernel/CoreDefs.lean`, and the term helpers of
//! `Kernel/Inductives/`).

use std::rc::Rc;

use crate::env::ConstantVal;
use crate::level::{self, Level};
use crate::{add, len, pos, sub, Name, Nat};

/// A natural-number literal: little-endian 32-bit limbs with no trailing zero limb, so that
/// structural equality is numeric equality.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct NatLit(Vec<u32>);

impl NatLit {
    pub fn from_u128(mut n: u128) -> NatLit {
        let mut limbs = Vec::new();
        while n != 0 {
            limbs.push(n as u32);
            n >>= 32;
        }
        NatLit(limbs)
    }

    pub fn limbs(&self) -> &[u32] {
        &self.0
    }
}

/// `Kernel/Expr.lean` `Literal`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Literal {
    NatVal(NatLit),
    StrVal(String),
}

/// `Kernel/Expr.lean` `Expr`; equality is structural, fvar annotations included, as con-leche's
/// `BEq Expr` (`Expr.beq`, `decide (a = b)`) is.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Expr {
    BVar(Nat),
    FVar(Nat, Rc<Expr>),
    Sort(Level),
    Const(Name, Vec<Level>),
    App(Rc<Expr>, Rc<Expr>),
    Lam(Rc<Expr>, Rc<Expr>),
    ForallE(Rc<Expr>, Rc<Expr>),
    LetE(Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Lit(Literal),
    Proj(Name, Nat, Rc<Expr>),
}

/// `Inhabited Expr`: the first constructor, `bvar 0`.
impl Default for Expr {
    fn default() -> Expr {
        Expr::BVar(0)
    }
}

pub fn bvar(i: Nat) -> Expr {
    Expr::BVar(i)
}

pub fn fvar(i: Nat, ty: Expr) -> Expr {
    Expr::FVar(i, Rc::new(ty))
}

pub fn sort(u: Level) -> Expr {
    Expr::Sort(u)
}

pub fn cnst(n: Name, us: Vec<Level>) -> Expr {
    Expr::Const(n, us)
}

pub fn app(f: Expr, a: Expr) -> Expr {
    Expr::App(Rc::new(f), Rc::new(a))
}

pub fn lam(ty: Expr, body: Expr) -> Expr {
    Expr::Lam(Rc::new(ty), Rc::new(body))
}

pub fn pi(ty: Expr, body: Expr) -> Expr {
    Expr::ForallE(Rc::new(ty), Rc::new(body))
}

pub fn let_e(ty: Expr, val: Expr, body: Expr) -> Expr {
    Expr::LetE(Rc::new(ty), Rc::new(val), Rc::new(body))
}

pub fn proj(s: Name, i: Nat, e: Expr) -> Expr {
    Expr::Proj(s, i, Rc::new(e))
}

/// `sort zero`, the placeholder annotation and the `dropVars` filler.
pub fn sort0() -> Expr {
    Expr::Sort(Level::Zero)
}

/// Rebuilds `e` with its direct subterms mapped: `f` at the binder depth of the node, `g` one
/// binder deeper. Every leaf is returned unchanged. The traversals below that treat each node
/// kind alike are written through it; their leaf cases stay explicit.
fn map_children(e: &Expr, f: &mut dyn FnMut(&Expr, bool) -> Expr) -> Expr {
    match e {
        Expr::App(a, b) => app(f(a, false), f(b, false)),
        Expr::Lam(ty, body) => lam(f(ty, false), f(body, true)),
        Expr::ForallE(ty, body) => pi(f(ty, false), f(body, true)),
        Expr::LetE(ty, val, body) => let_e(f(ty, false), f(val, false), f(body, true)),
        Expr::Proj(s, i, x) => proj(*s, *i, f(x, false)),
        _ => e.clone(),
    }
}

/// The direct subterms of `e`, each with whether it lies under one more binder. fvar annotations
/// are not subterms here.
fn children(e: &Expr) -> Vec<(&Expr, bool)> {
    match e {
        Expr::App(a, b) => vec![(a, false), (b, false)],
        Expr::Lam(ty, body) | Expr::ForallE(ty, body) => vec![(ty, false), (body, true)],
        Expr::LetE(ty, val, body) => vec![(ty, false), (val, false), (body, true)],
        Expr::Proj(_, _, x) => vec![(x, false)],
        _ => vec![],
    }
}

// Kernel/ExprOps.lean Expr.instantiate1
pub fn instantiate1(e: &Expr, v: &Expr, d: Nat) -> Expr {
    match e {
        Expr::BVar(i) => {
            if *i == d {
                v.clone()
            } else if *i > d {
                bvar(sub(*i, 1))
            } else {
                bvar(*i)
            }
        }
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => e.clone(),
        _ => map_children(e, &mut |x, under| instantiate1(x, v, add(d, under as Nat))),
    }
}

// Kernel/ExprOps.lean Expr.looseBVarsBounded
pub fn loose_bvars_bounded(k: Nat, e: &Expr) -> bool {
    match e {
        Expr::BVar(i) => *i < k,
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => true,
        _ => children(e)
            .into_iter()
            .all(|(x, under)| loose_bvars_bounded(add(k, under as Nat), x)),
    }
}

// Kernel/ExprOps.lean Expr.hasFvar
pub fn has_fvar(e: &Expr) -> bool {
    match e {
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => false,
        Expr::FVar(..) => true,
        _ => children(e).into_iter().any(|(x, _)| has_fvar(x)),
    }
}

// Kernel/ExprOps.lean Expr.bvarBound
pub fn bvar_bound(e: &Expr) -> Nat {
    match e {
        Expr::BVar(i) => add(*i, 1),
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => 0,
        Expr::App(f, a) => bvar_bound(f).max(bvar_bound(a)),
        Expr::Lam(ty, body) | Expr::ForallE(ty, body) => {
            bvar_bound(ty).max(bvar_bound(body).saturating_sub(1))
        }
        Expr::LetE(ty, val, body) => bvar_bound(ty)
            .max(bvar_bound(val))
            .max(bvar_bound(body).saturating_sub(1)),
        Expr::Proj(_, _, x) => bvar_bound(x),
    }
}

// Kernel/ExprOps.lean Expr.fvarRange
pub fn fvar_range(e: &Expr) -> Nat {
    match e {
        Expr::FVar(idx, _) => add(*idx, 1),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => 0,
        _ => children(e)
            .into_iter()
            .map(|(x, _)| fvar_range(x))
            .max()
            .unwrap_or(0),
    }
}

// Kernel/ExprOps.lean Expr.bvarB (equal to `bvarBound` unconditionally, `bvarB_eq`)
pub fn bvar_b(e: &Expr) -> Nat {
    bvar_bound(e)
}

// Kernel/ExprOps.lean Expr.fvarB (equal to `fvarRange` unconditionally, `fvarB_eq`)
pub fn fvar_b(e: &Expr) -> Nat {
    fvar_range(e)
}

// Kernel/ExprOps.lean Expr.instantiateList
pub fn instantiate_list(e: &Expr, vs: &[Expr], d: Nat) -> Expr {
    match e {
        Expr::BVar(j) => {
            let j = *j;
            if j < d {
                bvar(j)
            } else if let Some(k) = pos(sub(j, d)).filter(|k| *k < vs.len()) {
                instantiate_list(&vs[k], &vs[..k], d)
            } else {
                bvar(sub(j, len(vs.len())))
            }
        }
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => e.clone(),
        _ => map_children(e, &mut |x, under| {
            instantiate_list(x, vs, add(d, under as Nat))
        }),
    }
}

// Kernel/ExprOps.lean Expr.liftLooseBVars
pub fn lift_loose_bvars(amount: Nat, c: Nat, e: &Expr) -> Expr {
    match e {
        Expr::BVar(i) => {
            if *i >= c {
                bvar(add(*i, amount))
            } else {
                bvar(*i)
            }
        }
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => e.clone(),
        _ => map_children(e, &mut |x, under| {
            lift_loose_bvars(amount, add(c, under as Nat), x)
        }),
    }
}

// Kernel/ExprOps.lean Expr.instantiateLift
pub fn instantiate_lift(e: &Expr, vs: &[Expr], d: Nat) -> Expr {
    match e {
        Expr::BVar(j) => {
            let j = *j;
            if j < d {
                bvar(j)
            } else if let Some(k) = pos(sub(j, d)).filter(|k| *k < vs.len()) {
                lift_loose_bvars(d, 0, &vs[k])
            } else {
                bvar(sub(j, len(vs.len())))
            }
        }
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => e.clone(),
        _ => map_children(e, &mut |x, under| {
            instantiate_lift(x, vs, add(d, under as Nat))
        }),
    }
}

// Kernel/ExprOps.lean Expr.dropVars
pub fn drop_vars(n: Nat, e: &Expr) -> Expr {
    match n {
        0 => e.clone(),
        _ => drop_vars(sub(n, 1), &instantiate1(e, &sort0(), 0)),
    }
}

// Kernel/ExprOps.lean Expr.abstract1
pub fn abstract1(e: &Expr, d: Nat, k: Nat) -> Expr {
    match e {
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => e.clone(),
        Expr::FVar(idx, _) => {
            if *idx == d {
                bvar(k)
            } else {
                e.clone()
            }
        }
        _ => map_children(e, &mut |x, under| abstract1(x, d, add(k, under as Nat))),
    }
}

/// Kernel/ExprOps.lean Expr.abstractRange. Free-variable annotations are opaque.
pub fn abstract_range(e: &Expr, i: Nat, n: Nat, c: Nat) -> Expr {
    match e {
        Expr::FVar(idx, _) if i <= *idx && *idx < add(i, n) => bvar(add(c, add(i, n) - 1 - idx)),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) | Expr::FVar(..) => {
            e.clone()
        }
        _ => map_children(e, &mut |x, under| {
            abstract_range(x, i, n, add(c, under as Nat))
        }),
    }
}

// Kernel/ExprOps.lean Expr.getAppFn
pub fn get_app_fn(e: &Expr) -> &Expr {
    match e {
        Expr::App(f, _) => get_app_fn(f),
        e => e,
    }
}

// Kernel/ExprOps.lean Expr.getAppArgs
pub fn get_app_args(e: &Expr) -> Vec<Expr> {
    match e {
        Expr::App(f, a) => {
            let mut args = get_app_args(f);
            args.push((**a).clone());
            args
        }
        _ => vec![],
    }
}

// Kernel/ExprOps.lean Expr.mkAppN
pub fn mk_app_n(f: Expr, args: &[Expr]) -> Expr {
    match args.split_first() {
        None => f,
        Some((a, args)) => mk_app_n(app(f, a.clone()), args),
    }
}

// Kernel/ExprOps.lean Expr.stripLams
pub fn strip_lams(k: Nat, e: &Expr) -> Option<(Vec<Expr>, Expr)> {
    match (k, e) {
        (0, e) => Some((vec![], e.clone())),
        (k, Expr::Lam(ty, b)) => strip_lams(sub(k, 1), b).map(|(mut bs, e)| {
            bs.insert(0, (**ty).clone());
            (bs, e)
        }),
        _ => None,
    }
}

// Kernel/ExprOps.lean Expr.stripPis
pub fn strip_pis(k: Nat, e: &Expr) -> Option<(Vec<Expr>, Expr)> {
    match (k, e) {
        (0, e) => Some((vec![], e.clone())),
        (k, Expr::ForallE(ty, b)) => strip_pis(sub(k, 1), b).map(|(mut bs, e)| {
            bs.insert(0, (**ty).clone());
            (bs, e)
        }),
        _ => None,
    }
}

// Kernel/ExprOps.lean Expr.piResult
pub fn pi_result(e: &Expr) -> &Expr {
    match e {
        Expr::ForallE(_, b) => pi_result(b),
        e => e,
    }
}

// Kernel/Inductives/FieldTele.lean Expr.piBinders
pub fn pi_binders(e: &Expr) -> (Vec<Expr>, Expr) {
    match e {
        Expr::ForallE(ty, b) => {
            let (mut bs, e) = pi_binders(b);
            bs.insert(0, (**ty).clone());
            (bs, e)
        }
        e => (vec![], e.clone()),
    }
}

// Kernel/ExprOps.lean Expr.fvarTypeD
pub fn fvar_type_d(e: &Expr) -> Expr {
    match e {
        Expr::FVar(_, ty) => (**ty).clone(),
        e => e.clone(),
    }
}

// Kernel/ExprOps.lean Expr.mentionsAnyConst
pub fn mentions_any_const(names: &[Name], e: &Expr) -> bool {
    match e {
        Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) => false,
        Expr::Const(n, _) => names.contains(n),
        Expr::FVar(_, ty) => mentions_any_const(names, ty),
        Expr::Proj(s, _, x) => names.contains(s) || mentions_any_const(names, x),
        _ => children(e)
            .into_iter()
            .any(|(x, _)| mentions_any_const(names, x)),
    }
}

// Kernel/ExprOps.lean Expr.wscopedB (the Bool form of Verify/Shift.lean WScoped)
pub fn wscoped_b(d: Nat, e: &Expr) -> bool {
    match e {
        Expr::FVar(idx, ty) => *idx < d && wscoped_b(*idx, ty),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => true,
        _ => children(e).into_iter().all(|(x, _)| wscoped_b(d, x)),
    }
}

// Kernel/CoreDefs.lean openPisAtFvars
pub fn open_pis_at_fvars(n: Nat, e: &Expr, i: Nat) -> Option<(Vec<Expr>, Expr)> {
    match (n, e) {
        (0, e) => Some((vec![], e.clone())),
        (n, Expr::ForallE(dom, body)) => {
            let fv = fvar(i, (**dom).clone());
            match open_pis_at_fvars(sub(n, 1), &instantiate1(body, &fv, 0), add(i, 1)) {
                Some((mut fvs, e)) => {
                    fvs.insert(0, fv);
                    Some((fvs, e))
                }
                None => None,
            }
        }
        _ => None,
    }
}

// Kernel/CoreDefs.lean Expr.hasLooseBVarB (equal to Expr.hasLooseBVar, `hasLooseBVarB_eq`)
pub fn has_loose_bvar_b(i: Nat, e: &Expr) -> bool {
    if bvar_b(e) <= i {
        return false;
    }
    match e {
        Expr::BVar(j) => i == *j,
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => false,
        _ => children(e)
            .into_iter()
            .any(|(x, under)| has_loose_bvar_b(add(i, under as Nat), x)),
    }
}

// Kernel/CoreDefs.lean structUsedLater
pub fn struct_used_later(cty: &Expr, n_p: Nat, j: Nat) -> bool {
    match strip_pis(add(add(n_p, j), 1), cty) {
        Some((_, rest)) => has_loose_bvar_b(0, &rest),
        None => false,
    }
}

// Kernel/CoreDefs.lean formerResSort
pub fn former_res_sort(ty: &Expr) -> Option<Level> {
    match pi_result(ty) {
        Expr::Sort(s) => Some(s.clone()),
        _ => None,
    }
}

// Kernel/CoreDefs.lean formerDefHeaded
pub fn former_def_headed(cv: &ConstantVal) -> bool {
    former_res_sort(&cv.ty).is_none()
}

// Kernel/Inductives/Positivity.lean closeTelescope
pub fn close_telescope(doms: &[Expr], i: Nat, body: &Expr) -> Expr {
    match doms.split_first() {
        None => body.clone(),
        Some((dom, bs)) => pi(
            dom.clone(),
            abstract1(&close_telescope(bs, add(i, 1), body), i, 0),
        ),
    }
}

// Kernel/Inductives/GenRec.lean closeLams
pub fn close_lams(doms: &[Expr], i: Nat, body: &Expr) -> Expr {
    match doms.split_first() {
        None => body.clone(),
        Some((dom, bs)) => lam(
            dom.clone(),
            abstract1(&close_lams(bs, add(i, 1), body), i, 0),
        ),
    }
}

// Kernel/Inductives/Positivity.lean Expr.depth
pub fn depth(e: &Expr) -> Nat {
    match e {
        Expr::App(..) | Expr::Lam(..) | Expr::ForallE(..) | Expr::LetE(..) | Expr::Proj(..) => add(
            children(e)
                .into_iter()
                .map(|(x, _)| depth(x))
                .max()
                .unwrap_or(0),
            1,
        ),
        _ => 1,
    }
}

// Kernel/Inductives/Positivity.lean fuelSlack
pub const FUEL_SLACK: Nat = 1024;

// Kernel/Inductives/Positivity.lean whnfWalkFuel
pub fn whnf_walk_fuel(e: &Expr) -> Nat {
    add(depth(e), FUEL_SLACK)
}

// Kernel/Inductives/Positivity.lean Expr.replaceFVars
pub fn replace_fvars(f: &dyn Fn(Nat) -> Option<Expr>, e: &Expr) -> Expr {
    match e {
        Expr::FVar(i, _) => f(*i).unwrap_or_else(|| e.clone()),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::Lit(_) => e.clone(),
        _ => map_children(e, &mut |x, _| replace_fvars(f, x)),
    }
}

// Kernel/Inductives/RecCheck.lean Expr.eraseFVarTys
pub fn erase_fvar_tys(e: &Expr) -> Expr {
    replace_fvars(&|i| Some(fvar(i, sort0())), e)
}

// Kernel/Inductives/Positivity.lean Expr.nestOcc
pub fn nest_occ(names: &[Name], lo: Nat, hi: Nat, e: &Expr) -> bool {
    match e {
        Expr::BVar(_) | Expr::Sort(_) | Expr::Lit(_) => false,
        Expr::FVar(i, _) => lo <= *i && *i < hi,
        Expr::Const(n, _) => names.contains(n),
        _ => children(e)
            .into_iter()
            .any(|(x, _)| nest_occ(names, lo, hi, x)),
    }
}

// Kernel/Inductives/Positivity.lean instPisWith
pub fn inst_pis_with(args: &[Expr], e: &Expr) -> Option<Expr> {
    match (args.split_first(), e) {
        (None, e) => Some(e.clone()),
        (Some((a, args)), Expr::ForallE(_, body)) => inst_pis_with(args, &instantiate1(body, a, 0)),
        _ => None,
    }
}

// Kernel/Inductives/RecCheck.lean targetPiDomsWith
pub fn target_pi_doms_with(xs: &[Expr], e: &Expr) -> Option<Vec<Expr>> {
    match (xs.split_first(), e) {
        (None, _) => Some(vec![]),
        (Some((x, xs)), Expr::ForallE(d, b)) => target_pi_doms_with(xs, &instantiate1(b, x, 0))
            .map(|mut ds| {
                ds.insert(0, (**d).clone());
                ds
            }),
        _ => None,
    }
}

// Kernel/Inductives/RecCheck.lean Expr.abstractPrefix
pub fn abstract_prefix(k: Nat, c: Nat, e: &Expr) -> Expr {
    match k {
        0 => e.clone(),
        _ => abstract_prefix(sub(k, 1), add(c, 1), &abstract1(e, sub(k, 1), c)),
    }
}

// Kernel/Level.lean Expr.instantiateLevelParams
pub fn instantiate_level_params(ks: &[Name], us: &[Level], e: &Expr) -> Expr {
    match e {
        Expr::BVar(_) | Expr::Lit(_) => e.clone(),
        Expr::FVar(idx, ty) => fvar(*idx, instantiate_level_params(ks, us, ty)),
        Expr::Sort(u) => sort(level::subst(ks, us, u)),
        Expr::Const(n, vs) => cnst(*n, vs.iter().map(|v| level::subst(ks, us, v)).collect()),
        _ => map_children(e, &mut |x, _| instantiate_level_params(ks, us, x)),
    }
}

// Kernel/Level.lean Expr.allLevelParamsDefined
pub fn all_level_params_defined(params: &[Name], e: &Expr) -> bool {
    match e {
        Expr::BVar(_) | Expr::Lit(_) => true,
        Expr::FVar(_, t) => all_level_params_defined(params, t),
        Expr::Sort(u) => level::all_params_defined(params, u),
        Expr::Const(_, us) => us.iter().all(|u| level::all_params_defined(params, u)),
        _ => children(e)
            .into_iter()
            .all(|(x, _)| all_level_params_defined(params, x)),
    }
}

// Kernel/Inductives/IotaRead.lean Expr.lvlEq
pub fn lvl_eq(a: &Expr, b: &Expr) -> bool {
    a == b
        || match (a, b) {
            (Expr::Sort(u), Expr::Sort(v)) => level::is_equiv(u, v) == Some(true),
            (Expr::Const(n, us), Expr::Const(m, vs)) => {
                n == m && level::is_equiv_list(us, vs) == Some(true)
            }
            (Expr::App(f, a), Expr::App(g, b)) => lvl_eq(f, g) && lvl_eq(a, b),
            (Expr::Lam(t, b), Expr::Lam(t2, b2)) => lvl_eq(t, t2) && lvl_eq(b, b2),
            (Expr::ForallE(t, b), Expr::ForallE(t2, b2)) => lvl_eq(t, t2) && lvl_eq(b, b2),
            (Expr::LetE(t, v, b), Expr::LetE(t2, v2, b2)) => {
                lvl_eq(t, t2) && lvl_eq(v, v2) && lvl_eq(b, b2)
            }
            (Expr::Proj(s, i, e), Expr::Proj(s2, i2, e2)) => s == s2 && i == i2 && lvl_eq(e, e2),
            _ => false,
        }
}

// Kernel/Inductives/IotaRead.lean listRel
pub fn list_rel<A, B>(r: &dyn Fn(&A, &B) -> bool, xs: &[A], ys: &[B]) -> bool {
    match (xs.split_first(), ys.split_first()) {
        (None, None) => true,
        (Some((a, xs)), Some((b, ys))) => r(a, b) && list_rel(r, xs, ys),
        _ => false,
    }
}
