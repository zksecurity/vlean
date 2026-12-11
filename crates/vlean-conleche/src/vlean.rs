//! The vlean-side terms the nested rule is stated over (`fv/Spec/Rules/Term.lean`), their
//! bounds, and con-leche's declared names (`ConLeche/Kernel/Name.lean`), which the rule reads
//! separately from the positional encoding.

use std::rc::Rc;

use crate::expr::NatLit;
use crate::{add, sub, Nat};

/// fv/Spec/Rules/Term.lean Level
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Level {
    Zero,
    Param(Nat),
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
}

/// fv/Spec/Rules/Term.lean Expr
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Expr {
    BVar(Nat),
    FVar(Nat, Rc<Expr>),
    Sort(Level),
    Const(Nat, Vec<Level>),
    App(Rc<Expr>, Rc<Expr>),
    Lam(Rc<Expr>, Rc<Expr>),
    Pi(Rc<Expr>, Rc<Expr>),
    LetE(Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Proj(Nat, Nat, Rc<Expr>),
    NatLit(NatLit),
    StrLit(String),
}

// fv/Spec/Rules/Term.lean Expr.lbr
pub fn lbr(e: &Expr) -> Nat {
    match e {
        Expr::BVar(i) => add(*i, 1),
        Expr::FVar(..) | Expr::Sort(_) | Expr::Const(..) | Expr::NatLit(_) | Expr::StrLit(_) => 0,
        Expr::App(f, x) => lbr(f).max(lbr(x)),
        Expr::Lam(a, b) | Expr::Pi(a, b) => lbr(a).max(sub(lbr(b), 1)),
        Expr::LetE(t, v, b) => lbr(t).max(lbr(v).max(sub(lbr(b), 1))),
        Expr::Proj(_, _, t) => lbr(t),
    }
}

// fv/Spec/Rules/Term.lean Expr.fvb
pub fn fvb(e: &Expr) -> Nat {
    match e {
        Expr::FVar(d, _) => add(*d, 1),
        Expr::BVar(_) | Expr::Sort(_) | Expr::Const(..) | Expr::NatLit(_) | Expr::StrLit(_) => 0,
        Expr::App(a, b) | Expr::Lam(a, b) | Expr::Pi(a, b) => fvb(a).max(fvb(b)),
        Expr::LetE(t, v, b) => fvb(t).max(fvb(v).max(fvb(b))),
        Expr::Proj(_, _, t) => fvb(t),
    }
}

// fv/Spec/Rules/LevelConstruction.lean lpb
pub fn lpb(u: &Level) -> Nat {
    match u {
        Level::Zero => 0,
        Level::Param(i) => add(*i, 1),
        Level::Succ(u) => lpb(u),
        Level::Max(u, v) | Level::IMax(u, v) => lpb(u).max(lpb(v)),
    }
}

// fv/Spec/Rules/Substitution.lean exprLpb
pub fn expr_lpb(e: &Expr) -> Nat {
    match e {
        Expr::BVar(_) | Expr::NatLit(_) | Expr::StrLit(_) => 0,
        Expr::FVar(_, t) | Expr::Proj(_, _, t) => expr_lpb(t),
        Expr::Sort(u) => lpb(u),
        Expr::Const(_, us) => us.iter().rev().fold(0, |b, u| lpb(u).max(b)),
        Expr::App(a, b) | Expr::Lam(a, b) | Expr::Pi(a, b) => expr_lpb(a).max(expr_lpb(b)),
        Expr::LetE(t, v, b) => expr_lpb(t).max(expr_lpb(v).max(expr_lpb(b))),
    }
}

// fv/Spec/Rules/Families/NestedLiteral.lean Syntax
pub fn syntax(arity: Nat, e: &Expr) -> bool {
    lbr(e) == 0 && fvb(e) == 0 && expr_lpb(e) <= arity
}

// fv/Spec/Rules/Families/Opening.lean apps
pub fn apps(head: Expr, xs: &[Expr]) -> Expr {
    xs.iter()
        .fold(head, |f, x| Expr::App(Rc::new(f), Rc::new(x.clone())))
}

// fv/Spec/Rules/Families/Opening.lean universes
pub fn universes(n: Nat, shift: Nat) -> Vec<Level> {
    (0..n).map(|i| Level::Param(add(shift, i))).collect()
}

/// ConLeche/Kernel/Name.lean Name: a declared name, compared structurally.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum DeclName {
    Anonymous,
    Str(Rc<DeclName>, String),
    Num(Rc<DeclName>, Nat),
}

impl DeclName {
    /// `n.str s`.
    pub fn str(&self, s: &str) -> DeclName {
        DeclName::Str(Rc::new(self.clone()), s.to_string())
    }

    /// `n.num k`.
    pub fn num(&self, k: Nat) -> DeclName {
        DeclName::Num(Rc::new(self.clone()), k)
    }

    /// The name with the dotted string components `parts`, e.g. `["Lean", "Syntax"]`.
    pub fn of(parts: &[&str]) -> DeclName {
        parts.iter().fold(DeclName::Anonymous, |n, s| n.str(s))
    }
}
