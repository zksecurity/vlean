//! Universe levels and their decision procedure (`Kernel/Level.lean`).

use crate::{add, int_add, sub, Name};

/// `Kernel/Expr.lean` `Level`; equality is structural, as con-leche's `BEq Level` is.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Level {
    Zero,
    Succ(Box<Level>),
    Max(Box<Level>, Box<Level>),
    IMax(Box<Level>, Box<Level>),
    Param(Name),
}

pub fn succ(l: Level) -> Level {
    Level::Succ(Box::new(l))
}

pub fn max(l: Level, r: Level) -> Level {
    Level::Max(Box::new(l), Box::new(r))
}

pub fn imax(l: Level, r: Level) -> Level {
    Level::IMax(Box::new(l), Box::new(r))
}

pub fn param(n: Name) -> Level {
    Level::Param(n)
}

// Kernel/Level.lean Level.subst
pub fn subst(ks: &[Name], vs: &[Level], l: &Level) -> Level {
    match l {
        Level::Zero => Level::Zero,
        Level::Succ(l) => succ(subst(ks, vs, l)),
        Level::Max(l, r) => max(subst(ks, vs, l), subst(ks, vs, r)),
        Level::IMax(l, r) => imax(subst(ks, vs, l), subst(ks, vs, r)),
        Level::Param(n) => subst_go(ks, vs, *n),
    }
}

// Kernel/Level.lean Level.subst.go
pub fn subst_go(ks: &[Name], vs: &[Level], n: Name) -> Level {
    match (ks.split_first(), vs.split_first()) {
        (Some((k, ks)), Some((v, vs))) => {
            if *k == n {
                v.clone()
            } else {
                subst_go(ks, vs, n)
            }
        }
        _ => Level::Param(n),
    }
}

// Kernel/Level.lean Level.allParamsDefined
pub fn all_params_defined(params: &[Name], l: &Level) -> bool {
    match l {
        Level::Zero => true,
        Level::Succ(l) => all_params_defined(params, l),
        Level::Max(l, r) | Level::IMax(l, r) => {
            all_params_defined(params, l) && all_params_defined(params, r)
        }
        Level::Param(n) => params.contains(n),
    }
}

// Kernel/Level.lean Level.isNeverZero
pub fn is_never_zero(l: &Level) -> bool {
    match l {
        Level::Zero => false,
        Level::Param(_) => false,
        Level::Succ(_) => true,
        Level::Max(l, r) => is_never_zero(l) || is_never_zero(r),
        Level::IMax(_, r) => is_never_zero(r),
    }
}

// Kernel/Level.lean Level.combining
pub fn combining(l: Level, r: Level) -> Level {
    match (l, r) {
        (Level::Zero, r) => r,
        (l, Level::Zero) => l,
        (Level::Succ(l), Level::Succ(r)) => succ(combining(*l, *r)),
        (l, r) => max(l, r),
    }
}

// Kernel/Level.lean Level.simplify
pub fn simplify(l: &Level) -> Level {
    match l {
        Level::Zero => Level::Zero,
        Level::Param(n) => Level::Param(*n),
        Level::Succ(l) => succ(simplify(l)),
        Level::Max(l, r) => combining(simplify(l), simplify(r)),
        Level::IMax(l, r) => {
            let ls = simplify(l);
            let rs = simplify(r);
            if ls == Level::Zero || ls == succ(Level::Zero) {
                rs
            } else {
                match rs {
                    Level::Zero => Level::Zero,
                    Level::Succ(_) => combining(ls, rs),
                    _ => imax(ls, rs),
                }
            }
        }
    }
}

// Kernel/Level.lean Level.leqCore
pub fn leq_core(fuel: u64, l: &Level, r: &Level, diff: i64) -> Option<bool> {
    match fuel {
        0 => None,
        _ => {
            let fuel = sub(fuel, 1);
            if *l == Level::Zero && diff >= 0 {
                Some(true)
            } else if *r == Level::Zero && diff < 0 {
                Some(false)
            } else {
                rest(fuel, l, r, diff)
            }
        }
    }
}

// Kernel/Level.lean Level.rest
pub fn rest(fuel: u64, l: &Level, r: &Level, diff: i64) -> Option<bool> {
    match (l, r) {
        (Level::Param(a), Level::Param(x)) => Some(a == x && diff >= 0),
        (Level::Param(_), Level::Zero) => Some(false),
        (Level::Zero, Level::Param(_)) => Some(diff >= 0),
        (Level::Succ(s), _) => leq_core(fuel, s, r, int_add(diff, -1)),
        (_, Level::Succ(s)) => leq_core(fuel, l, s, int_add(diff, 1)),
        (Level::Max(a, b), _) => {
            if leq_core(fuel, a, r, diff)? {
                leq_core(fuel, b, r, diff)
            } else {
                Some(false)
            }
        }
        (Level::Param(_), Level::Max(x, y)) | (Level::Zero, Level::Max(x, y)) => {
            if leq_core(fuel, l, x, diff)? {
                Some(true)
            } else {
                leq_core(fuel, l, y, diff)
            }
        }
        _ => match (l, r) {
            (Level::IMax(a, b), Level::IMax(x, y)) => {
                if a == x && b == y && diff >= 0 {
                    Some(true)
                } else {
                    imax_rules(fuel, l, r, diff)
                }
            }
            _ => imax_rules(fuel, l, r, diff),
        },
    }
}

// Kernel/Level.lean Level.imaxRules
pub fn imax_rules(fuel: u64, l: &Level, r: &Level, diff: i64) -> Option<bool> {
    use Level::{IMax, Max, Param};
    // The six cases in source order; the first that matches decides.
    if let IMax(_, b) = l {
        if let Param(p) = **b {
            return by_cases(fuel, p, l, r, diff);
        }
    }
    if let IMax(_, b) = r {
        if let Param(p) = **b {
            return by_cases(fuel, p, l, r, diff);
        }
    }
    if let IMax(a, b) = l {
        if let IMax(x, y) = &**b {
            let l2 = max(
                imax((**a).clone(), (**y).clone()),
                imax((**x).clone(), (**y).clone()),
            );
            return leq_core(fuel, &l2, r, diff);
        }
        if let Max(x, y) = &**b {
            let l2 = max(
                imax((**a).clone(), (**x).clone()),
                imax((**a).clone(), (**y).clone()),
            );
            return leq_core(fuel, &simplify(&l2), r, diff);
        }
    }
    if let IMax(x, b) = r {
        if let IMax(j, k) = &**b {
            let r2 = max(
                imax((**x).clone(), (**k).clone()),
                imax((**j).clone(), (**k).clone()),
            );
            return leq_core(fuel, l, &r2, diff);
        }
        if let Max(j, k) = &**b {
            let r2 = max(
                imax((**x).clone(), (**j).clone()),
                imax((**x).clone(), (**k).clone()),
            );
            return leq_core(fuel, l, &simplify(&r2), diff);
        }
    }
    None
}

// Kernel/Level.lean Level.byCases
pub fn by_cases(fuel: u64, p: Name, l: &Level, r: &Level, diff: i64) -> Option<bool> {
    let l0 = simplify(&subst(&[p], &[Level::Zero], l));
    let r0 = simplify(&subst(&[p], &[Level::Zero], r));
    if leq_core(fuel, &l0, &r0, diff)? {
        let ls = simplify(&subst(&[p], &[succ(param(p))], l));
        let rs = simplify(&subst(&[p], &[succ(param(p))], r));
        leq_core(fuel, &ls, &rs, diff)
    } else {
        Some(false)
    }
}

// Kernel/Level.lean Level.defaultFuel
pub const DEFAULT_FUEL: u64 = 10000;

// Kernel/Level.lean Level.leq
pub fn leq(l: &Level, r: &Level) -> Option<bool> {
    leq_core(DEFAULT_FUEL, &simplify(l), &simplify(r), 0)
}

// Kernel/Level.lean Level.isEquiv
#[allow(clippy::if_same_then_else)] // the source's two fast paths, kept apart
pub fn is_equiv(l: &Level, r: &Level) -> Option<bool> {
    if l == r {
        Some(true)
    } else if simplify(l) == simplify(r) {
        Some(true)
    } else if leq(l, r)? {
        leq(r, l)
    } else {
        Some(false)
    }
}

// Kernel/Level.lean Level.isEquivList
pub fn is_equiv_list(ls: &[Level], rs: &[Level]) -> Option<bool> {
    match (ls.split_first(), rs.split_first()) {
        (None, None) => Some(true),
        (Some((l, ls)), Some((r, rs))) => {
            if is_equiv(l, r)? {
                is_equiv_list(ls, rs)
            } else {
                Some(false)
            }
        }
        _ => Some(false),
    }
}

// Kernel/Level.lean Name.nodup
pub fn name_nodup(ns: &[Name]) -> bool {
    match ns.split_first() {
        None => true,
        Some((n, ns)) => !ns.contains(n) && name_nodup(ns),
    }
}

// Kernel/Level.lean Level.eval
pub fn eval(phi: &dyn Fn(Name) -> u64, l: &Level) -> u64 {
    match l {
        Level::Zero => 0,
        Level::Succ(l) => add(eval(phi, l), 1),
        Level::Max(l, r) => eval(phi, l).max(eval(phi, r)),
        Level::IMax(l, r) => {
            if eval(phi, r) == 0 {
                0
            } else {
                eval(phi, l).max(eval(phi, r))
            }
        }
        Level::Param(n) => phi(*n),
    }
}

/// `Kernel/PropWhen.lean` `PropWhen`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum PropWhen {
    Never,
    IfAllZero(Vec<Name>),
}

// Kernel/PropWhen.lean PropWhen.isNever
pub fn prop_when_is_never(pw: &PropWhen) -> bool {
    match pw {
        PropWhen::Never => true,
        PropWhen::IfAllZero(_) => false,
    }
}

// Kernel/PropWhen.lean PropWhen.inter
pub fn prop_when_inter(p: PropWhen, q: PropWhen) -> PropWhen {
    match (p, q) {
        (PropWhen::Never, _) => PropWhen::Never,
        (PropWhen::IfAllZero(_), PropWhen::Never) => PropWhen::Never,
        (PropWhen::IfAllZero(mut ps), PropWhen::IfAllZero(qs)) => {
            ps.extend(qs);
            PropWhen::IfAllZero(ps)
        }
    }
}

// Kernel/Level.lean Level.zeronessOf
pub fn zeroness_of(l: &Level) -> PropWhen {
    match l {
        Level::Zero => PropWhen::IfAllZero(vec![]),
        Level::Succ(_) => PropWhen::Never,
        Level::Param(n) => PropWhen::IfAllZero(vec![*n]),
        Level::Max(a, b) => prop_when_inter(zeroness_of(a), zeroness_of(b)),
        Level::IMax(_, b) => zeroness_of(b),
    }
}
