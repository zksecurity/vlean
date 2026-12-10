//! The `level` rules of the nested public certificate (`docs/nested-public/level.md`): con-leche's
//! level functions (`Kernel/Level.lean`) and structural level disequality, one rule per case
//! (N2 §1.5).

use super::contract::{cl_neq, np_lsubst, np_lsubst1, np_lsubst_a, np_lv_neq_a};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-level-neq-kind"
        | "np-level-neq-param"
        | "np-level-neq-succ"
        | "np-level-neq-max-l"
        | "np-level-neq-max-r"
        | "np-level-neq-imax-l"
        | "np-level-neq-imax-r" => neq(r, rule),
        "np-level-lvneqa-len" | "np-level-lvneqa-at" => lv_neq_a(r, rule),
        "np-level-subst-zero"
        | "np-level-subst-succ"
        | "np-level-subst-max"
        | "np-level-subst-imax"
        | "np-level-subst-hit"
        | "np-level-subst-keep" => subst(r, rule),
        "np-level-substa-nil" | "np-level-substa-snoc" => subst_a(r, rule),
        "np-level-subst1-zero"
        | "np-level-subst1-succ"
        | "np-level-subst1-max"
        | "np-level-subst1-imax"
        | "np-level-subst1-hit"
        | "np-level-subst1-keep" => subst1(r, rule),
        _ => unreachable!("{rule} has no level implementation"),
    }
}

/// Constrain `a ≠ b` for two range-checked values.
fn differ(r: &mut Rule<'_>, a: E, b: E) {
    let same = r.s.is_zero(&r.g, a - b);
    r.eq(same, c(0));
}

/// `ClNeq(l, r)`: the `isFalse` cases of con-leche's `Level.decEq` (`Kernel/Expr.lean:53–75`),
/// the structural equality that `BEq Level` decides.
fn neq(r: &mut Rule<'_>, rule: &str) {
    let (a, b) = (r.n("l"), r.n("r"));
    let child = |r: &mut Rule<'_>, kind, side: usize| {
        let x = r.lev(a.clone(), kind, &[]).fields[side].clone();
        let y = r.lev(b.clone(), kind, &[]).fields[side].clone();
        r.need_fact(cl_neq(x, y));
    };
    match rule {
        // `| .zero, .succ .. | … | .param .., .imax .. => isFalse`: different constructors.
        "np-level-neq-kind" => {
            let x = level(&mut r.s, &r.g, a.clone()).kind;
            let y = level(&mut r.s, &r.g, b.clone()).kind;
            differ(r, x, y);
        }
        // `| .param n, .param m => if h : n = m then … else isFalse`.
        "np-level-neq-param" => {
            let i = r.lev(a.clone(), PARAM, &[]).fields[0].clone();
            let j = r.lev(b.clone(), PARAM, &[]).fields[0].clone();
            differ(r, i, j);
        }
        // `| .succ u, .succ v => match Level.decEq u v with | isFalse h => isFalse …`.
        "np-level-neq-succ" => child(r, SUCC, 0),
        // `| .max u v, .max u' v' => match … with | isFalse h, _ => isFalse …`.
        "np-level-neq-max-l" => child(r, MAX, 0),
        // `… | _, isFalse h' => isFalse …`.
        "np-level-neq-max-r" => child(r, MAX, 1),
        // `| .imax u v, .imax u' v' => match … with | isFalse h, _ => isFalse …`.
        "np-level-neq-imax-l" => child(r, IMAX, 0),
        // `… | _, isFalse h' => isFalse …`.
        _ => child(r, IMAX, 1),
    }
    r.give_fact(cl_neq(a, b));
}

/// `NpLvNeqA(us, vs)`: structural disequality of level lists (`List Level` equality: the lengths
/// differ, or some position holds structurally different levels).
fn lv_neq_a(r: &mut Rule<'_>, rule: &str) {
    let (us, vs) = (r.n("us"), r.n("vs"));
    if rule == "np-level-lvneqa-len" {
        let m = r.la(us.clone())[3].clone();
        let n = r.la(vs.clone())[3].clone();
        differ(r, m, n);
    } else {
        let [i, a, b] = ["i", "a", "b"].map(|key| r.n(key));
        r.need(Bus::LGet, [us.clone(), i.clone(), a.clone()]);
        r.need(Bus::LGet, [vs.clone(), i, b.clone()]);
        r.need_fact(cl_neq(a, b));
    }
    r.give_fact(np_lv_neq_a(us, vs));
}

/// `NpLSubst(l, us, out)`: `Level.subst ks us l` (`Kernel/Level.lean:33–42`) with the positional
/// names `ks = [param 0, …, param (|us| - 1)]`.
fn subst(r: &mut Rule<'_>, rule: &str) {
    let [l, us, out] = ["l", "us", "out"].map(|key| r.n(key));
    let fact = |l: &E, out: &E| np_lsubst(l.clone(), us.clone(), out.clone());
    match rule {
        // `| .zero => .zero`.
        "np-level-subst-zero" => {
            r.lev(l.clone(), ZERO, &[]);
            r.lev(out.clone(), ZERO, &[]);
        }
        // `| .succ l => .succ (subst ks vs l)`.
        "np-level-subst-succ" => {
            let [x, _] = r.lev(l.clone(), SUCC, &[]).fields;
            let [y, _] = r.lev(out.clone(), SUCC, &[]).fields;
            r.need_fact(fact(&x, &y));
        }
        // `| .max l r => .max (subst ks vs l) (subst ks vs r)`, and `| .imax l r => .imax …`.
        "np-level-subst-max" | "np-level-subst-imax" => {
            let kind = if rule == "np-level-subst-max" {
                MAX
            } else {
                IMAX
            };
            let [x, y] = r.lev(l.clone(), kind, &[]).fields;
            let [x2, y2] = r.lev(out.clone(), kind, &[]).fields;
            r.need_fact(fact(&x, &x2));
            r.need_fact(fact(&y, &y2));
        }
        // `| .param n => go ks vs n`, `go`: `| k :: ks, v :: vs, n => if k = n then v`: the name
        // at position `i` is `param i`, which holds a value when `i < |us|`.
        "np-level-subst-hit" => {
            let [i, _] = r.lev(l.clone(), PARAM, &[]).fields;
            r.need(Bus::LGet, [us.clone(), i, out.clone()]);
        }
        // `go`: `else go ks vs n` past every position, then `| _, _, n => .param n`: `i ≥ |us|`.
        _ => {
            let [i, _] = r.lev(l.clone(), PARAM, &[]).fields;
            let len = r.la(us.clone())[3].clone();
            r.le(len, i.clone());
            r.lev(out.clone(), PARAM, &[i]);
        }
    }
    r.give_fact(fact(&l, &out));
}

/// `NpLSubstA(vs, us, out)`: `vs.map (Level.subst ks us)` (`Kernel/Level.lean:238`), by the snoc
/// structure of the array.
fn subst_a(r: &mut Rule<'_>, rule: &str) {
    let [vs, us, out] = ["vs", "us", "out"].map(|key| r.n(key));
    let [snoc, p, x, ..] = r.la(vs.clone());
    let [snoc2, p2, x2, ..] = r.la(out.clone());
    if rule == "np-level-substa-nil" {
        // `[].map f = []`.
        r.eq(snoc, c(0));
        r.eq(snoc2, c(0));
    } else {
        // `(xs ++ [x]).map f = xs.map f ++ [f x]`.
        r.eq(snoc, c(1));
        r.eq(snoc2, c(1));
        r.need_fact(np_lsubst_a(p, us.clone(), p2));
        r.need_fact(np_lsubst(x, us.clone(), x2));
    }
    r.give_fact(np_lsubst_a(vs, us, out));
}

/// `NpLSubst1(l, p, v, out)`: `Level.subst [param p] [v] l` (`Kernel/Level.lean:33–42`), the
/// substitution of `byCases` (`:129–133`).
fn subst1(r: &mut Rule<'_>, rule: &str) {
    let [l, p, v] = ["l", "p", "v"].map(|key| r.n(key));
    let fact = |l: &E, out: &E| np_lsubst1(l.clone(), p.clone(), v.clone(), out.clone());
    // `go [p] [v] n`: `if k = n then v`, the only rule whose result is not the `out` field.
    let out = if rule == "np-level-subst1-hit" {
        v.clone()
    } else {
        r.n("out")
    };
    match rule {
        // `| .zero => .zero`.
        "np-level-subst1-zero" => {
            r.lev(l.clone(), ZERO, &[]);
            r.lev(out.clone(), ZERO, &[]);
        }
        // `| .succ l => .succ (subst ks vs l)`.
        "np-level-subst1-succ" => {
            let [x, _] = r.lev(l.clone(), SUCC, &[]).fields;
            let [y, _] = r.lev(out.clone(), SUCC, &[]).fields;
            r.need_fact(fact(&x, &y));
        }
        // `| .max l r => .max (subst ks vs l) (subst ks vs r)`, and `| .imax l r => .imax …`.
        "np-level-subst1-max" | "np-level-subst1-imax" => {
            let kind = if rule == "np-level-subst1-max" {
                MAX
            } else {
                IMAX
            };
            let [x, y] = r.lev(l.clone(), kind, &[]).fields;
            let [x2, y2] = r.lev(out.clone(), kind, &[]).fields;
            r.need_fact(fact(&x, &x2));
            r.need_fact(fact(&y, &y2));
        }
        // `| .param n => go [p] [v] n`, `| k :: ks, v :: vs, n => if k = n then v`.
        "np-level-subst1-hit" => {
            r.lev(l.clone(), PARAM, std::slice::from_ref(&p));
        }
        // `… else go [] [] n`, then `| _, _, n => .param n`.
        _ => {
            let [i, _] = r.lev(l.clone(), PARAM, &[]).fields;
            differ(r, i.clone(), p.clone());
            r.lev(out.clone(), PARAM, &[i]);
        }
    }
    r.give_fact(fact(&l, &out));
}
