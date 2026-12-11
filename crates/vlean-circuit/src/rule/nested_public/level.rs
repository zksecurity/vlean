//! The `level` rules of the nested public certificate (`docs/nested-public/level.md`): con-leche's
//! level functions (`Kernel/Level.lean`) and structural level disequality, one rule per case
//! (`docs/nested-public/contract.md` §1.5).

use super::contract::{
    cl_by_cases, cl_comb, cl_eq, cl_eq_l, cl_leq, cl_leq_top, cl_neq, cl_never, cl_simp, lconcat,
    np_lsubst, np_lsubst1, np_lsubst_a, np_lv_neq_a, np_lvl_eq,
};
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
        "np-level-lvneqa-nil-cons"
        | "np-level-lvneqa-cons-nil"
        | "np-level-lvneqa-head"
        | "np-level-lvneqa-tail" => lv_neq_a(r, rule),
        "np-level-lconcat-nil" | "np-level-lconcat-snoc" => l_concat(r, rule),
        "np-level-subst-zero"
        | "np-level-subst-succ"
        | "np-level-subst-max"
        | "np-level-subst-imax"
        | "np-level-subst-hit"
        | "np-level-subst-keep" => subst(r, rule),
        "np-level-substa-nil" | "np-level-substa-cons" => subst_a(r, rule),
        "np-level-subst1-zero"
        | "np-level-subst1-succ"
        | "np-level-subst1-max"
        | "np-level-subst1-imax"
        | "np-level-subst1-hit"
        | "np-level-subst1-keep" => subst1(r, rule),
        "np-level-comb-zl" | "np-level-comb-zr" | "np-level-comb-succ" | "np-level-comb-max" => {
            comb(r, rule)
        }
        "np-level-simp-zero"
        | "np-level-simp-param"
        | "np-level-simp-succ"
        | "np-level-simp-max"
        | "np-level-simp-imax-z"
        | "np-level-simp-imax-one"
        | "np-level-simp-imax-rz"
        | "np-level-simp-imax-rsucc"
        | "np-level-simp-imax-keep" => simp(r, rule),
        _ if rule.starts_with("np-level-leq-") => leq(r, &rule["np-level-leq-".len()..]),
        "np-level-leqtop" => leq_top(r),
        "np-level-bc-first-stop" | "np-level-bc-second" => by_cases(r, rule),
        "np-level-eq-id" | "np-level-eq-simp" | "np-level-eq-leq-t" | "np-level-eq-leq-f" => {
            eq(r, rule)
        }
        "np-level-eql-both-end"
        | "np-level-eql-one-end"
        | "np-level-eql-step-t"
        | "np-level-eql-step-stop" => eq_l(r, rule),
        "np-level-never" => never(r),
        "np-level-lvleq-id"
        | "np-level-lvleq-sort"
        | "np-level-lvleq-const"
        | "np-level-lvleq-app"
        | "np-level-lvleq-lam"
        | "np-level-lvleq-pi"
        | "np-level-lvleq-let"
        | "np-level-lvleq-proj" => lvl_eq(r, rule),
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
        let xs = r.lev(a.clone(), kind, &[]).fields;
        let ys = r.lev(b.clone(), kind, &[]).fields;
        if side == 1 {
            // `(isFalse h, _)` is tried first: the right case has the left sides equal.
            r.eq(xs[0].clone(), ys[0].clone());
        }
        r.need_fact(cl_neq(xs[side].clone(), ys[side].clone()));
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
        // `… | _, isFalse h' => isFalse …`, after `isTrue h` on the left (by id).
        "np-level-neq-max-r" => child(r, MAX, 1),
        // `| .imax u v, .imax u' v' => match … with | isFalse h, _ => isFalse …`.
        "np-level-neq-imax-l" => child(r, IMAX, 0),
        // `… | _, isFalse h' => isFalse …`, after `isTrue h` on the left (by id).
        _ => child(r, IMAX, 1),
    }
    r.give_fact(cl_neq(a, b));
}

/// `out = x :: tail` on level arrays: `single = [x]` (over the empty array `nil`) and
/// `LConcat(single, tail) = out`.
fn l_cons(r: &mut Rule<'_>, nil: E, single: E, x: E, tail: E, out: E) {
    let [snoc, ..] = r.la(nil.clone());
    r.eq(snoc, c(0));
    r.array(true, single.clone(), nil, x);
    r.need_fact(lconcat(single, tail, out));
}

/// `NpLvNeqA(us, vs)`: the `isFalse` cases of core `List.hasDecEq` on `List Level` (the
/// `isFalse`/`false` cases of `List.beq` are the same: its `_, _ => false` is the two length
/// arms), read by `Expr.decEq` (`Kernel/Expr.lean:900–905`) and by `==` on level lists.
fn lv_neq_a(r: &mut Rule<'_>, rule: &str) {
    let (us, vs) = (r.n("us"), r.n("vs"));
    let snoc = |r: &mut Rule<'_>, a: &E| r.la(a.clone())[0].clone();
    match rule {
        // `| [], b::bs => isFalse`: `us` is empty, `vs` is not.
        "np-level-lvneqa-nil-cons" => {
            let (x, y) = (snoc(r, &us), snoc(r, &vs));
            r.eq(x, c(0));
            r.eq(y, c(1));
        }
        // `| a::as, [] => isFalse`.
        "np-level-lvneqa-cons-nil" => {
            let (x, y) = (snoc(r, &us), snoc(r, &vs));
            r.eq(x, c(1));
            r.eq(y, c(0));
        }
        // `| a::as, b::bs => match decEq a b with | isFalse nab => isFalse`.
        "np-level-lvneqa-head" => {
            let [nil, a, b, su, sv, ru, rv] =
                ["nil", "a", "b", "su", "sv", "ru", "rv"].map(|key| r.n(key));
            l_cons(r, nil.clone(), su, a.clone(), ru, us.clone());
            l_cons(r, nil, sv, b.clone(), rv, vs.clone());
            r.need_fact(cl_neq(a, b));
        }
        // `| isTrue hab => match hasDecEq as bs with | isFalse nabs => isFalse`: equal heads (one
        // id), then the tails differ.
        _ => {
            let [nil, a, single, ru, rv] = ["nil", "a", "single", "ru", "rv"].map(|key| r.n(key));
            l_cons(
                r,
                nil.clone(),
                single.clone(),
                a.clone(),
                ru.clone(),
                us.clone(),
            );
            l_cons(r, nil, single, a, rv.clone(), vs.clone());
            r.need_fact(np_lv_neq_a(ru, rv));
        }
    }
    r.give_fact(np_lv_neq_a(us, vs));
}

/// `LConcat(a, b, out)`: `out = a ++ b` on level arrays, by the snoc structure of `b` (as the
/// expression-array `Concat` rules, `rule.rs` `construction`).
fn l_concat(r: &mut Rule<'_>, rule: &str) {
    let (a, b) = (r.n("a"), r.n("b"));
    let out = if rule == "np-level-lconcat-nil" {
        // `a ++ [] = a`.
        let [snoc, ..] = r.la(b.clone());
        r.eq(snoc, c(0));
        a.clone()
    } else {
        // `a ++ (p ++ [x]) = (a ++ p) ++ [x]`.
        let [p, q, x, out] = ["p", "q", "x", "out"].map(|key| r.n(key));
        r.array(true, b.clone(), p.clone(), x.clone());
        r.array(true, out.clone(), q.clone(), x);
        r.need_fact(lconcat(a.clone(), p, q));
        out
    };
    r.give_fact(lconcat(a, b, out));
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

/// `NpLSubstA(vs, us, out)`: `vs.map (Level.subst ks us)` (`Kernel/Level.lean:238`), by core
/// `List.map`'s equations.
fn subst_a(r: &mut Rule<'_>, rule: &str) {
    let [vs, us, out] = ["vs", "us", "out"].map(|key| r.n(key));
    if rule == "np-level-substa-nil" {
        // `| [] => []`.
        for array in [&vs, &out] {
            let [snoc, ..] = r.la(array.clone());
            r.eq(snoc, c(0));
        }
    } else {
        // `| a :: as => f a :: map f as`.
        let [nil, a, single, rest, a2, single2, rest2] = [
            "nil",
            "a",
            "single",
            "rest",
            "a_prime",
            "single_prime",
            "rest_prime",
        ]
        .map(|key| r.n(key));
        l_cons(r, nil.clone(), single, a.clone(), rest.clone(), vs.clone());
        r.need_fact(np_lsubst(a, us.clone(), a2.clone()));
        r.need_fact(np_lsubst_a(rest, us.clone(), rest2.clone()));
        l_cons(r, nil, single2, a2, rest2, out.clone());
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

/// The bit `[kind = k]` of a level's stored kind.
fn kind_is(r: &mut Rule<'_>, kind: E, k: u32) -> E {
    r.s.is_zero(&r.g, kind - c(k))
}

/// `ClComb(a, b, out)`: `combining` (`Kernel/Level.lean:63–67`).
fn comb(r: &mut Rule<'_>, rule: &str) {
    let (a, b) = (r.n("a"), r.n("b"));
    let x = level(&mut r.s, &r.g, a.clone());
    let y = level(&mut r.s, &r.g, b.clone());
    let out = match rule {
        // `| .zero, r => r`.
        "np-level-comb-zl" => {
            r.eq(x.kind, c(ZERO));
            b.clone()
        }
        // `| l, .zero => l`, after the first case: `a` is not `zero`.
        "np-level-comb-zr" => {
            differ(r, x.kind, c(ZERO));
            r.eq(y.kind, c(ZERO));
            a.clone()
        }
        // `| .succ l, .succ r => .succ (combining l r)`.
        "np-level-comb-succ" => {
            let out = r.n("out");
            let [a1, _] = r.lev(a.clone(), SUCC, &[]).fields;
            let [b1, _] = r.lev(b.clone(), SUCC, &[]).fields;
            let [o1, _] = r.lev(out.clone(), SUCC, &[]).fields;
            r.need_fact(cl_comb(a1, b1, o1));
            out
        }
        // `| l, r => .max l r`: neither is `zero`, and they are not both `succ`.
        _ => {
            let out = r.n("out");
            differ(r, x.kind.clone(), c(ZERO));
            differ(r, y.kind.clone(), c(ZERO));
            let sa = kind_is(r, x.kind, SUCC);
            let sb = kind_is(r, y.kind, SUCC);
            let both = r.s.and(sa, sb);
            r.eq(both, c(0));
            r.lev(out.clone(), MAX, &[a.clone(), b.clone()]);
            out
        }
    };
    r.give_fact(cl_comb(a, b, out));
}

/// `ls` is neither `.zero` nor `.succ .zero` (structurally, by the stored kinds): the negated
/// guard `ls = .zero || ls = .succ .zero` of `simplify`'s `imax` case.
fn neither_zero_nor_one(r: &mut Rule<'_>, ls: E) {
    let node = level(&mut r.s, &r.g, ls);
    differ(r, node.kind.clone(), c(ZERO));
    let is_succ = kind_is(r, node.kind, SUCC);
    let gate = r.s.and(r.g.clone(), is_succ);
    let child = level(&mut r.s, &gate, node.fields[0].clone());
    let child_zero = r.s.is_zero(&gate, child.kind);
    let one = r.s.and(gate, child_zero);
    r.eq(one, c(0));
}

/// `ClSimp(l, out)`: `simplify` (`Kernel/Level.lean:70–82`).
fn simp(r: &mut Rule<'_>, rule: &str) {
    let l = r.n("l");
    let out = match rule {
        // `| .zero => .zero`.
        "np-level-simp-zero" => {
            let out = r.n("out");
            r.lev(l.clone(), ZERO, &[]);
            r.lev(out.clone(), ZERO, &[]);
            out
        }
        // `| .param n => .param n`.
        "np-level-simp-param" => {
            let out = r.n("out");
            let [i, _] = r.lev(l.clone(), PARAM, &[]).fields;
            r.lev(out.clone(), PARAM, &[i]);
            out
        }
        // `| .succ l => .succ (simplify l)`.
        "np-level-simp-succ" => {
            let out = r.n("out");
            let [x, _] = r.lev(l.clone(), SUCC, &[]).fields;
            let [y, _] = r.lev(out.clone(), SUCC, &[]).fields;
            r.need_fact(cl_simp(x, y));
            out
        }
        // `| .max l r => combining (simplify l) (simplify r)`.
        "np-level-simp-max" => {
            let [out, xs, ys] = ["out", "xs", "ys"].map(|key| r.n(key));
            let [x, y] = r.lev(l.clone(), MAX, &[]).fields;
            r.need_fact(cl_simp(x, xs.clone()));
            r.need_fact(cl_simp(y, ys.clone()));
            r.need_fact(cl_comb(xs, ys, out.clone()));
            out
        }
        // `| .imax l r => let ls := simplify l; let rs := simplify r; …`.
        _ => {
            let (ls, rs) = (r.n("ls"), r.n("rs"));
            let [x, y] = r.lev(l.clone(), IMAX, &[]).fields;
            r.need_fact(cl_simp(x, ls.clone()));
            r.need_fact(cl_simp(y, rs.clone()));
            match rule {
                // `if ls = .zero || … then rs`.
                "np-level-simp-imax-z" => {
                    r.lev(ls, ZERO, &[]);
                    rs
                }
                // `if … || ls = .succ .zero then rs`.
                "np-level-simp-imax-one" => {
                    let [child, _] = r.lev(ls, SUCC, &[]).fields;
                    r.lev(child, ZERO, &[]);
                    rs
                }
                // `else match rs with | .zero => .zero`.
                "np-level-simp-imax-rz" => {
                    let out = r.n("out");
                    neither_zero_nor_one(r, ls);
                    r.lev(rs, ZERO, &[]);
                    r.lev(out.clone(), ZERO, &[]);
                    out
                }
                // `| .succ _ => combining ls rs`.
                "np-level-simp-imax-rsucc" => {
                    let out = r.n("out");
                    neither_zero_nor_one(r, ls.clone());
                    r.lev(rs.clone(), SUCC, &[]);
                    r.need_fact(cl_comb(ls, rs, out.clone()));
                    out
                }
                // `| _ => .imax ls rs`: `rs` is neither `zero` nor `succ`.
                _ => {
                    let out = r.n("out");
                    neither_zero_nor_one(r, ls.clone());
                    let kind = level(&mut r.s, &r.g, rs.clone()).kind;
                    differ(r, kind.clone(), c(ZERO));
                    differ(r, kind, c(SUCC));
                    r.lev(out.clone(), IMAX, &[ls, rs]);
                    out
                }
            }
        }
    };
    r.give_fact(cl_simp(l, out));
}

/// The offset of the `Int` encoding (`docs/nested-public/contract.md` §0): a field `D` stands for
/// `diff = D - 2^20`.
const BIAS: u32 = 1 << 20;

/// The level `id`'s constructor bits, and for an `imax` the constructor bits of its right side.
struct Shape {
    node: Level,
    zero: E,
    param: E,
    succ: E,
    max: E,
    imax: E,
    /// `[imax ∧ right is param, imax ∧ right is imax, imax ∧ right is max]`.
    right: [E; 3],
}

fn shape(r: &mut Rule<'_>, id: E) -> Shape {
    let node = level(&mut r.s, &r.g, id);
    let [zero, param, succ, max, imax] =
        [ZERO, PARAM, SUCC, MAX, IMAX].map(|k| kind_is(r, node.kind.clone(), k));
    let gate = r.s.and(r.g.clone(), imax.clone());
    let child = level(&mut r.s, &gate, node.fields[1].clone());
    let right = [PARAM, IMAX, MAX].map(|k| {
        let is = r.s.is_zero(&gate, child.kind.clone() - c(k));
        r.s.and(gate.clone(), is)
    });
    Shape {
        node,
        zero,
        param,
        succ,
        max,
        imax,
        right,
    }
}

/// `ClLeq(f, l, r, diff, res)`: `leqCore f l r diff` (`Kernel/Level.lean:87–125`), with `rest` and
/// `imaxRules` run at `f - 1`. `diff` is offset-encoded and `res` is the `Option Bool` code
/// (`docs/nested-public/contract.md` §0: 0 none, 1 some false, 2 some true).
fn leq(r: &mut Rule<'_>, case: &str) {
    let (l, rr, d) = (r.n("l"), r.n("r"), r.n("diff"));
    // `|diff| < 2^20`: the encoding of every `Int` field.
    r.lt(c(0), d.clone());
    r.lt(d.clone(), c(2 * BIAS));
    // `| 0 => none`.
    if case == "fuel0" {
        r.give_fact(cl_leq(c(0), l, rr, d, c(0)));
        return;
    }
    // `| fuel + 1 => …`: every other case runs at `fuel = f - 1`.
    let f = r.n("f");
    r.lt(c(0), f.clone());
    let fuel = f.clone() - c(1);
    let call = |l: &E, rr: &E, d: E, res: E| cl_leq(fuel.clone(), l.clone(), rr.clone(), d, res);
    let nonneg = |r: &mut Rule<'_>, d: &E| r.le(c(BIAS), d.clone());
    let neg = |r: &mut Rule<'_>, d: &E| r.lt(d.clone(), c(BIAS));
    // `if l = .zero ∧ diff ≥ 0 then some true` fails: `l = zero → diff < 0`.
    let not_ztrue = |r: &mut Rule<'_>, zero: E, d: &E| {
        let gate = r.s.and(r.g.clone(), zero);
        r.s.lt(&gate, d.clone(), c(BIAS));
    };
    // `else if r = .zero ∧ diff < 0 then some false` fails: `r = zero → diff ≥ 0`.
    let not_zfalse = |r: &mut Rule<'_>, zero: E, d: &E| {
        let gate = r.s.and(r.g.clone(), zero);
        r.s.le(&gate, c(BIAS), d.clone());
    };
    let res = match case {
        // `if l = .zero ∧ diff ≥ 0 then some true`.
        "ztrue" => {
            r.lev(l.clone(), ZERO, &[]);
            nonneg(r, &d);
            c(2)
        }
        // `else if r = .zero ∧ diff < 0 then some false` (`diff < 0` fails the first guard).
        "zfalse" => {
            r.lev(rr.clone(), ZERO, &[]);
            neg(r, &d);
            c(1)
        }
        // `rest`: `| .param a, .param x => some (a = x && diff ≥ 0)`.
        "pp" => {
            let res = r.n("res");
            let [a, _] = r.lev(l.clone(), PARAM, &[]).fields;
            let [x, _] = r.lev(rr.clone(), PARAM, &[]).fields;
            let same = r.s.is_zero(&r.g, a - x);
            let below = r.s.less_than(&r.g, d.clone(), c(BIAS));
            let holds = r.s.and(same, c(1) - below);
            r.eq(res.clone(), c(1) + holds);
            res
        }
        // `| .param _, .zero => some false`.
        "pz" => {
            r.lev(l.clone(), PARAM, &[]);
            r.lev(rr.clone(), ZERO, &[]);
            nonneg(r, &d);
            c(1)
        }
        // `| .zero, .param _ => some (diff ≥ 0)`.
        "zp" => {
            let res = r.n("res");
            r.lev(l.clone(), ZERO, &[]);
            r.lev(rr.clone(), PARAM, &[]);
            neg(r, &d);
            let below = r.s.less_than(&r.g, d.clone(), c(BIAS));
            r.eq(res.clone(), c(2) - below);
            res
        }
        // `| .succ s, _ => leqCore fuel s r (diff - 1)`.
        "succl" => {
            let res = r.n("res");
            let [x, _] = r.lev(l.clone(), SUCC, &[]).fields;
            let kind = level(&mut r.s, &r.g, rr.clone()).kind;
            let zero = kind_is(r, kind, ZERO);
            not_zfalse(r, zero, &d);
            r.need_fact(call(&x, &rr, d.clone() - c(1), res.clone()));
            res
        }
        // `| _, .succ s => leqCore fuel l s (diff + 1)`.
        "succr" => {
            let res = r.n("res");
            let kind = level(&mut r.s, &r.g, l.clone()).kind;
            differ(r, kind.clone(), c(SUCC));
            let zero = kind_is(r, kind, ZERO);
            not_ztrue(r, zero, &d);
            let [y, _] = r.lev(rr.clone(), SUCC, &[]).fields;
            r.need_fact(call(&l, &y, d.clone() + c(1), res.clone()));
            res
        }
        // `| .max a b, _ => do if ← leqCore fuel a r diff then leqCore fuel b r diff else pure
        // false`: the first call gives `some true` (`-t`), `some false` (`-f`) or `none` (`-n`).
        "maxl-t" | "maxl-f" | "maxl-n" => {
            let [a, b] = r.lev(l.clone(), MAX, &[]).fields;
            let kind = level(&mut r.s, &r.g, rr.clone()).kind;
            differ(r, kind.clone(), c(SUCC));
            let zero = kind_is(r, kind, ZERO);
            not_zfalse(r, zero, &d);
            match case {
                "maxl-t" => {
                    let res = r.n("res");
                    r.need_fact(call(&a, &rr, d.clone(), c(2)));
                    r.need_fact(call(&b, &rr, d.clone(), res.clone()));
                    res
                }
                "maxl-f" => {
                    r.need_fact(call(&a, &rr, d.clone(), c(1)));
                    c(1)
                }
                _ => {
                    r.need_fact(call(&a, &rr, d.clone(), c(0)));
                    c(0)
                }
            }
        }
        // `| .param _, .max x y => do if ← leqCore fuel l x diff then pure true else leqCore
        // fuel l y diff`, and the same for `| .zero, .max x y` (after `diff ≥ 0` failed for it).
        "pmax-t" | "pmax-f" | "pmax-n" | "zmax-t" | "zmax-f" | "zmax-n" => {
            if case.starts_with('p') {
                r.lev(l.clone(), PARAM, &[]);
            } else {
                r.lev(l.clone(), ZERO, &[]);
                neg(r, &d);
            }
            let [x, y] = r.lev(rr.clone(), MAX, &[]).fields;
            match &case[5..] {
                "t" => {
                    r.need_fact(call(&l, &x, d.clone(), c(2)));
                    c(2)
                }
                "f" => {
                    let res = r.n("res");
                    r.need_fact(call(&l, &x, d.clone(), c(1)));
                    r.need_fact(call(&l, &y, d.clone(), res.clone()));
                    res
                }
                _ => {
                    r.need_fact(call(&l, &x, d.clone(), c(0)));
                    c(0)
                }
            }
        }
        // `| _, _ => match l, r with | .imax a b, .imax x y => if a = x && b = y && diff ≥ 0
        // then some true`.
        "imaxeq" => {
            let [a, b] = r.lev(l.clone(), IMAX, &[]).fields;
            r.lev(rr.clone(), IMAX, &[a, b]);
            nonneg(r, &d);
            c(2)
        }
        // `… else imaxRules fuel l r diff` and `| _, _ => imaxRules fuel l r diff`.
        _ => imax_rules(r, case, &l, &rr, &d, fuel.clone(), &call),
    };
    r.give_fact(cl_leq(f, l, rr, d, res));
}

/// A case of `imaxRules fuel l r diff` (`Kernel/Level.lean:117–125`), reached when no earlier
/// case of `rest` (`:97–108`) applies and, for two `imax`, the `imaxeq` guard (`:112`) fails.
fn imax_rules(
    r: &mut Rule<'_>,
    case: &str,
    l: &E,
    rr: &E,
    d: &E,
    fuel: E,
    call: &dyn Fn(&E, &E, E, E) -> super::contract::Fact<5>,
) -> E {
    let left = shape(r, l.clone());
    let right = shape(r, rr.clone());
    // No `rest` case before `| _, _` applies: `l` is not `succ` or `max`, `r` is not `succ`, and
    // a `zero` or `param` on the left faces an `imax` (`(zero, zero)` fails a zero guard).
    r.eq(left.succ.clone(), c(0));
    r.eq(left.max.clone(), c(0));
    r.eq(right.succ.clone(), c(0));
    let low = r.s.and(
        left.zero.clone() + left.param.clone(),
        c(1) - right.imax.clone(),
    );
    r.eq(low, c(0));
    let gate = r.s.and(r.g.clone(), left.zero.clone());
    r.s.lt(&gate, d.clone(), c(BIAS));
    let gate = r.s.and(r.g.clone(), right.zero.clone());
    r.s.le(&gate, c(BIAS), d.clone());
    // For two `imax`, `a = x && b = y && diff ≥ 0` fails: `w` names the failing conjunct
    // (1: `a ≠ x`, 2: `b ≠ y`, 3: `diff < 0`).
    let both = r.s.and(left.imax.clone(), right.imax.clone());
    let w = r.n("w");
    let [w1, w2, w3] = [1, 2, 3].map(|k| {
        let is = r.s.is_zero(&r.g, w.clone() - c(k));
        r.s.and(r.g.clone(), is)
    });
    r.eq(w1.clone() + w2.clone() + w3.clone(), both);
    let [a, b] = left.node.fields.clone();
    let [x, y] = right.node.fields.clone();
    r.need_fact_when(cl_neq(a.clone(), x.clone()), w1);
    r.need_fact_when(cl_neq(b.clone(), y.clone()), w2);
    r.s.lt(&w3, d.clone(), c(BIAS));
    let [left_param, left_imax, left_max] = left.right.clone();
    let [right_param, right_imax, right_max] = right.right.clone();
    let left_any = left.right.iter().fold(c(0), |sum, bit| sum + bit.clone());
    let right_any = right.right.iter().fold(c(0), |sum, bit| sum + bit.clone());
    match case {
        // `| .imax a (.imax x y), _ => leqCore fuel (.max (.imax a y) (.imax x y)) r diff`
        // (not the second case: `r` is no `imax _ (.param p)`).
        // `| .imax _ (.param p), _ => byCases fuel p l r diff`.
        "ir-pl" => {
            let res = r.n("res");
            r.eq(left_param, c(1));
            let p = level(&mut r.s, &r.g, b).fields[0].clone();
            r.need_fact(cl_by_cases(
                fuel.clone(),
                p,
                l.clone(),
                rr.clone(),
                d.clone(),
                res.clone(),
            ));
            res
        }
        // `| _, .imax _ (.param p) => byCases fuel p l r diff` (not the first case).
        "ir-pr" => {
            let res = r.n("res");
            r.eq(left_param, c(0));
            r.eq(right_param, c(1));
            let p = level(&mut r.s, &r.g, y).fields[0].clone();
            r.need_fact(cl_by_cases(
                fuel.clone(),
                p,
                l.clone(),
                rr.clone(),
                d.clone(),
                res.clone(),
            ));
            res
        }
        "ir-ii" => {
            let (res, l2) = (r.n("res"), r.n("l2"));
            r.eq(left_imax, c(1));
            r.eq(right_param, c(0));
            let [bx, by] = level(&mut r.s, &r.g, b).fields;
            let [i1, i2] = r.lev(l2.clone(), MAX, &[]).fields;
            r.lev(i1, IMAX, &[a, by.clone()]);
            r.lev(i2, IMAX, &[bx, by]);
            r.need_fact(call(&l2, rr, d.clone(), res.clone()));
            res
        }
        // `| .imax a (.max x y), _ => leqCore fuel (simplify (.max (.imax a x) (.imax a y))) r
        // diff`.
        "ir-im" => {
            let [res, m, ms] = ["res", "m", "ms"].map(|key| r.n(key));
            r.eq(left_max, c(1));
            r.eq(right_param, c(0));
            let [bx, by] = level(&mut r.s, &r.g, b).fields;
            let [i1, i2] = r.lev(m.clone(), MAX, &[]).fields;
            r.lev(i1, IMAX, &[a.clone(), bx]);
            r.lev(i2, IMAX, &[a, by]);
            r.need_fact(cl_simp(m, ms.clone()));
            r.need_fact(call(&ms, rr, d.clone(), res.clone()));
            res
        }
        // `| _, .imax x (.imax j k) => leqCore fuel l (.max (.imax x k) (.imax j k)) diff`
        // (no earlier case: `l` is no `imax` with a `param`, `imax` or `max` on the right).
        "ir-rii" => {
            let (res, r2) = (r.n("res"), r.n("r2"));
            r.eq(left_any, c(0));
            r.eq(right_imax, c(1));
            let [yj, yk] = level(&mut r.s, &r.g, y).fields;
            let [i1, i2] = r.lev(r2.clone(), MAX, &[]).fields;
            r.lev(i1, IMAX, &[x, yk.clone()]);
            r.lev(i2, IMAX, &[yj, yk]);
            r.need_fact(call(l, &r2, d.clone(), res.clone()));
            res
        }
        // `| _, .imax x (.max j k) => leqCore fuel l (simplify (.max (.imax x j) (.imax x k)))
        // diff`.
        "ir-rim" => {
            let [res, m, ms] = ["res", "m", "ms"].map(|key| r.n(key));
            r.eq(left_any, c(0));
            r.eq(right_max, c(1));
            let [yj, yk] = level(&mut r.s, &r.g, y).fields;
            let [i1, i2] = r.lev(m.clone(), MAX, &[]).fields;
            r.lev(i1, IMAX, &[x.clone(), yj]);
            r.lev(i2, IMAX, &[x, yk]);
            r.need_fact(cl_simp(m, ms.clone()));
            r.need_fact(call(l, &ms, d.clone(), res.clone()));
            res
        }
        // `| _, _ => none`: no `imax` on either side has a `param`, `imax` or `max` on its right.
        "ir-none" => {
            r.eq(left_any, c(0));
            r.eq(right_any, c(0));
            c(0)
        }
        _ => unreachable!("np-level-leq-{case} has no level implementation"),
    }
}

/// `ClLeqTop(l, r, res)`: `leq l r = leqCore defaultFuel (simplify l) (simplify r) 0`
/// (`Kernel/Level.lean:142–146`).
fn leq_top(r: &mut Rule<'_>) {
    let [l, rr, ls, rs, res] = ["l", "r", "ls", "rs", "res"].map(|key| r.n(key));
    r.need_fact(cl_simp(l.clone(), ls.clone()));
    r.need_fact(cl_simp(rr.clone(), rs.clone()));
    r.need_fact(cl_leq(c(10000), ls, rs, c(BIAS), res.clone()));
    r.give_fact(cl_leq_top(l, rr, res));
}

/// `ClEq(l, r, res)`: `isEquiv l r` (`Kernel/Level.lean:164–167`).
fn eq(r: &mut Rule<'_>, rule: &str) {
    let (l, rr) = (r.n("l"), r.n("r"));
    let res = match rule {
        // `if l == r then pure true` (`Kernel/Level.lean:165`): the definition tests `l == r` first.
        "np-level-eq-id" => {
            r.eq(l.clone(), rr.clone());
            c(2)
        }
        // `else if simplify l = simplify r then pure true` (`Kernel/Level.lean:166`): the definition
        // tests the simplified forms before comparing.
        "np-level-eq-simp" => {
            let s = r.n("s");
            r.need_fact(cl_simp(l.clone(), s.clone()));
            r.need_fact(cl_simp(rr.clone(), s));
            c(2)
        }
        // `else if ← leq l r then leq r l else pure false`, after `simplify l ≠ simplify r`
        // (which also fails `l == r`): `leq l r` gives `some true` (`-t`), or `some false` or
        // `none`, which is the result (`-f`).
        _ => {
            let [ls, rs, res] = ["ls", "rs", "res"].map(|key| r.n(key));
            r.need_fact(cl_simp(l.clone(), ls.clone()));
            r.need_fact(cl_simp(rr.clone(), rs.clone()));
            r.need_fact(cl_neq(ls, rs));
            if rule == "np-level-eq-leq-t" {
                r.need_fact(cl_leq_top(l.clone(), rr.clone(), c(2)));
                r.need_fact(cl_leq_top(rr.clone(), l.clone(), res.clone()));
            } else {
                r.s.boolean(r.g.clone(), res.clone());
                r.need_fact(cl_leq_top(l.clone(), rr.clone(), res.clone()));
            }
            res
        }
    };
    r.give_fact(cl_eq(l, rr, res));
}

/// `ClEqL(us, vs, j, res)`: `isEquivList (us.drop j) (vs.drop j)` (`Kernel/Level.lean:171–175`).
fn eq_l(r: &mut Rule<'_>, rule: &str) {
    let [us, vs, j] = ["us", "vs", "j"].map(|key| r.n(key));
    let res = match rule {
        // `| [], [] => some true`: both lists end at `j`.
        "np-level-eql-both-end" => {
            let m = r.la(us.clone())[3].clone();
            let n = r.la(vs.clone())[3].clone();
            r.le(m, j.clone());
            r.le(n, j.clone());
            c(2)
        }
        // `| _, _ => some false`: exactly one list ends at `j` (`side` 0: `us`, 1: `vs`).
        "np-level-eql-one-end" => {
            let side = r.n("side");
            r.s.boolean(r.g.clone(), side.clone());
            let m = r.la(us.clone())[3].clone();
            let n = r.la(vs.clone())[3].clone();
            let first = r.s.and(r.g.clone(), c(1) - side.clone());
            let second = r.s.and(r.g.clone(), side);
            r.s.le(&first, m.clone(), j.clone());
            r.s.lt(&first, j.clone(), n.clone());
            r.s.lt(&second, j.clone(), m);
            r.s.le(&second, n, j.clone());
            c(1)
        }
        // `| l :: ls, r :: rs => do if ← isEquiv l r then isEquivList ls rs else pure false`:
        // the heads are `us[j]`, `vs[j]`; `isEquiv` gives `some true` (`-t`), or `some false` or
        // `none`, which is the result (`-stop`), whatever the lengths.
        _ => {
            let [a, b, res] = ["a", "b", "res"].map(|key| r.n(key));
            r.need(Bus::LGet, [us.clone(), j.clone(), a.clone()]);
            r.need(Bus::LGet, [vs.clone(), j.clone(), b.clone()]);
            if rule == "np-level-eql-step-t" {
                r.need_fact(cl_eq(a, b, c(2)));
                r.need_fact(cl_eq_l(
                    us.clone(),
                    vs.clone(),
                    j.clone() + c(1),
                    res.clone(),
                ));
            } else {
                r.s.boolean(r.g.clone(), res.clone());
                r.need_fact(cl_eq(a, b, res.clone()));
            }
            res
        }
    };
    r.give_fact(cl_eq_l(us, vs, j, res));
}

/// `ClNever(l, bit)`: `isNeverZero l` (`Kernel/Level.lean:55–60`), which the level store computes
/// case by case as the attribute `positive` (`store.rs` `level_air`).
fn never(r: &mut Rule<'_>) {
    let (l, bit) = (r.n("l"), r.n("bit"));
    let positive = level(&mut r.s, &r.g, l.clone()).positive;
    r.eq(bit.clone(), positive);
    r.give_fact(cl_never(l, bit));
}

/// `NpLvlEq(a, b)`: `Expr.lvlEq a b = true` (con-leche `Kernel/Inductives/IotaRead.lean:102–112`),
/// one rule per way the disjunction holds.
fn lvl_eq(r: &mut Rule<'_>, rule: &str) {
    let (a, b) = (r.n("a"), r.n("b"));
    match rule {
        // `a == b ||` (`Kernel/Inductives/IotaRead.lean:103`): the definition tests `a == b` first.
        "np-level-lvleq-id" => r.eq(a.clone(), b.clone()),
        // `| .sort u, .sort v => Level.isEquiv u v == some true`.
        "np-level-lvleq-sort" => {
            let [u, ..] = r.ex(a.clone(), SORT, &[]).fields;
            let [v, ..] = r.ex(b.clone(), SORT, &[]).fields;
            r.need_fact(cl_eq(u, v, c(2)));
        }
        // `| .const n us, .const m vs => n == m && Level.isEquivList us vs == some true`.
        "np-level-lvleq-const" => {
            let [n, us, _] = r.ex(a.clone(), CONST, &[]).fields;
            let [_, vs, _] = r.ex(b.clone(), CONST, &[n]).fields;
            r.need_fact(cl_eq_l(us, vs, c(0), c(2)));
        }
        // `| .proj s i e, .proj s' i' e' => s == s' && i == i' && Expr.lvlEq e e'`.
        "np-level-lvleq-proj" => {
            let [s, i, x] = r.ex(a.clone(), PROJ, &[]).fields;
            let [_, _, y] = r.ex(b.clone(), PROJ, &[s, i]).fields;
            r.need_fact(np_lvl_eq(x, y));
        }
        // `| .app f a, .app g b => Expr.lvlEq f g && Expr.lvlEq a b`, the same for `.lam`,
        // `.forallE` and, with three parts, `.letE`.
        _ => {
            let (kind, parts) = match rule {
                "np-level-lvleq-app" => (APP, 2),
                "np-level-lvleq-lam" => (LAM, 2),
                "np-level-lvleq-pi" => (PI, 2),
                _ => (LET, 3),
            };
            let xs = r.ex(a.clone(), kind, &[]).fields;
            let ys = r.ex(b.clone(), kind, &[]).fields;
            for (x, y) in xs.into_iter().zip(ys).take(parts) {
                r.need_fact(np_lvl_eq(x, y));
            }
        }
    }
    r.give_fact(np_lvl_eq(a, b));
}

/// `ClByCases(f, p, l, r, diff, res)`: `byCases f p l r diff` (`Kernel/Level.lean:128–135`), whose
/// two calls run at the same fuel `f`.
fn by_cases(r: &mut Rule<'_>, rule: &str) {
    let [f, p, l, rr, d, res] = ["f", "p", "l", "r", "diff", "res"].map(|key| r.n(key));
    // `let l0 := simplify (subst [p] [.zero] l)`, `let r0 := simplify (subst [p] [.zero] r)`.
    let [z, l0, r0, ls0, rs0] = ["z", "l0", "r0", "ls0", "rs0"].map(|key| r.n(key));
    r.lev(z.clone(), ZERO, &[]);
    r.need_fact(np_lsubst1(l.clone(), p.clone(), z.clone(), l0.clone()));
    r.need_fact(np_lsubst1(rr.clone(), p.clone(), z, r0.clone()));
    r.need_fact(cl_simp(l0, ls0.clone()));
    r.need_fact(cl_simp(r0, rs0.clone()));
    if rule == "np-level-bc-first-stop" {
        // `if ← leqCore fuel l0 r0 diff then … else pure false`: `none` or `some false` is the
        // result.
        r.s.boolean(r.g.clone(), res.clone());
        r.need_fact(cl_leq(f.clone(), ls0, rs0, d.clone(), res.clone()));
    } else {
        // `then let ls := simplify (subst [p] [.succ (.param p)] l); …; leqCore fuel ls rs diff`.
        let [sp, l1, r1, ls1, rs1] = ["sp", "l1", "r1", "ls1", "rs1"].map(|key| r.n(key));
        r.need_fact(cl_leq(f.clone(), ls0, rs0, d.clone(), c(2)));
        let [q, _] = r.lev(sp.clone(), SUCC, &[]).fields;
        r.lev(q, PARAM, std::slice::from_ref(&p));
        r.need_fact(np_lsubst1(l.clone(), p.clone(), sp.clone(), l1.clone()));
        r.need_fact(np_lsubst1(rr.clone(), p.clone(), sp, r1.clone()));
        r.need_fact(cl_simp(l1, ls1.clone()));
        r.need_fact(cl_simp(r1, rs1.clone()));
        r.need_fact(cl_leq(f.clone(), ls1, rs1, d.clone(), res.clone()));
    }
    r.give_fact(cl_by_cases(f, p, l, rr, d, res));
}
