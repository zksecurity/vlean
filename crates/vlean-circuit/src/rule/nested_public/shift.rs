//! The `shift` rules of the nested public certificate (`docs/nested-public/shift.md`): con-leche's
//! bound-variable operations, one rule per case of the function (`docs/nested-public/contract.md`
//! §1.1).

use super::contract::{
    np_abs1, np_abs_pre, np_close_l, np_close_t, np_drop, np_erase, np_inst1, np_inst_l,
    np_inst_lift, np_lift, np_linst, np_lsubst, np_lsubst_a, np_map, np_range, np_rep_f,
    np_reverse, np_take, Fact,
};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        // Identity equations in Proof/Families/NestedShiftBounds.lean. At fvar i
        // the store enforces (lbr, fvb) = (0, i + 1) and takes lpb from its type.
        "np-shift-inst1-skip" => skip(r, |e| e.lbr, r.n("d"), inst1_f),
        "np-shift-instl-skip" => skip(r, |e| e.lbr, r.n("d"), instl_f),
        "np-shift-lift-skip" => skip(r, |e| e.lbr, r.n("c"), lift_f),
        "np-shift-instlift-skip" => skip(r, |e| e.lbr, r.n("d"), instlift_f),
        "np-shift-abs1-skip" => skip(r, |e| e.fvb, r.n("i"), abs1_f),
        "np-shift-linst-skip" => skip(r, |e| e.lpb, c(0), linst_f),
        "np-shift-inst1-eq" | "np-shift-inst1-gt" => inst1_leaf(r, rule),
        // `Kernel/ExprOps.lean` `instantiate1`, `| .bvar i => … else .bvar i` (`i < d`).
        "np-shift-inst1-below" => below(r, "i", "d", inst1_f),
        // `instantiate1`, `| .fvar idx ty => .fvar idx ty`.
        "np-shift-inst1-fvar" => same(r, FVAR, inst1_f),
        // `instantiate1`, `| .sort u => .sort u`.
        "np-shift-inst1-sort" => same(r, SORT, inst1_f),
        // `instantiate1`, `| .const n us => .const n us`.
        "np-shift-inst1-const" => same(r, CONST, inst1_f),
        "np-shift-inst1-app" => inst1_app(r),
        "np-shift-inst1-lam" => inst1_binder(r, LAM),
        "np-shift-inst1-pi" => inst1_binder(r, PI),
        "np-shift-inst1-let" => inst1_let(r),
        // `instantiate1`, `| .lit l => .lit l` (a `NAT` or `STR` node).
        "np-shift-inst1-lit" => same(r, LIT, inst1_f),
        "np-shift-inst1-proj" => inst1_proj(r),
        // `Kernel/ExprOps.lean` `instantiateList`, `| .bvar j => if j < d then .bvar j`.
        "np-shift-instl-below" => below(r, "j", "d", instl_f),
        // `instantiateList`, `… else if h : j - d < vs.length then instantiateList vs[j - d]
        // (vs.take (j - d)) d`.
        "np-shift-instl-hit" => instl_hit(r),
        "np-shift-reverse-nil" => {
            let nil = r.n("nil");
            super::tele::nil(r, nil.clone());
            r.give_fact(np_reverse(nil.clone(), nil));
        }
        "np-shift-reverse-cons" => {
            let [vs, xs, x, tail, p, nil, single] =
                ["vs", "xs", "x", "tail", "p", "nil", "single"].map(|k| r.n(k));
            super::tele::cons(r, nil, single, x.clone(), tail.clone(), vs.clone());
            r.array(false, xs.clone(), p.clone(), x);
            r.need_fact(np_reverse(tail, p));
            r.give_fact(np_reverse(vs, xs));
        }
        // instantiateList_bvar_reverseSubs. The selected fvar is invariant
        // under the prefix. Get in binder order shares the older prefixes.
        "np-shift-instl-fvhit" => {
            let [e, vs, xs, d, j, out] = ["e", "vs", "xs", "d", "j", "out"].map(|k| r.n(k));
            r.ex(e.clone(), BVAR, std::slice::from_ref(&j));
            r.need_fact(np_reverse(vs.clone(), xs.clone()));
            let [_, _, _, len, ..] = r.ea(xs.clone());
            r.le(d.clone(), j.clone());
            let k = j - d.clone();
            r.lt(k.clone(), len.clone());
            r.need(Bus::Get, [xs, len - c(1) - k, out.clone()]);
            r.ex(out.clone(), FVAR, &[]);
            r.give_fact(np_inst_l(e, vs, d, out));
        }
        // `instantiateList`, `… else .bvar (j - vs.length)`.
        "np-shift-instl-high" => list_high(r, np_inst_l),
        // `instantiateList`, `| .fvar idx ty => .fvar idx ty`.
        "np-shift-instl-fvar" => same(r, FVAR, instl_f),
        // `instantiateList`, `| .sort u => .sort u`.
        "np-shift-instl-sort" => same(r, SORT, instl_f),
        // `instantiateList`, `| .const n us => .const n us`.
        "np-shift-instl-const" => same(r, CONST, instl_f),
        // `instantiateList`, `| .lit l => .lit l` (a `NAT` or `STR` node).
        "np-shift-instl-lit" => same(r, LIT, instl_f),
        // `instantiateList`, `| .app f a`, `| .lam ty body`, `| .forallE ty body`,
        // `| .letE ty val body` and `| .proj s i e`: the same walk on every child, `d + 1` under
        // a binder.
        "np-shift-instl-app" => congruence(r, APP, at_depth(r, "vs", "d", np_inst_l)),
        "np-shift-instl-lam" => congruence(r, LAM, at_depth(r, "vs", "d", np_inst_l)),
        "np-shift-instl-pi" => congruence(r, PI, at_depth(r, "vs", "d", np_inst_l)),
        "np-shift-instl-let" => congruence(r, LET, at_depth(r, "vs", "d", np_inst_l)),
        "np-shift-instl-proj" => congruence(r, PROJ, at_depth(r, "vs", "d", np_inst_l)),
        // `Kernel/ExprOps.lean` `liftLooseBVars`, `| c, .bvar i => if i ≥ c then .bvar (i +
        // amount)`.
        "np-shift-lift-var" => lift_var(r),
        // `liftLooseBVars`, `… else .bvar i` (`i < c`).
        "np-shift-lift-below" => below(r, "i", "c", lift_f),
        // `liftLooseBVars`, `| _, .fvar i ty => .fvar i ty`.
        "np-shift-lift-fvar" => same(r, FVAR, lift_f),
        // `liftLooseBVars`, `| _, .sort u => .sort u`.
        "np-shift-lift-sort" => same(r, SORT, lift_f),
        // `liftLooseBVars`, `| _, .const n us => .const n us`.
        "np-shift-lift-const" => same(r, CONST, lift_f),
        // `liftLooseBVars`, `| _, .lit l => .lit l` (a `NAT` or `STR` node).
        "np-shift-lift-lit" => same(r, LIT, lift_f),
        // `liftLooseBVars`, `| c, .app a b`, `| c, .lam ty body`, `| c, .forallE ty body`,
        // `| c, .letE ty v body` and `| c, .proj s i e`: `c + 1` under a binder.
        "np-shift-lift-app" => congruence(r, APP, at_depth(r, "n", "c", np_lift)),
        "np-shift-lift-lam" => congruence(r, LAM, at_depth(r, "n", "c", np_lift)),
        "np-shift-lift-pi" => congruence(r, PI, at_depth(r, "n", "c", np_lift)),
        "np-shift-lift-let" => congruence(r, LET, at_depth(r, "n", "c", np_lift)),
        "np-shift-lift-proj" => congruence(r, PROJ, at_depth(r, "n", "c", np_lift)),
        // `Kernel/ExprOps.lean` `instantiateLift`, `| .bvar j => if j < d then .bvar j`.
        "np-shift-instlift-below" => below(r, "j", "d", instlift_f),
        // `instantiateLift`, `… else if h : j - d < vs.length then Expr.liftLooseBVars d 0
        // vs[j - d]`.
        "np-shift-instlift-hit" => instlift_hit(r),
        // `instantiateLift`, `… else .bvar (j - vs.length)`.
        "np-shift-instlift-high" => list_high(r, np_inst_lift),
        // `instantiateLift`, `| .fvar idx ty => .fvar idx ty`.
        "np-shift-instlift-fvar" => same(r, FVAR, instlift_f),
        // `instantiateLift`, `| .sort u => .sort u`.
        "np-shift-instlift-sort" => same(r, SORT, instlift_f),
        // `instantiateLift`, `| .const n us => .const n us`.
        "np-shift-instlift-const" => same(r, CONST, instlift_f),
        // `instantiateLift`, `| .lit l => .lit l` (a `NAT` or `STR` node).
        "np-shift-instlift-lit" => same(r, LIT, instlift_f),
        // `instantiateLift`, `| .app f a`, `| .lam ty body`, `| .forallE ty body`,
        // `| .letE ty val body` and `| .proj s i e`: `d + 1` under a binder.
        "np-shift-instlift-app" => congruence(r, APP, at_depth(r, "vs", "d", np_inst_lift)),
        "np-shift-instlift-lam" => congruence(r, LAM, at_depth(r, "vs", "d", np_inst_lift)),
        "np-shift-instlift-pi" => congruence(r, PI, at_depth(r, "vs", "d", np_inst_lift)),
        "np-shift-instlift-let" => congruence(r, LET, at_depth(r, "vs", "d", np_inst_lift)),
        "np-shift-instlift-proj" => congruence(r, PROJ, at_depth(r, "vs", "d", np_inst_lift)),
        // `Kernel/ExprOps.lean` `dropVars`, `| 0, e => e`.
        "np-shift-drop-zero" => {
            let e = r.n("e");
            r.give_fact(np_drop(e.clone(), c(0), e));
        }
        // `dropVars`, `| n + 1, e => dropVars n (e.instantiate1 (.sort .zero))`.
        "np-shift-drop-step" => drop_step(r),
        // `Kernel/ExprOps.lean` `abstract1`, `| .bvar i => .bvar i`.
        "np-shift-abs1-bvar" => same(r, BVAR, abs1_f),
        // `abstract1`, `| .fvar idx ty => if idx = d then .bvar k` (`d` is the bus's `i`).
        "np-shift-abs1-hit" => abs1_hit(r),
        // `abstract1`, `… else .fvar idx ty`.
        "np-shift-abs1-keep" => abs1_keep(r),
        // `abstract1`, `| .sort u => .sort u`.
        "np-shift-abs1-sort" => same(r, SORT, abs1_f),
        // `abstract1`, `| .const n us => .const n us`.
        "np-shift-abs1-const" => same(r, CONST, abs1_f),
        // `abstract1`, `| .lit l => .lit l` (a `NAT` or `STR` node).
        "np-shift-abs1-lit" => same(r, LIT, abs1_f),
        // `abstract1`, `| .app f a`, `| .lam ty body`, `| .forallE ty body`,
        // `| .letE ty val body` and `| .proj s i e`: `k + 1` under a binder.
        "np-shift-abs1-app" => congruence(r, APP, at_depth(r, "i", "k", np_abs1)),
        "np-shift-abs1-lam" => congruence(r, LAM, at_depth(r, "i", "k", np_abs1)),
        "np-shift-abs1-pi" => congruence(r, PI, at_depth(r, "i", "k", np_abs1)),
        "np-shift-abs1-let" => congruence(r, LET, at_depth(r, "i", "k", np_abs1)),
        "np-shift-abs1-proj" => congruence(r, PROJ, at_depth(r, "i", "k", np_abs1)),
        // `Kernel/Inductives/RecCheck.lean` `Expr.abstractPrefix`, `| 0, _, e => e`.
        "np-shift-abspre-zero" => {
            let (cursor, e) = (r.n("c"), r.n("e"));
            r.give_fact(np_abs_pre(c(0), cursor, e.clone(), e));
        }
        // `abstractPrefix`, `| k + 1, c, e => abstractPrefix k (c + 1) (e.abstract1 k c)`.
        "np-shift-abspre-step" => abspre_step(r),
        // `Kernel/Level.lean` `Expr.instantiateLevelParams`, `| .bvar i => .bvar i`.
        "np-shift-linst-bvar" => same(r, BVAR, linst_f),
        // `instantiateLevelParams`, `| .fvar idx ty => .fvar idx (ty.instantiateLevelParams ks
        // us)`.
        "np-shift-linst-fvar" => linst_fvar(r),
        // `instantiateLevelParams`, `| .sort u => .sort (Level.subst ks us u)`.
        "np-shift-linst-sort" => linst_sort(r),
        // `instantiateLevelParams`, `| .const n vs => .const n (vs.map (Level.subst ks us))`.
        "np-shift-linst-const" => linst_const(r),
        // `instantiateLevelParams`, `| .lit l => .lit l` (a `NAT` or `STR` node).
        "np-shift-linst-lit" => same(r, LIT, linst_f),
        // `instantiateLevelParams`, `| .app f a`, `| .lam ty body`, `| .forallE ty body`,
        // `| .letE ty val body` and `| .proj s i e`: the same substitution on every child.
        "np-shift-linst-app" => congruence(r, APP, linst_at(r)),
        "np-shift-linst-lam" => congruence(r, LAM, linst_at(r)),
        "np-shift-linst-pi" => congruence(r, PI, linst_at(r)),
        "np-shift-linst-let" => congruence(r, LET, linst_at(r)),
        "np-shift-linst-proj" => congruence(r, PROJ, linst_at(r)),
        // `List.map`, `| [] => []`, at any operation but 3 and 12.
        "np-shift-map-nil" => map_nil(r),
        // `List.map`, `| a :: as => f a :: map f as`, at each operation `f` of `NpMap` but 3, and
        // at each case of `fvarTypeD` for operation 9.
        "np-shift-map-inst1" => map_cons(r, 1),
        "np-shift-map-lift" => map_cons(r, 2),
        // Operation 3 is `List.mapIdx (fun j d => d.liftLooseBVars n1 j)` (`IotaEq.lean:112`),
        // defined as `go as #[]` (core `Init/Data/List/MapIdx.lean:55–60`): its facts are
        // `NpMap(3, n1, 0, j, acc, la, xs, ys)`, `ys = go (xs.drop j) acc`, and readers of
        // `mapIdx` pass `(j, acc) = (0, nil)`. `go`, `| [], acc => acc.toList`.
        "np-shift-map-go-nil" => map_go_nil(r, 3),
        // `go`, `| a :: as, acc => go as (acc.push (f acc.size a))`.
        "np-shift-map-go-cons" => map_go_cons(r, 3),
        // Operation 12 is `grpHoles hi grp = grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty`
        // (`Verify/Inductives/PosDeriv.lean:84–85`) over the types, `hi = n1`, ported as
        // `mapIdx.go` with operation 3's state: readers pass `(j, acc) = (0, nil)`. `go`,
        // `| [], acc => acc.toList`.
        "np-shift-map-hole-go-nil" => map_go_nil(r, 12),
        // `go`, `| a :: as, acc => go as (acc.push (f acc.size a))`.
        "np-shift-map-hole-go-cons" => map_go_cons(r, 12),
        "np-shift-map-drop" => map_cons(r, 4),
        "np-shift-map-droplift" => map_cons(r, 5),
        "np-shift-map-abspre" => map_cons(r, 6),
        "np-shift-map-repf" => map_cons(r, 7),
        "np-shift-map-linst" => map_cons(r, 8),
        // `Kernel/ExprOps.lean` `fvarTypeD`, `| .fvar _ ty => ty`.
        "np-shift-map-fvtype-fvar" => map_cons(r, 9),
        // `fvarTypeD`, `| e => e`.
        "np-shift-map-fvtype-other" => map_cons(r, 90),
        "np-shift-map-instlift" => map_cons(r, 10),
        "np-shift-map-erase" => map_cons(r, 11),
        // NestedTelescope.closeAt abstracts each domain over the binders before it.
        "np-shift-range-skip" => skip(r, |e| e.fvb, r.n("i"), range_f),
        "np-shift-range-keep" | "np-shift-range-hit" => range_var(r, rule),
        "np-shift-range-app" => range_children(r, APP),
        "np-shift-range-lam" => range_children(r, LAM),
        "np-shift-range-pi" => range_children(r, PI),
        "np-shift-range-let" => range_children(r, LET),
        "np-shift-range-proj" => range_children(r, PROJ),
        "np-shift-abspre-range" => {
            let [e, n, cursor, out] = ["e", "n", "c", "out"].map(|k| r.n(k));
            r.need_fact(np_range(
                e.clone(),
                c(0),
                n.clone(),
                cursor.clone(),
                out.clone(),
            ));
            r.give_fact(np_abs_pre(n, cursor, e, out));
        }
        "np-shift-closet-nil" => close_nil(r, np_close_t),
        "np-shift-closet-cons" => close_cons(r, PI, np_close_t),
        "np-shift-closel-nil" => close_nil(r, np_close_l),
        "np-shift-closel-cons" => close_cons(r, LAM, np_close_l),
        _ => unreachable!("{rule} has no shift implementation"),
    }
}

/// `Expr.instantiate1 e v d` (K1, con-leche `Kernel/ExprOps.lean:28–40`) on a term whose result
/// is not built from children.
fn inst1_leaf(r: &mut Rule<'_>, rule: &str) {
    let (e, v, d) = (r.n("e"), r.n("v"), r.n("d"));
    let out = match rule {
        // `| .bvar i => if i = d then v`.
        "np-shift-inst1-eq" => {
            r.ex(e.clone(), BVAR, std::slice::from_ref(&d));
            v.clone()
        }
        // `… else if i > d then .bvar (i - 1)`.
        _ => {
            let (i, out) = (r.n("i"), r.n("out"));
            r.ex(e.clone(), BVAR, std::slice::from_ref(&i));
            r.lt(d.clone(), i.clone());
            r.ex(out.clone(), BVAR, &[i - c(1)]);
            out
        }
    };
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .app f a => .app (instantiate1 f v d) (instantiate1 a v d)`.
fn inst1_app(r: &mut Rule<'_>) {
    let [e, v, d, f, a, f2, a2, out] =
        ["e", "v", "d", "f", "a", "f_prime", "a_prime", "out"].map(|key| r.n(key));
    r.ex(e.clone(), APP, &[f.clone(), a.clone()]);
    r.ex(out.clone(), APP, &[f2.clone(), a2.clone()]);
    r.need_fact(np_inst1(f, v.clone(), d.clone(), f2));
    r.need_fact(np_inst1(a, v.clone(), d.clone(), a2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .lam ty body => .lam (instantiate1 ty v d) (instantiate1 body v (d + 1))`, and the same
/// for `.forallE` (`kind = PI`).
fn inst1_binder(r: &mut Rule<'_>, kind: u32) {
    let [e, v, d, t, b, t2, b2, out] =
        ["e", "v", "d", "t", "b", "t_prime", "b_prime", "out"].map(|key| r.n(key));
    r.ex(e.clone(), kind, &[t.clone(), b.clone()]);
    r.ex(out.clone(), kind, &[t2.clone(), b2.clone()]);
    r.need_fact(np_inst1(t, v.clone(), d.clone(), t2));
    r.need_fact(np_inst1(b, v.clone(), d.clone() + c(1), b2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .letE ty val body => .letE (instantiate1 ty v d) (instantiate1 val v d)
/// (instantiate1 body v (d + 1))`.
fn inst1_let(r: &mut Rule<'_>) {
    let [e, v, d, t, x, b, t2, x2, b2, out] = [
        "e", "v", "d", "t", "x", "b", "t_prime", "x_prime", "b_prime", "out",
    ]
    .map(|key| r.n(key));
    r.ex(e.clone(), LET, &[t.clone(), x.clone(), b.clone()]);
    r.ex(out.clone(), LET, &[t2.clone(), x2.clone(), b2.clone()]);
    r.need_fact(np_inst1(t, v.clone(), d.clone(), t2));
    r.need_fact(np_inst1(x, v.clone(), d.clone(), x2));
    r.need_fact(np_inst1(b, v.clone(), d.clone() + c(1), b2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// `| .proj s i e => .proj s i (instantiate1 e v d)`.
fn inst1_proj(r: &mut Rule<'_>) {
    let [e, v, d, t, t2, out] = ["e", "v", "d", "t", "t_prime", "out"].map(|key| r.n(key));
    let [s, i, target] = r.ex(e.clone(), PROJ, &[]).fields;
    r.eq(target, t.clone());
    r.ex(out.clone(), PROJ, &[s, i, t2.clone()]);
    r.need_fact(np_inst1(t, v.clone(), d.clone(), t2));
    r.give_fact(np_inst1(e, v, d, out));
}

/// The kind `same` reads as `.lit l`: a `NAT` or a `STR` node.
const LIT: u32 = u32::MAX;

/// A case that returns its input `e`, a term of kind `kind` (`LIT`: either literal kind); the row
/// concludes `fact(e, e)`.
fn same<const N: usize>(r: &mut Rule<'_>, kind: u32, fact: fn(&Rule<'_>, E, E) -> Fact<N>) {
    let e = r.n("e");
    if kind == LIT {
        let node = expression(&mut r.s, &r.g, e.clone());
        let nat = r.s.is_zero(&r.g, node.kind.clone() - c(NAT));
        let string = r.s.is_zero(&r.g, node.kind - c(STR));
        r.eq(nat + string, c(1));
    } else {
        r.ex(e.clone(), kind, &[]);
    }
    let fact = fact(r, e.clone(), e);
    r.give_fact(fact);
}

/// The conclusion repeats the input id. No output or bound is supplied by the row.
fn skip<const N: usize>(
    r: &mut Rule<'_>,
    bound: fn(Expr) -> E,
    cutoff: E,
    fact: fn(&Rule<'_>, E, E) -> Fact<N>,
) {
    let e = r.n("e");
    let node = expression(&mut r.s, &r.g, e.clone());
    r.le(bound(node), cutoff);
    r.give_fact(fact(r, e.clone(), e));
}

/// The case `.bvar i` with `i` (the field `index`) below the field `cutoff`, which returns its
/// input.
fn below<const N: usize>(
    r: &mut Rule<'_>,
    index: &str,
    cutoff: &str,
    fact: fn(&Rule<'_>, E, E) -> Fact<N>,
) {
    let (e, i, cutoff) = (r.n("e"), r.n(index), r.n(cutoff));
    r.ex(e.clone(), BVAR, std::slice::from_ref(&i));
    r.lt(i, cutoff);
    let fact = fact(r, e.clone(), e);
    r.give_fact(fact);
}

/// The facts of the walks at the row's fixed arguments, from `e` to `out`.
fn inst1_f(r: &Rule<'_>, e: E, out: E) -> Fact<4> {
    np_inst1(e, r.n("v"), r.n("d"), out)
}
fn instl_f(r: &Rule<'_>, e: E, out: E) -> Fact<4> {
    np_inst_l(e, r.n("vs"), r.n("d"), out)
}
fn lift_f(r: &Rule<'_>, e: E, out: E) -> Fact<4> {
    np_lift(e, r.n("n"), r.n("c"), out)
}
fn instlift_f(r: &Rule<'_>, e: E, out: E) -> Fact<4> {
    np_inst_lift(e, r.n("vs"), r.n("d"), out)
}
fn abs1_f(r: &Rule<'_>, e: E, out: E) -> Fact<4> {
    np_abs1(e, r.n("i"), r.n("k"), out)
}
fn linst_f(r: &Rule<'_>, e: E, out: E) -> Fact<3> {
    np_linst(e, r.n("us"), out)
}

/// A walk's fact `bus(x, a, depth + under, y)` at a child `x` under `under` more binders, for the
/// row's fields `a` and `depth`.
fn at_depth<const N: usize>(
    r: &Rule<'_>,
    a: &str,
    depth: &str,
    bus: fn(E, E, E, E) -> Fact<N>,
) -> impl Fn(E, u32, E) -> Fact<N> {
    let (a, depth) = (r.n(a), r.n(depth));
    move |x, under, y| {
        let depth = if under == 0 {
            depth.clone()
        } else {
            depth.clone() + c(under)
        };
        bus(x, a.clone(), depth, y)
    }
}

/// The congruence case of a walk at a term of kind `kind` (`app`, `lam`, `pi`, `let`, `proj`):
/// `out` is `e` with every child `x` replaced by its image `x'`, where `fact(x, under, x')` is the
/// walk at a child under `under` more binders; the row concludes `fact(e, 0, out)`.
fn congruence<const N: usize>(r: &mut Rule<'_>, kind: u32, fact: impl Fn(E, u32, E) -> Fact<N>) {
    let children: &[(&str, &str, u32)] = match kind {
        APP => &[("f", "f_prime", 0), ("a", "a_prime", 0)],
        LAM | PI => &[("t", "t_prime", 0), ("b", "b_prime", 1)],
        LET => &[
            ("t", "t_prime", 0),
            ("x", "x_prime", 0),
            ("b", "b_prime", 1),
        ],
        _ => &[("t", "t_prime", 0)],
    };
    let (e, out) = (r.n("e"), r.n("out"));
    let xs: Vec<_> = children.iter().map(|(x, _, _)| r.n(x)).collect();
    let ys: Vec<_> = children.iter().map(|(_, y, _)| r.n(y)).collect();
    if kind == PROJ {
        let [s, i, target] = r.ex(e.clone(), PROJ, &[]).fields;
        r.eq(target, xs[0].clone());
        r.ex(out.clone(), PROJ, &[s, i, ys[0].clone()]);
    } else {
        r.ex(e.clone(), kind, &xs);
        r.ex(out.clone(), kind, &ys);
    }
    for ((x, y), (_, _, under)) in xs.into_iter().zip(ys).zip(children) {
        r.need_fact(fact(x, *under, y));
    }
    r.give_fact(fact(e, 0, out));
}

/// `instantiateList` at `bvar j` with `d <= j` and `j - d < vs.length`: the result is
/// `instantiateList vs[j - d] (vs.take (j - d)) d`.
fn instl_hit(r: &mut Rule<'_>) {
    let [e, vs, d, j, x, p, out] = ["e", "vs", "d", "j", "x", "p", "out"].map(|key| r.n(key));
    r.ex(e.clone(), BVAR, std::slice::from_ref(&j));
    let [_, _, _, len, _, _] = r.ea(vs.clone());
    r.le(d.clone(), j.clone());
    r.lt(j.clone() - d.clone(), len);
    r.need(Bus::Get, [vs.clone(), j.clone() - d.clone(), x.clone()]);
    r.need_fact(np_take(vs.clone(), j - d.clone(), p.clone()));
    r.need_fact(np_inst_l(x, p, d.clone(), out.clone()));
    r.give_fact(np_inst_l(e, vs, d, out));
}

/// `instantiateList` or `instantiateLift` at `bvar j` with `d <= j` and `vs.length <= j - d`:
/// the result is `.bvar (j - vs.length)`.
fn list_high(r: &mut Rule<'_>, bus: fn(E, E, E, E) -> Fact<4>) {
    let [e, vs, d, j, out] = ["e", "vs", "d", "j", "out"].map(|key| r.n(key));
    r.ex(e.clone(), BVAR, std::slice::from_ref(&j));
    let [_, _, _, len, _, _] = r.ea(vs.clone());
    r.le(d.clone(), j.clone());
    r.le(len.clone(), j.clone() - d.clone());
    r.ex(out.clone(), BVAR, &[j - len]);
    r.give_fact(bus(e, vs, d, out));
}

/// `liftLooseBVars n c (.bvar i)` with `i ≥ c`: `.bvar (i + n)`.
fn lift_var(r: &mut Rule<'_>) {
    let [e, n, cutoff, i, out] = ["e", "n", "c", "i", "out"].map(|key| r.n(key));
    r.ex(e.clone(), BVAR, std::slice::from_ref(&i));
    r.le(cutoff.clone(), i.clone());
    r.ex(out.clone(), BVAR, &[i + n.clone()]);
    r.give_fact(np_lift(e, n, cutoff, out));
}

/// `instantiateLift` at `bvar j` with `d <= j` and `j - d < vs.length`: the result is
/// `liftLooseBVars d 0 vs[j - d]`.
fn instlift_hit(r: &mut Rule<'_>) {
    let [e, vs, d, j, x, out] = ["e", "vs", "d", "j", "x", "out"].map(|key| r.n(key));
    r.ex(e.clone(), BVAR, std::slice::from_ref(&j));
    let [_, _, _, len, _, _] = r.ea(vs.clone());
    r.le(d.clone(), j.clone());
    r.lt(j.clone() - d.clone(), len);
    r.need(Bus::Get, [vs.clone(), j - d.clone(), x.clone()]);
    r.need_fact(np_lift(x, d.clone(), c(0), out.clone()));
    r.give_fact(np_inst_lift(e, vs, d, out));
}

/// `dropVars n e` with `n ≥ 1`: `dropVars (n - 1) (e.instantiate1 (.sort .zero))`.
fn drop_step(r: &mut Rule<'_>) {
    let [e, n, z, e2, out] = ["e", "n", "z", "e_prime", "out"].map(|key| r.n(key));
    r.lt(c(0), n.clone());
    let [level, _, _] = r.ex(z.clone(), SORT, &[]).fields;
    r.lev(level, ZERO, &[]);
    r.need_fact(np_inst1(e.clone(), z, c(0), e2.clone()));
    r.need_fact(np_drop(e2, n.clone() - c(1), out.clone()));
    r.give_fact(np_drop(e, n, out));
}

/// `abstract1 (.fvar i ty) i k = .bvar k`.
fn abs1_hit(r: &mut Rule<'_>) {
    let [e, i, k, out] = ["e", "i", "k", "out"].map(|key| r.n(key));
    r.ex(e.clone(), FVAR, std::slice::from_ref(&i));
    r.ex(out.clone(), BVAR, std::slice::from_ref(&k));
    r.give_fact(np_abs1(e, i, k, out));
}

/// `abstract1 (.fvar idx ty) i k = .fvar idx ty` for `idx ≠ i`.
fn abs1_keep(r: &mut Rule<'_>) {
    let [e, i, k, idx] = ["e", "i", "k", "idx"].map(|key| r.n(key));
    r.ex(e.clone(), FVAR, std::slice::from_ref(&idx));
    let same = r.s.is_zero(&r.g, idx - i.clone());
    r.eq(same, c(0));
    r.give_fact(np_abs1(e.clone(), i, k, e));
}

/// `abstractPrefix n c e` with `n ≥ 1`: `abstractPrefix (n - 1) (c + 1) (e.abstract1 (n - 1) c)`.
fn abspre_step(r: &mut Rule<'_>) {
    let [n, cursor, e, e2, out] = ["n", "c", "e", "e_prime", "out"].map(|key| r.n(key));
    r.lt(c(0), n.clone());
    let k = n.clone() - c(1);
    r.need_fact(np_abs1(e.clone(), k.clone(), cursor.clone(), e2.clone()));
    r.need_fact(np_abs_pre(k, cursor.clone() + c(1), e2, out.clone()));
    r.give_fact(np_abs_pre(n, cursor, e, out));
}

/// The fact `NpLInst(x, us, y)` at any child, for the row's `us`.
fn linst_at(r: &Rule<'_>) -> impl Fn(E, u32, E) -> Fact<3> {
    let us = r.n("us");
    move |x, _, y| np_linst(x, us.clone(), y)
}

/// `instantiateLevelParams (.fvar idx t) = .fvar idx t'` with `t' = t.instantiateLevelParams`.
fn linst_fvar(r: &mut Rule<'_>) {
    let [e, us, t, t2, out] = ["e", "us", "t", "t_prime", "out"].map(|key| r.n(key));
    let [idx, ty, _] = r.ex(e.clone(), FVAR, &[]).fields;
    r.eq(ty, t.clone());
    r.ex(out.clone(), FVAR, &[idx, t2.clone()]);
    r.need_fact(np_linst(t, us.clone(), t2));
    r.give_fact(np_linst(e, us, out));
}

/// `instantiateLevelParams (.sort u) = .sort u'` with `u' = Level.subst ks us u`.
fn linst_sort(r: &mut Rule<'_>) {
    let [e, us, u, u2, out] = ["e", "us", "u", "u_prime", "out"].map(|key| r.n(key));
    r.ex(e.clone(), SORT, std::slice::from_ref(&u));
    r.ex(out.clone(), SORT, std::slice::from_ref(&u2));
    r.need_fact(np_lsubst(u, us.clone(), u2));
    r.give_fact(np_linst(e, us, out));
}

/// `instantiateLevelParams (.const n ls) = .const n ls'` with `ls' = ls.map (Level.subst ks us)`.
fn linst_const(r: &mut Rule<'_>) {
    let [e, us, ls, ls2, out] = ["e", "us", "ls", "ls_prime", "out"].map(|key| r.n(key));
    let [slot, levels, _] = r.ex(e.clone(), CONST, &[]).fields;
    r.eq(levels, ls.clone());
    r.ex(out.clone(), CONST, &[slot, ls2.clone()]);
    r.need_fact(np_lsubst_a(ls, us.clone(), ls2));
    r.give_fact(np_linst(e, us, out));
}

/// `[].map f = []`, for any operation but 3 and 12 (`List.mapIdx`, ported as `mapIdx.go`).
fn map_nil(r: &mut Rule<'_>) {
    let [op, n1, n2, n3, ea, la, xs, ys] =
        ["op", "n1", "n2", "n3", "ea", "la", "xs", "ys"].map(|key| r.n(key));
    for go in [3, 12] {
        let is_go = r.s.is_zero(&r.g, op.clone() - c(go));
        r.eq(is_go, c(0));
    }
    for array in [&xs, &ys] {
        let [snoc, ..] = r.ea(array.clone());
        r.eq(snoc, c(0));
    }
    r.give_fact(np_map(op, n1, n2, n3, ea, la, xs, ys));
}

/// `(x :: xt).map f = f x :: xt.map f` (core `List.map`) for operation `op` of `NpMap`
/// (`docs/nested-public/contract.md` §1.1); `90` is operation 9 at a term that is not a free
/// variable.
fn map_cons(r: &mut Rule<'_>, op: u32) {
    let [n1, n2, n3, ea, la, xs, ys, x, y, xt, yt, nil, xh, yh] = [
        "n1", "n2", "n3", "ea", "la", "xs", "ys", "x", "y", "xt", "yt", "nil", "xh", "yh",
    ]
    .map(|key| r.n(key));
    // `xs = [x] ++ xt` and `ys = [y] ++ yt`, with `[x]`, `[y]` one-entry arrays over `nil`.
    let [snoc, ..] = r.ea(nil.clone());
    r.eq(snoc, c(0));
    r.array(false, xh.clone(), nil.clone(), x.clone());
    r.array(false, yh.clone(), nil, y.clone());
    r.need(Bus::Concat, [xh, xt.clone(), xs.clone()]);
    r.need(Bus::Concat, [yh, yt.clone(), ys.clone()]);
    let code = c(if op == 90 { 9 } else { op });
    let fact = |n2: E, xs, ys| {
        np_map(
            code.clone(),
            n1.clone(),
            n2,
            n3.clone(),
            ea.clone(),
            la.clone(),
            xs,
            ys,
        )
    };
    r.need_fact(fact(n2.clone(), xt, yt));
    match op {
        // `instantiate1 · v n1` with `v = ea[0]`.
        1 => {
            let v = r.n("v");
            r.need(Bus::Get, [ea.clone(), c(0), v.clone()]);
            r.need_fact(np_inst1(x, v, n1.clone(), y));
        }
        // `liftLooseBVars n1 n2`.
        2 => r.need_fact(np_lift(x, n1.clone(), n2.clone(), y)),
        // `dropVars n1`.
        4 => r.need_fact(np_drop(x, n1.clone(), y)),
        // `dropVars n1`, then `liftLooseBVars n2 n3`.
        5 => {
            let z = r.n("z");
            r.need_fact(np_drop(x, n1.clone(), z.clone()));
            r.need_fact(np_lift(z, n2.clone(), n3.clone(), y));
        }
        // `Expr.abstractPrefix n1 n2`.
        6 => r.need_fact(np_abs_pre(n1.clone(), n2.clone(), x, y)),
        // `replaceFVars` at `ea`.
        7 => r.need_fact(np_rep_f(x, ea.clone(), y)),
        // `instantiateLevelParams` at `la`.
        8 => r.need_fact(np_linst(x, la.clone(), y)),
        // `fvarTypeD (.fvar _ ty) = ty`.
        9 => {
            let [_, ty, _] = r.ex(x, FVAR, &[]).fields;
            r.eq(ty, y);
        }
        // `fvarTypeD e = e` at any other term.
        90 => {
            let node = expression(&mut r.s, &r.g, x.clone());
            let is_fvar = r.s.is_zero(&r.g, node.kind - c(FVAR));
            r.eq(is_fvar, c(0));
            r.eq(y, x);
        }
        // `instantiateLift · ea n1`.
        10 => r.need_fact(np_inst_lift(x, ea.clone(), n1.clone(), y)),
        // `eraseFVarTys`.
        _ => r.need_fact(np_erase(x, y)),
    }
    r.give_fact(fact(n2.clone(), xs, ys));
}

fn range_f(r: &Rule<'_>, e: E, out: E) -> Fact<5> {
    np_range(e, r.n("i"), r.n("n"), r.n("c"), out)
}

/// Expr.abstractRange at an fvar. The skip rule covers indices below i.
/// The guarded differences and the output index cannot wrap the field:
/// each natural is below 2^28 and even the sum of three is below the modulus.
fn range_var(r: &mut Rule<'_>, rule: &str) {
    let [e, i, n, cursor, idx] = ["e", "i", "n", "c", "idx"].map(|k| r.n(k));
    r.ex(e.clone(), FVAR, std::slice::from_ref(&idx));
    let end = i.clone() + n;
    if rule == "np-shift-range-keep" {
        r.le(end, idx);
        r.give_fact(range_f(r, e.clone(), e));
    } else {
        r.le(i, idx.clone());
        r.lt(idx.clone(), end.clone());
        let out = r.n("out");
        r.ex(out.clone(), BVAR, &[cursor + end - c(1) - idx]);
        r.give_fact(range_f(r, e, out));
    }
}

fn range_children(r: &mut Rule<'_>, kind: u32) {
    let [i, n, cursor] = ["i", "n", "c"].map(|k| r.n(k));
    congruence(r, kind, |x, under, y| {
        np_range(x, i.clone(), n.clone(), cursor.clone() + c(under), y)
    });
}

/// closeAt at the end of the list abstracts the body over all j binders.
fn close_nil(r: &mut Rule<'_>, bus: fn(E, E, E, E, E) -> Fact<5>) {
    let [ds, j, i, body, out] = ["ds", "j", "i", "body", "out"].map(|key| r.n(key));
    let [_, _, _, len, _, _] = r.ea(ds.clone());
    r.le(len, j.clone());
    r.need_fact(np_range(
        body.clone(),
        i.clone(),
        j.clone(),
        c(0),
        out.clone(),
    ));
    r.give_fact(bus(ds, j, i, body, out));
}

/// closeAt cons: the recursive result already accounts for this binder.
fn close_cons(r: &mut Rule<'_>, kind: u32, bus: fn(E, E, E, E, E) -> Fact<5>) {
    let [ds, j, i, body, dom, inner, abs, out] =
        ["ds", "j", "i", "body", "dom", "inner", "abs", "out"].map(|key| r.n(key));
    r.need(Bus::Get, [ds.clone(), j.clone(), dom.clone()]);
    r.need_fact(bus(
        ds.clone(),
        j.clone() + c(1),
        i.clone(),
        body.clone(),
        inner.clone(),
    ));
    r.need_fact(np_range(dom, i.clone(), j.clone(), c(0), abs.clone()));
    r.ex(out.clone(), kind, &[abs, inner]);
    r.give_fact(bus(ds, j, i, body, out));
}

/// `mapIdx.go f [] acc = acc.toList` at `xs.drop j = []` (`len(xs) <= j`): `ys = acc`, for
/// operation `op` (3 or 12).
fn map_go_nil(r: &mut Rule<'_>, op: u32) {
    let [n1, j, acc, la, xs] = ["n1", "n3", "ea", "la", "xs"].map(|key| r.n(key));
    let [_, _, _, len, _, _] = r.ea(xs.clone());
    r.le(len, j.clone());
    r.give_fact(np_map(c(op), n1, c(0), j, acc.clone(), la, xs, acc));
}

/// `mapIdx.go f (a :: as) acc = go as (acc.push (f acc.size a))` at `xs.drop j = a :: as`
/// (`Get(xs, j) = a`), with `f i a = a.liftLooseBVars n1 i` (operation 3) or
/// `f i ty = .fvar (n1 + i) ty` (operation 12).
fn map_go_cons(r: &mut Rule<'_>, op: u32) {
    let [n1, j, acc, la, xs, ys, x, y, acc2] =
        ["n1", "n3", "ea", "la", "xs", "ys", "x", "y", "ea_prime"].map(|key| r.n(key));
    r.need(Bus::Get, [xs.clone(), j.clone(), x.clone()]);
    let [_, _, _, size, _, _] = r.ea(acc.clone());
    r.array(false, acc2.clone(), acc.clone(), y.clone());
    if op == 3 {
        r.need_fact(np_lift(x, n1.clone(), size, y));
    } else {
        r.ex(y, FVAR, &[n1.clone() + size, x]);
    }
    let next = j.clone() + c(1);
    r.need_fact(np_map(
        c(op),
        n1.clone(),
        c(0),
        next,
        acc2,
        la.clone(),
        xs.clone(),
        ys.clone(),
    ));
    r.give_fact(np_map(c(op), n1, c(0), j, acc, la, xs, ys));
}
