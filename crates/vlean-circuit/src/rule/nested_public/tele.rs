//! The `tele` rules of the nested public certificate (`docs/nested-public/tele.md`): list prefixes
//! and suffixes and the telescope functions of con-leche, one rule per case of the function
//! (N2 §1.4). A list `a :: as` is the array `Concat([a], as)` (N2 §0).

use super::contract::{np_drop_l, np_pi_all, np_strip, np_strip_l, np_take};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-tele-take-zero" => take_zero(r),
        "np-tele-take-nil" => take_nil(r),
        "np-tele-take-cons" => take_cons(r),
        "np-tele-dropl-zero" => drop_zero(r),
        "np-tele-dropl-nil" => drop_nil(r),
        "np-tele-dropl-cons" => drop_cons(r),
        "np-tele-strip-zero" => strip_zero(r, false),
        "np-tele-strip-step" => strip_step(r, false),
        "np-tele-stripl-zero" => strip_zero(r, true),
        "np-tele-stripl-step" => strip_step(r, true),
        "np-tele-piall-step" => piall_step(r),
        "np-tele-piall-stop" => piall_stop(r),
        _ => unreachable!("{rule} has no tele implementation"),
    }
}

/// Constrain the array `a` to be `[]`.
pub(super) fn nil(r: &mut Rule<'_>, a: E) {
    let [snoc, ..] = r.ea(a);
    r.eq(snoc, c(0));
}

/// Constrain `out = x :: tail`, that is `single = [x]` (over the empty array `nil`) and
/// `Concat(single, tail) = out`.
pub(super) fn cons(r: &mut Rule<'_>, nil_: E, single: E, x: E, tail: E, out: E) {
    nil(r, nil_.clone());
    r.array(false, single.clone(), nil_, x);
    r.need(Bus::Concat, [single, tail, out]);
}

/// `List.take` (Lean core `Init/Data/List/Basic.lean:903`): `| 0, _ => []`.
fn take_zero(r: &mut Rule<'_>) {
    let (xs, p) = (r.n("xs"), r.n("p"));
    nil(r, p.clone());
    r.give_fact(np_take(xs, c(0), p));
}

/// `List.take`: `| _+1, [] => []`.
fn take_nil(r: &mut Rule<'_>) {
    let [xs, n, p] = ["xs", "n", "p"].map(|key| r.n(key));
    nil(r, xs.clone());
    nil(r, p.clone());
    r.give_fact(np_take(xs, n + c(1), p));
}

/// `List.take`: `| n+1, a::as => a :: take n as`.
fn take_cons(r: &mut Rule<'_>) {
    let [xs, n, a, nil_, single, tail, q, p] =
        ["xs", "n", "a", "nil", "single", "tail", "q", "p"].map(|key| r.n(key));
    cons(
        r,
        nil_.clone(),
        single.clone(),
        a.clone(),
        tail.clone(),
        xs.clone(),
    );
    r.need_fact(np_take(tail, n.clone(), q.clone()));
    cons(r, nil_, single, a, q, p.clone());
    r.give_fact(np_take(xs, n + c(1), p));
}

/// `List.drop` (Lean core `Init/Data/List/Basic.lean:926`): `| 0, as => as`.
fn drop_zero(r: &mut Rule<'_>) {
    let xs = r.n("xs");
    r.give_fact(np_drop_l(xs.clone(), c(0), xs));
}

/// `List.drop`: `| _+1, [] => []`.
fn drop_nil(r: &mut Rule<'_>) {
    let [xs, n, ys] = ["xs", "n", "ys"].map(|key| r.n(key));
    nil(r, xs.clone());
    nil(r, ys.clone());
    r.give_fact(np_drop_l(xs, n + c(1), ys));
}

/// `List.drop`: `| n+1, _::as => drop n as`.
fn drop_cons(r: &mut Rule<'_>) {
    let [xs, n, a, nil_, single, tail, ys] =
        ["xs", "n", "a", "nil", "single", "tail", "ys"].map(|key| r.n(key));
    cons(r, nil_, single, a, tail.clone(), xs.clone());
    r.need_fact(np_drop_l(tail, n.clone(), ys.clone()));
    r.give_fact(np_drop_l(xs, n + c(1), ys));
}

/// `stripPis` (K10, con-leche `Kernel/ExprOps.lean:881`), and `stripLams` (`:873`) when `lams`:
/// `| 0, e => some ([], e)`.
fn strip_zero(r: &mut Rule<'_>, lams: bool) {
    let (e, ds) = (r.n("e"), r.n("ds"));
    nil(r, ds.clone());
    let fact = if lams { np_strip_l } else { np_strip };
    r.give_fact(fact(e.clone(), c(0), ds, e));
}

/// `stripPis`: `| k + 1, .forallE ty b => (stripPis k b).map fun (bs, e) => (ty :: bs, e)`, and
/// `stripLams`: `| k + 1, .lam ty b => (stripLams k b).map fun (bs, e) => (ty :: bs, e)`.
fn strip_step(r: &mut Rule<'_>, lams: bool) {
    let [e, k, ty, b, bs, body, nil_, single, ds] =
        ["e", "k", "ty", "b", "bs", "body", "nil", "single", "ds"].map(|key| r.n(key));
    r.ex(
        e.clone(),
        if lams { LAM } else { PI },
        &[ty.clone(), b.clone()],
    );
    let fact = if lams { np_strip_l } else { np_strip };
    r.need_fact(fact(b, k.clone(), bs.clone(), body.clone()));
    cons(r, nil_, single, ty, bs, ds.clone());
    r.give_fact(fact(e, k + c(1), ds, body));
}

/// `Expr.piBinders` (K11, con-leche `Kernel/Inductives/FieldTele.lean:47`):
/// `| .forallE ty b => let (bs, e) := piBinders b; (ty :: bs, e)`.
fn piall_step(r: &mut Rule<'_>) {
    let [e, ty, b, k, bs, res, nil_, single, ds] =
        ["e", "ty", "b", "k", "bs", "res", "nil", "single", "ds"].map(|key| r.n(key));
    r.ex(e.clone(), PI, &[ty.clone(), b.clone()]);
    r.need_fact(np_pi_all(b, k.clone(), bs.clone(), res.clone()));
    cons(r, nil_, single, ty, bs, ds.clone());
    r.give_fact(np_pi_all(e, k + c(1), ds, res));
}

/// `Expr.piBinders`: `| e => ([], e)`, where `e` is not a `.forallE`.
fn piall_stop(r: &mut Rule<'_>) {
    let (e, ds) = (r.n("e"), r.n("ds"));
    let node = expression(&mut r.s, &r.g, e.clone());
    let is_pi = r.s.is_zero(&r.g, node.kind - c(PI));
    r.eq(is_pi, c(0));
    nil(r, ds.clone());
    r.give_fact(np_pi_all(e.clone(), c(0), ds, e));
}
