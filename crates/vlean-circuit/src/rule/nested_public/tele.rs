//! The `tele` rules of the nested public certificate (`docs/nested-public/tele.md`): list prefixes
//! and suffixes and the telescope functions of con-leche, one rule per case of the function
//! (N2 §1.4). A list `a :: as` is the array `Concat([a], as)` (N2 §0).

use super::contract::{np_drop_l, np_take};
use crate::air::{c, Bus, E};
use crate::rule::Rule;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-tele-take-zero" => take_zero(r),
        "np-tele-take-nil" => take_nil(r),
        "np-tele-take-cons" => take_cons(r),
        "np-tele-dropl-zero" => drop_zero(r),
        "np-tele-dropl-nil" => drop_nil(r),
        "np-tele-dropl-cons" => drop_cons(r),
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
