//! The `classes` rules of the nested public certificate (`docs/nested-public/classes.md`):
//! con-leche's class reader (`Kernel/Inductives/ClassRead.lean`) and the class checks C20–C24 of
//! the relaxed certificate, one rule per case (N2 §1.13).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-classes-findn-miss-end" => findn_miss_end(r),
        "np-classes-findn-hit" => findn_hit(r),
        "np-classes-findn-step" => findn_step(r),
        _ => unreachable!("{rule} has no classes implementation"),
    }
}

/// `x ≠ y` on two naturals.
pub(super) fn differ(r: &mut Rule<'_>, x: E, y: E) {
    let same = r.s.is_zero(&r.g, x - y);
    r.eq(same, c(0));
}

/// `Get(xs, i) = x`.
pub(super) fn get(r: &mut Rule<'_>, xs: E, i: E, x: E) {
    r.need(Bus::Get, [xs, i, x]);
}

// List.findIdx? (· == v), as `classOfMotiveVar` (`ClassRead.lean:69`) uses it on the bvar-coded
// motive positions, from index `j`: `| [] => none`.
fn findn_miss_end(r: &mut Rule<'_>) {
    let [xs, v, j] = ["xs", "v", "j"].map(|key| r.n(key));
    let [_, _, _, len, _, _] = r.ea(xs.clone());
    r.eq(len, j.clone());
    r.give_fact(np_find_n(xs, v, j.clone(), j));
}

// List.findIdx?: `| a :: l => if p a then some 0 …` (`a = bvar v`).
fn findn_hit(r: &mut Rule<'_>) {
    let [xs, v, j, x] = ["xs", "v", "j", "x"].map(|key| r.n(key));
    get(r, xs.clone(), j.clone(), x.clone());
    r.ex(x, BVAR, std::slice::from_ref(&v));
    r.give_fact(np_find_n(xs, v, j.clone(), j));
}

// List.findIdx?: `… else (findIdx? p l).map succ` (`a = bvar w`, `w ≠ v`).
fn findn_step(r: &mut Rule<'_>) {
    let [xs, v, j, x, idx] = ["xs", "v", "j", "x", "idx"].map(|key| r.n(key));
    get(r, xs.clone(), j.clone(), x.clone());
    let [w, ..] = r.ex(x, BVAR, &[]).fields;
    differ(r, w, v.clone());
    r.need_fact(np_find_n(
        xs.clone(),
        v.clone(),
        j.clone() + c(1),
        idx.clone(),
    ));
    r.give_fact(np_find_n(xs, v, j, idx));
}
