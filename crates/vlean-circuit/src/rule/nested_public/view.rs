//! The `view` rules of the nested public certificate (`docs/nested-public/view.md`): the source
//! view of `fv/Spec/Rules/Families/NestedSources.lean` and the block views over it (N2 §1.7).

use super::contract::*;
use crate::air::{c, Bus};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-view-ctorlist-nil" => ctorlist_nil(r),
        "np-view-ctorlist-step" => ctorlist_step(r),
        _ => unreachable!("{rule} has no view implementation"),
    }
}

/// `NestedSources.lean:62` `ctors := m.ctors.map (fun x => indexNames.constant x.index)`: the
/// empty prefix.
fn ctorlist_nil(r: &mut Rule<'_>) {
    let [ind, cs] = ["c", "cs"].map(|key| r.n(key));
    let [snoc, ..] = r.ea(cs.clone());
    r.eq(snoc, c(0));
    r.give_fact(np_ctor_list(ind, c(0), cs));
}

/// `NestedSources.lean:62`: the prefix of length `j + 1` appends constructor `j` of `c`
/// (`CtorOf(k, c, j)`) as the name `const(k, [])`.
fn ctorlist_step(r: &mut Rule<'_>) {
    let [ind, j, p, k, lnil, x, cs] = ["c", "j", "p", "k", "lnil", "x", "cs"].map(|key| r.n(key));
    r.need_fact(np_ctor_list(ind.clone(), j.clone(), p.clone()));
    r.need(Bus::CtorOf, [k.clone(), ind.clone(), j.clone()]);
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.ex(x.clone(), CONST, &[k, lnil]);
    r.array(false, cs.clone(), p, x);
    r.give_fact(np_ctor_list(ind, j + c(1), cs));
}
