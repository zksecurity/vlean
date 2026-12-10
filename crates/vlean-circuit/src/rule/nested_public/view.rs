//! The `view` rules of the nested public certificate (`docs/nested-public/view.md`): the source
//! view of `fv/Spec/Rules/Families/NestedSources.lean` and the block views over it (N2 §1.7).

use super::contract::*;
use vlean_hash::tag;

use crate::air::{c, Bus};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-view-ctorlist-nil" => ctorlist_nil(r),
        "np-view-ctorlist-step" => ctorlist_step(r),
        "np-view-blocktype" => block_type_rule(r),
        "np-view-all-nil" => all_nil(r),
        "np-view-all-step" => all_step(r),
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

/// The restored `block-type` rule (`1c75dc83:crates/vlean-circuit/src/rule/nested.rs:12–38`):
/// `c` is member `i` of the block whose structural root `root` closes the `block-spec-prefix`
/// chain over `count` member specs (the authenticated source group of `NestedSources.lean:71`).
fn block_type_rule(r: &mut Rule<'_>) {
    let [ind, i, count, u, params] = ["c", "i", "count", "u", "params"].map(|key| r.n(key));
    let root = r.s.digest("root");
    r.need_fact(block_spec_prefix(
        u.clone(),
        params.clone(),
        count.clone(),
        count.clone(),
        root.clone(),
    ));
    r.lt(i.clone(), count.clone());
    let member = slot(&mut r.s, &r.g, ind.clone());
    r.eq(member.kind, c(IND));
    r.eq(member.u, u.clone());
    let interfaces = r.s.digest("interfaces");
    let bound = crate::interface::bound_root(&mut r.s, &r.g, root.clone(), interfaces);
    let address =
        r.s.tagged(&r.g, tag::ADDR_MEMBER, &[c(0), i.clone(), c(0)], &[bound]);
    r.need(Bus::Address, std::iter::once(ind.clone()).chain(address));
    r.give_fact(block_type(root, u, params, count, i, ind));
}

/// `NestedSources.lean:60` `all := g.members.map (fun x => indexNames.constant x.former.index)`:
/// the empty prefix.
fn all_nil(r: &mut Rule<'_>) {
    let [count, first, all] = ["count", "first", "all"].map(|key| r.n(key));
    let root = r.s.digest("root");
    let [snoc, ..] = r.ea(all.clone());
    r.eq(snoc, c(0));
    r.give_fact(np_all(root, count, first, c(0), all));
}

/// `NestedSources.lean:60`: the prefix of length `j + 1` appends member `j` of the block
/// (`BlockType(root, u, np, count, j, c)`) as the name `const(c, [])`; `c` lies before the block
/// (`rank(c) < first`, N2 decision 4).
fn all_step(r: &mut Rule<'_>) {
    let [count, first, j, u, np, p, ind, lnil, x, all] = [
        "count", "first", "j", "u", "np", "p", "c", "lnil", "x", "all",
    ]
    .map(|key| r.n(key));
    let root = r.s.digest("root");
    r.need_fact(np_all(
        root.clone(),
        count.clone(),
        first.clone(),
        j.clone(),
        p.clone(),
    ));
    r.need_fact(block_type(
        root.clone(),
        u,
        np,
        count.clone(),
        j.clone(),
        ind.clone(),
    ));
    let member = slot(&mut r.s, &r.g, ind.clone());
    r.lt(member.rank, first.clone());
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.ex(x.clone(), CONST, &[ind, lnil]);
    r.array(false, all.clone(), p, x);
    r.give_fact(np_all(root, count, first, j + c(1), all));
}
