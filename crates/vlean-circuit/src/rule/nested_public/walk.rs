//! The `walk` rules of the nested public certificate (`docs/nested-public/walk.md`): the
//! positivity walk of `fv/Spec/Rules/Families/NestedPublicPositiveWalk.lean`, the sites of
//! `NestedPublicSites.lean`, and the con-leche helpers they call (N2 §1.10).

use super::contract::*;
use crate::air::{c, Bus};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-walk-entry-ok"
        | "np-walk-entry-none-name"
        | "np-walk-entry-none-head"
        | "np-walk-entry-none-short"
        | "np-walk-entry-none-kind" => entry(r, rule),
        "np-walk-container-start"
        | "np-walk-container-keep"
        | "np-walk-container-skip"
        | "np-walk-container-res-empty"
        | "np-walk-container-res-some" => container(r, rule),
        _ => unreachable!("{rule} has no walk implementation"),
    }
}

/// The certificate key `K = (block, first)`.
fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The view level of `ctx.find?`: the positivity context looks outside containers up in the
/// source view (`NestedPublicRelaxedCertificate.lean` `relaxedCtx`).
const SOURCE: u32 = 0;

/// `nestCtorEntry C (ctx.find? k)` (con-leche `Kernel/Inductives/Positivity.lean:422–432`), one
/// rule per case; `none` is `ok = nPc = nF = 0`.
fn entry(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let (container, ctor) = (r.n("container"), r.n("k"));
    let none = |r: &mut Rule<'_>| {
        r.give_fact(np_ctor_entry(
            &k,
            container.clone(),
            ctor.clone(),
            c(0),
            c(0),
            c(0),
        ));
    };
    if rule == "np-walk-entry-none-kind" {
        // `| _ => none`: `k` has no constructor record.
        r.need_fact(np_view_not(&k, ctor.clone(), c(2)));
        return none(r);
    }
    // `| .ctorInfo cv nPc nF _ => match cv.type.stripPis (nPc + nF) with`.
    let [arity, ty, np, nf, parent] = ["arity", "ty", "np", "nf", "parent"].map(|f| r.n(f));
    r.need_fact(np_view_ctor(
        &k,
        c(SOURCE),
        ctor.clone(),
        arity,
        ty.clone(),
        np.clone(),
        nf.clone(),
        parent,
    ));
    if rule == "np-walk-entry-none-short" {
        // `| none => none`: fewer than `nPc + nF` leading `Π` (N2 §0, decision 2).
        let [n, ds, res] = ["n", "ds", "res"].map(|f| r.n(f));
        r.need_fact(np_pi_all(ty, n.clone(), ds, res));
        r.lt(n, np + nf);
        return none(r);
    }
    // `| some (_, body) => match body.getAppFn with`.
    let [ds, body, head, args] = ["ds", "body", "head", "args"].map(|f| r.n(f));
    r.need_fact(np_strip(ty, np.clone() + nf.clone(), ds, body.clone()));
    r.need(Bus::Spine, [body, head.clone(), args]);
    match rule {
        // `| .const n _ => if n == C then some (cv, nPc, nF)`.
        "np-walk-entry-ok" => {
            r.ex(head, CONST, std::slice::from_ref(&container));
            r.give_fact(np_ctor_entry(&k, container, ctor, c(1), np, nf));
        }
        // `… else none`.
        "np-walk-entry-none-name" => {
            let [slot, ..] = r.ex(head, CONST, &[]).fields;
            let same = r.s.is_zero(&r.g, slot - container.clone());
            r.eq(same, c(0));
            none(r);
        }
        // `| _ => none`: the head is no constant.
        _ => {
            let node = expression(&mut r.s, &r.g, head);
            let is_const = r.s.is_zero(&r.g, node.kind - c(CONST));
            r.eq(is_const, c(0));
            none(r);
        }
    }
}

/// `nestContainer ctx C` (con-leche `Kernel/Inductives/Positivity.lean:440–448`): `start`, `keep`
/// and `skip` run the `filterMap` over `caps.ctors` (`NpContainer`), `res-empty` and `res-some`
/// are the two cases of `match cs with` once the list is read.
fn container(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cc = r.n("container");
    // `match ctx.find? C with | some (.indInfo _ caps) =>`.
    let [arity, ty, nparams, n_idx, all, ctors] =
        ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(|f| r.n(f));
    r.need_fact(np_view_ind(
        &k,
        c(SOURCE),
        cc.clone(),
        arity,
        ty,
        nparams.clone(),
        n_idx,
        all,
        ctors.clone(),
    ));
    if rule == "np-walk-container-start" {
        let acc = r.n("acc");
        let [snoc, ..] = r.ea(acc.clone());
        r.eq(snoc, c(0));
        return r.give_fact(np_container(&k, cc, c(0), acc, c(0)));
    }
    let [i, acc, first_pc] = ["i", "acc", "first_pc"].map(|f| r.n(f));
    r.need_fact(np_container(
        &k,
        cc.clone(),
        i.clone(),
        acc.clone(),
        first_pc.clone(),
    ));
    match rule {
        // `caps.ctors.filterMap fun n => (ctx.find? n).bind (nestCtorEntry C)` at entry `i`.
        "np-walk-container-keep" | "np-walk-container-skip" => {
            let (x, ctor) = (r.n("x"), r.n("k"));
            r.need(Bus::Get, [ctors, i.clone(), x.clone()]);
            r.ex(x, CONST, std::slice::from_ref(&ctor));
            if rule == "np-walk-container-skip" {
                r.need_fact(np_ctor_entry(&k, cc.clone(), ctor, c(0), c(0), c(0)));
                return r.give_fact(np_container(&k, cc, i + c(1), acc, first_pc));
            }
            let [np, nf, entry, lnil, acc2, first2] =
                ["np", "nf", "entry", "lnil", "acc_prime", "first_pc_prime"].map(|f| r.n(f));
            r.need_fact(np_ctor_entry(
                &k,
                cc.clone(),
                ctor.clone(),
                c(1),
                np.clone(),
                nf,
            ));
            r.ex(entry.clone(), CONST, &[ctor, lnil.clone()]);
            let [snoc, ..] = r.la(lnil);
            r.eq(snoc, c(0));
            let len = r.array(false, acc2.clone(), acc, entry);
            // The first kept entry's `nPc` (`(_, nPc, _) :: _`).
            let was_empty = r.s.is_zero(&r.g, len - c(1));
            let change = r.s.and(was_empty, np - first_pc.clone());
            r.eq(first2.clone(), first_pc + change);
            r.give_fact(np_container(&k, cc, i + c(1), acc2, first2));
        }
        // `match cs with | [] => some (caps.nparams, [])` and
        // `| (_, nPc, _) :: _ => some (nPc, cs.map fun c => (c.1, c.2.2))`, once every name of
        // `caps.ctors` is read.
        _ => {
            let [_, _, _, len, ..] = r.ea(ctors);
            r.eq(i, len);
            let [snoc, ..] = r.ea(acc.clone());
            if rule == "np-walk-container-res-empty" {
                r.eq(snoc, c(0));
                r.give_fact(np_container_res(&k, cc, nparams, acc));
            } else {
                r.eq(snoc, c(1));
                r.give_fact(np_container_res(&k, cc, first_pc, acc));
            }
        }
    }
}
