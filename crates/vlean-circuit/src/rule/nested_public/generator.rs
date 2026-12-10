//! The `generator` rules of the nested public certificate (`docs/nested-public/generator.md`):
//! con-leche's recursor generator (`Kernel/Inductives/GenRec.lean`) and the generator input of
//! the relaxed certificate (`pubGenWithData`, `NestedPublicWalkedGenerator.lean`), one rule per
//! case (N2 §1.14).

use super::contract::*;
use crate::air::{c, E};
use crate::rule::Rule;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-generator-scan-nil"
        | "np-generator-scan-hit"
        | "np-generator-scan-miss"
        | "np-generator-scan-motive" => scan(r, rule),
        "np-generator-minorslot" => minorslot(r),
        "np-generator-ihscan-nil" | "np-generator-ihscan-hit" | "np-generator-ihscan-miss" => {
            ihscan(r, rule)
        }
        _ => unreachable!("{rule} has no generator implementation"),
    }
}

/// The row's fields `names`.
fn fields<const N: usize>(r: &Rule<'_>, names: [&str; N]) -> [E; N] {
    names.map(|name| r.n(name))
}

/// `x ≠ y` on two naturals or slot ids.
fn differ(r: &mut Rule<'_>, x: E, y: E) {
    let same = r.s.is_zero(&r.g, x - y);
    r.eq(same, c(0));
}

/// The certificate key `(block, first)` of a keyed row.
fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The header fields of a row, in `NpHdr` order.
const HDR: [&str; 16] = [
    "hdr_q",
    "hdr_nu",
    "hdr_n_p",
    "hdr_large",
    "hdr_k",
    "hdr_n_recs",
    "hdr_n_aux",
    "hdr_n_slots",
    "hdr_n_cls",
    "hdr_n_minors",
    "hdr_n_rules_tot",
    "hdr_n_tbls",
    "hdr_rec_prefix",
    "hdr_sort",
    "hdr_is_prop",
    "hdr_recursive",
];

/// Positions in [`HDR`].
const N_SLOTS: usize = 7;

/// The scalar header `NpHdr(K, …)` of the row's block, read from the row's header fields.
fn hdr(r: &mut Rule<'_>) -> [E; 16] {
    let k = key(r);
    let f = fields(r, HDR);
    let [q, nu, n_p, large, kk, n_recs, n_aux, n_slots, n_cls, n_minors, n_rules_tot, n_tbls, rec_prefix, sort, is_prop, recursive] =
        f.clone();
    r.need_fact(np_hdr(
        &k,
        q,
        nu,
        n_p,
        large,
        kk,
        n_recs,
        n_aux,
        n_slots,
        n_cls,
        n_minors,
        n_rules_tot,
        n_tbls,
        rec_prefix,
        sort,
        is_prop,
        recursive,
    ));
    f
}

/// The slot entry `NpSlot(K, s, motive, …, cls, ctor, nIhs)`, its other fields read from the
/// row's fields `{p}ind`, `{p}lvls`, `{p}ds`, `{p}n_ihs`; returns `nIhs`.
fn slot_entry(r: &mut Rule<'_>, p: &str, s: E, motive: E, cls: E, ctor: E) -> E {
    let k = key(r);
    let [ind, lvls, ds, n_ihs] = ["ind", "lvls", "ds", "n_ihs"].map(|f| r.n(&format!("{p}{f}")));
    r.need_fact(np_slot(
        &k,
        s,
        motive,
        ind,
        lvls,
        ds,
        cls,
        ctor,
        n_ihs.clone(),
    ));
    n_ihs
}

/// `classMinorSlot` (`GenRec.lean:220–224`): the `filterMap` over `List.range
/// rd.slots.length`, counted from slot 0 (`hits`, with the last hit's slot `at`).
fn scan(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, ctor] = fields(r, ["c", "ctor"]);
    if rule == "np-generator-scan-nil" {
        // `filterMap f [] = []`.
        r.give_fact(np_minor_scan(&k, cls, ctor, c(0), c(0), c(0)));
        return;
    }
    let [s, hits, at] = fields(r, ["s", "hits", "at"]);
    r.need_fact(np_minor_scan(
        &k,
        cls.clone(),
        ctor.clone(),
        s.clone(),
        hits.clone(),
        at.clone(),
    ));
    let (hits2, at2) = match rule {
        // `| some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs)`.
        "np-generator-scan-hit" => {
            slot_entry(r, "", s.clone(), c(0), cls.clone(), ctor.clone());
            (hits + c(1), s.clone())
        }
        // `… else none`: `c' ≠ c` or `C' ≠ C`.
        "np-generator-scan-miss" => {
            let [cls2, ctor2] = fields(r, ["cls", "sctor"]);
            slot_entry(r, "", s.clone(), c(0), cls2.clone(), ctor2.clone());
            let same_cls = r.s.is_zero(&r.g, cls2 - cls.clone());
            let same_ctor = r.s.is_zero(&r.g, ctor2 - ctor.clone());
            let both = r.s.and(same_cls, same_ctor);
            r.eq(both, c(0));
            (hits, at)
        }
        // `| _ => none`: a motive slot.
        _ => {
            let [cls2, ctor2] = fields(r, ["cls", "sctor"]);
            slot_entry(r, "", s.clone(), c(1), cls2, ctor2);
            (hits, at)
        }
    };
    r.give_fact(np_minor_scan(&k, cls, ctor, s + c(1), hits2, at2));
}

/// `classMinorSlot`: `match hits with | [x] => pure x` over every slot (`nSlots`).
fn minorslot(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, ctor, s] = fields(r, ["c", "ctor", "s"]);
    let n_slots = hdr(r)[N_SLOTS].clone();
    r.need_fact(np_minor_scan(
        &k,
        cls.clone(),
        ctor.clone(),
        n_slots,
        c(1),
        s.clone(),
    ));
    r.give_fact(np_minor_slot(&k, cls, ctor, s));
}

/// `classFieldsOf`'s `ihs.filter (·.1 == i)` (`GenRec.lean:243`) over the IHs `< l` of slot `s`
/// (`List.filter`), counted (`hits`, with the last hit's class `t`).
fn ihscan(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [s, i] = fields(r, ["s", "i"]);
    if rule == "np-generator-ihscan-nil" {
        // `filter p [] = []`.
        r.give_fact(np_ih_scan(&k, s, i, c(0), c(0), c(0)));
        return;
    }
    let [l, hits, t, field, cls] = fields(r, ["l", "hits", "t", "field", "cls"]);
    r.need_fact(np_ih_scan(
        &k,
        s.clone(),
        i.clone(),
        l.clone(),
        hits.clone(),
        t.clone(),
    ));
    r.need_fact(np_ih(&k, s.clone(), l.clone(), field.clone(), cls.clone()));
    let (hits2, t2) = if rule == "np-generator-ihscan-hit" {
        // `| a :: l => if p a then a :: filter p l`.
        r.eq(field, i.clone());
        (hits + c(1), cls)
    } else {
        // `… else filter p l`.
        differ(r, field, i.clone());
        (hits, t)
    };
    r.give_fact(np_ih_scan(&k, s, i, l + c(1), hits2, t2));
}
