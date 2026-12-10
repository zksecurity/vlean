//! The `generator` rules of the nested public certificate (`docs/nested-public/generator.md`):
//! con-leche's recursor generator (`Kernel/Inductives/GenRec.lean`) and the generator input of
//! the relaxed certificate (`pubGenWithData`, `NestedPublicWalkedGenerator.lean`), one rule per
//! case (N2 §1.14).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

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
        "np-generator-fields-nil" | "np-generator-fields-ord" | "np-generator-fields-rec" => {
            fields_of(r, rule)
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

/// `classFieldsOf`'s `ihs.filter (·.1 == i)` (`GenRec.lean:243`) by `List.filter`'s equations,
/// on `ihs.drop l` (the IHs `NpIh(K, s, l', …)` of slot `s` with `l' ≥ l`): `hits` are kept, `t`
/// is the first kept IH's class (0 if none).
fn ihscan(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [s, i] = fields(r, ["s", "i"]);
    if rule == "np-generator-ihscan-nil" {
        // `filter p [] = []`, at `ihs.drop nIhs`.
        let [cls, sctor] = fields(r, ["cls", "sctor"]);
        let n_ihs = slot_entry(r, "", s.clone(), c(0), cls, sctor);
        r.give_fact(np_ih_scan(&k, s, i, n_ihs, c(0), c(0)));
        return;
    }
    let [l, hits, t, field, cls] = fields(r, ["l", "hits", "t", "field", "cls"]);
    r.need_fact(np_ih(&k, s.clone(), l.clone(), field.clone(), cls.clone()));
    r.need_fact(np_ih_scan(
        &k,
        s.clone(),
        i.clone(),
        l.clone() + c(1),
        hits.clone(),
        t.clone(),
    ));
    let (hits2, t2) = if rule == "np-generator-ihscan-hit" {
        // `filter p (a :: l) = match p a with | true => a :: filter p l`.
        r.eq(field, i.clone());
        (hits + c(1), cls)
    } else {
        // `| false => filter p l`.
        differ(r, field, i.clone());
        (hits, t)
    };
    r.give_fact(np_ih_scan(&k, s, i, l, hits2, t2));
}

/// `classFieldsOf p ctor ihs i fs` (`GenRec.lean:238–250`) on `fs = fvs.drop i`, the kinds the
/// header's `NpKind(K, c, j, ·)` entries; `ihs` are those of the minor slot `s` (`NpIhScan` from
/// IH 0).
fn fields_of(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, j, s, fvs, i] = fields(r, ["c", "j", "s", "fvs", "i"]);
    if rule == "np-generator-fields-nil" {
        // `| _, [] => pure []`: `fvs.drop i` is empty.
        let [_, _, _, len, _, _] = r.ea(fvs.clone());
        r.le(len, i.clone());
        r.give_fact(np_fields_of(&k, cls, j, s, fvs, i));
        return;
    }
    // `| i, f :: fs => do let w := f.fvarTypeD` (`.fvar _ ty => ty`: `f` is opened).
    let [f, fidx, w] = fields(r, ["f", "fidx", "w"]);
    r.need(Bus::Get, [fvs.clone(), i.clone(), f.clone()]);
    r.ex(f, FVAR, &[fidx, w.clone()]);
    let names = k[0].clone();
    if rule == "np-generator-fields-ord" {
        // `| false, [] => pure ClassField.ordinary`.
        let [kt, ktele] = fields(r, ["kt", "ktele"]);
        r.need_fact(np_occ(w, names, c(0), c(0), c(0)));
        r.need_fact(np_ih_scan(&k, s.clone(), i.clone(), c(0), c(0), c(0)));
        r.need_fact(np_kind(
            &k,
            cls.clone(),
            j.clone(),
            i.clone(),
            c(0),
            kt,
            ktele,
        ));
    } else {
        // `| true, [(_, t)] => pure (.recursive t w.piBinders.1.length)`.
        let [t, tele, pds, pres] = fields(r, ["t", "tele", "pds", "pres"]);
        r.need_fact(np_occ(w.clone(), names, c(0), c(0), c(1)));
        r.need_fact(np_ih_scan(&k, s.clone(), i.clone(), c(0), c(1), t.clone()));
        r.need_fact(np_pi_all(w, tele.clone(), pds, pres));
        r.need_fact(np_kind(
            &k,
            cls.clone(),
            j.clone(),
            i.clone(),
            c(1),
            t,
            tele,
        ));
    }
    // `let ks' ← classFieldsOf p ctor ihs (i + 1) fs; pure (k' :: ks')`.
    r.need_fact(np_fields_of(
        &k,
        cls.clone(),
        j.clone(),
        s.clone(),
        fvs.clone(),
        i.clone() + c(1),
    ));
    r.give_fact(np_fields_of(&k, cls, j, s, fvs, i));
}
