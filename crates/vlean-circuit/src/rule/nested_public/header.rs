//! The `header` rules of the nested public certificate (`docs/nested-public/header.md`): the
//! anchored header of a block `K`, the witness tables as provide-once chains, and the auxiliary
//! recursor premise `auxRules` (`docs/nested-public/contract.md` §1.6). The tables encode the shape
//! `shape p w.sort` (`NestedPublicLayout.lean:78–97`) and the witness `w`
//! (`NestedPublicRelaxedCertificate.lean:68–74`).
//!
//! A table `tab` is a chain of tokens `NpChain(K, tab, p1, p2, i, a1, a2)`, each provided once:
//! its first token comes from the parent row (`np-header-hdr` for the top-level tables), entry
//! `i` consumes token `i` and provides token `i + 1`, and the parent consumes the token at its
//! declared count (`np-header-close` for the top-level tables). So every index below the count
//! has exactly one entry, and `a1`, `a2` are running sums over the entries.

use super::contract::*;
use super::view::at_first;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

/// Table codes (`docs/nested-public/contract.md` §1.6).
const MEM: u32 = 0;
const CTOR: u32 = 1;
const REC: u32 = 2;
const RULE: u32 = 3;
const SLOT: u32 = 4;
const IH: u32 = 5;
const CLS: u32 = 6;
const CLS_CTOR: u32 = 7;
const GEN_CTOR: u32 = 8;
const KIND: u32 = 9;
const AUX: u32 = 10;
const TBL: u32 = 11;
const TBL_BODY: u32 = 12;
const AUX_RULE: u32 = 13;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-header-hdr" => hdr(r),
        "np-header-close" => close(r),
        "np-header-mem" => mem(r),
        "np-header-ctor" => ctor(r),
        "np-header-rec-orig" => rec(r, true),
        "np-header-rec-aux" => rec(r, false),
        "np-header-rule-orig" => rule_entry(r, true),
        "np-header-rule-aux" => rule_entry(r, false),
        "np-header-slot-motive" => slot_entry(r, true),
        "np-header-slot-minor" => slot_entry(r, false),
        "np-header-ih" => ih(r),
        "np-header-cls" => cls(r),
        "np-header-clsctor" => cls_ctor(r),
        "np-header-genctor" => gen_ctor(r),
        "np-header-kind" => kind(r),
        "np-header-tbl" => tbl(r),
        "np-header-tblbody" => tbl_body(r),
        "np-header-aux" => aux(r),
        "np-header-auxrule" => aux_rule(r),
        _ => unreachable!("{rule} has no header implementation"),
    }
}

/// The scalar header `NpHdr(K, …)`, fields in contract order.
pub(super) const HDR: [&str; 16] = [
    "q",
    "nu",
    "np",
    "large",
    "k",
    "nrecs",
    "naux",
    "nslots",
    "ncls",
    "nminors",
    "nrulestot",
    "ntbls",
    "recprefix",
    "sort",
    "isprop",
    "recursive",
];

/// The arrays `NpHdrA(K, …)` without `names` (which is `block`), fields in contract order.
pub(super) const HDRA: [&str; 11] = [
    "params",
    "holes",
    "tholes",
    "phs",
    "chs",
    "idlv",
    "shlv",
    "reclv",
    "elim",
    "recs",
    "memberapps",
];

/// The key and the header fields of a row that reads `NpHdr`.
pub(super) struct Hdr {
    pub key: Key,
    pub f: [E; 16],
}

impl Hdr {
    pub(super) fn get(&self, name: &str) -> E {
        self.f[HDR.iter().position(|n| *n == name).unwrap()].clone()
    }
}

fn key(r: &Rule<'_>) -> Key {
    ["block", "first"].map(|name| r.n(name))
}

/// Read `NpHdr(K, …)` from the row's header fields.
pub(super) fn read_hdr(r: &mut Rule<'_>, key: Key) -> Hdr {
    let f = HDR.map(|name| r.n(name));
    r.need_fact(hdr_fact(&key, &f));
    Hdr { key, f }
}

fn hdr_fact(key: &Key, f: &[E; 16]) -> Fact<18> {
    let [q, nu, np, large, k, nrecs, naux, nslots, ncls, nminors, nrulestot, ntbls, recprefix, sort, isprop, recursive] =
        f.clone();
    np_hdr(
        key, q, nu, np, large, k, nrecs, naux, nslots, ncls, nminors, nrulestot, ntbls, recprefix,
        sort, isprop, recursive,
    )
}

fn hdra_fact(r: &Rule<'_>, key: &Key) -> Fact<14> {
    let [params, holes, tholes, phs, chs, idlv, shlv, reclv, elim, recs, memberapps] =
        HDRA.map(|name| r.n(name));
    np_hdr_a(
        key,
        params,
        holes,
        tholes,
        phs,
        chs,
        idlv,
        shlv,
        reclv,
        elim,
        key[0].clone(),
        recs,
        memberapps,
    )
}

/// Read `NpHdrA(K, …)` from the row's array fields.
fn read_hdra(r: &mut Rule<'_>, key: &Key) {
    let fact = hdra_fact(r, key);
    r.need_fact(fact);
}

fn token(key: &Key, tab: u32, p1: E, p2: E, i: E, a1: E, a2: E) -> Fact<8> {
    np_chain(key, c(tab), p1, p2, i, a1, a2)
}

/// Consume token `i` of `tab` under `(p1, p2)` and provide token `i + 1` with the sums advanced.
fn step(r: &mut Rule<'_>, key: &Key, tab: u32, parents: [E; 2], i: E, sums: [E; 2], next: [E; 2]) {
    let [p1, p2] = parents;
    let [a1, a2] = sums;
    let [b1, b2] = next;
    r.need_fact(token(key, tab, p1.clone(), p2.clone(), i.clone(), a1, a2));
    r.give_fact_once(token(key, tab, p1, p2, i + c(1), b1, b2));
}

/// Start the child table `tab` of the parent `(p1, p2)` and close it at `count` entries.
fn child(r: &mut Rule<'_>, key: &Key, tab: u32, p1: E, p2: E, count: E) {
    r.give_fact_once(token(key, tab, p1.clone(), p2.clone(), c(0), c(0), c(0)));
    r.need_fact(token(key, tab, p1, p2, count, c(0), c(0)));
}

/// `len(a) = n` for an expression array (`level` false) or level array.
fn length(r: &mut Rule<'_>, a: E, n: E, level: bool) {
    let len = if level {
        r.la(a)[3].clone()
    } else {
        r.ea(a)[3].clone()
    };
    r.eq(len, n);
}

/// `x = const(slot, [])` with the empty level array `lnil`.
fn name(r: &mut Rule<'_>, x: E, slot: E, lnil: E) {
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    r.ex(x, CONST, &[slot, lnil]);
}

/// The anchored header of `K` (`docs/nested-public/contract.md` §1.6 `np-header-hdr`): `shape p
/// w.sort`'s scalars (`NestedPublicLayout.lean:78–97`), C1–C2 (`originals`, `nested`,
/// `NestedPublicRelaxedCertificate.lean:175–176`), C16 (`parameters`, `:212`), the derived arrays,
/// and `w.gen.pre` with its variables (C29–C30 as `docs/nested-public/contract.md` §1.6 states
/// them).
fn hdr(r: &mut Rule<'_>) {
    let key = key(r);
    let f = HDR.map(|name| r.n(name));
    let h = Hdr {
        key: key.clone(),
        f: f.clone(),
    };
    let g = |name: &str| h.get(name);
    let a = |name: &str| r.n(name);
    let [params, holes, tholes, phs, chs, idlv, shlv, reclv, elim, recs, memberapps] = HDRA.map(a);
    let [pre, pvars, zero, eqres] = ["pre", "pvars", "zero", "eqres"].map(a);
    let (np, k, nu, large) = (g("np"), g("k"), g("nu"), g("large"));
    r.need_fact(np_anchor(&key, g("q")));
    // `p.recPrefix = numParams + |recursors| + Σ |rules|` (`NestedPublicData.lean:45–46`) and
    // `p.recursors = originals ++ auxiliary` (`:41–43`).
    r.eq(g("recprefix"), np.clone() + g("nrecs") + g("nrulestot"));
    r.eq(g("nrecs"), k.clone() + g("naux"));
    // C1 `p.original.members ≠ []`, C2 `p.auxiliary ≠ []`.
    r.lt(c(0), k.clone());
    r.lt(c(0), g("naux"));
    r.need_fact(np_fvar_seq(phs.clone(), c(0)));
    length(r, phs, np.clone(), false);
    r.need_fact(np_fvar_seq(chs.clone(), np.clone()));
    length(r, chs, k.clone(), false);
    // C16 `w.params.length = (shape p w.sort).nP`.
    length(r, params.clone(), np.clone(), false);
    // `|block| = k`, the members' names.
    length(r, key[0].clone(), k.clone(), false);
    for array in [holes, tholes, memberapps] {
        length(r, array, k.clone(), false);
    }
    length(r, recs, g("nrecs"), false);
    // `lps = formals nu`, its shift by `L`, and `recursorFormals`.
    r.need(Bus::LevelParams, [idlv.clone(), c(0)]);
    length(r, idlv, nu.clone(), true);
    r.need(Bus::LevelParams, [shlv.clone(), large.clone()]);
    length(r, shlv, nu.clone(), true);
    r.need(Bus::LevelParams, [reclv.clone(), c(0)]);
    length(r, reclv, nu + large.clone(), true);
    // `elim = motive` if large else `.anonymous`: `param 0` or `zero` (K80).
    r.s.boolean(r.g.clone(), large.clone());
    let level = level(&mut r.s, &r.g, elim);
    r.eq(level.kind, large.clone().scale(PARAM));
    r.eq(level.fields[0].clone(), c(0));
    // `isProp = (Level.isEquiv s zero == some true)`.
    r.lev(zero.clone(), ZERO, &[]);
    r.need_fact(cl_eq(g("sort"), zero, eqres.clone()));
    let some_true = r.s.is_zero(&r.g, eqres - c(2));
    r.eq(g("isprop"), some_true);
    // C30 `L = 0 ∨ ClNever(sort) = 1`.
    r.need_fact_when(cl_never(g("sort"), c(1)), large);
    // `w.gen.pre` and its variables: `|pre| = |pvars| = nP + nSlots`, `pvars.take nP = params`.
    length(r, pre.clone(), np.clone() + g("nslots"), false);
    length(r, pvars.clone(), np.clone() + g("nslots"), false);
    r.need_fact(np_take(pvars.clone(), np, params));
    for tab in [MEM, REC, SLOT, CLS, TBL, AUX] {
        r.give_fact_once(token(&key, tab, c(0), c(0), c(0), c(0), c(0)));
    }
    r.give_fact(hdr_fact(&key, &f));
    let arrays = hdra_fact(r, &key);
    r.give_fact(arrays);
    r.give_fact(np_gen_hdr(&key, pre, pvars));
}

/// Close the top-level tables at the header's counts and sums: `k` members, `nRecs` recursors
/// with `Σ nRules = nRulesTot`, `nSlots` slots with `nCls` motives and `nMinors` minors, `nCls`
/// classes with `Σ nCtors = nMinors` (C34), `nTbls` tables, `nAux` auxiliaries.
fn close(r: &mut Rule<'_>) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    let g = |name: &str| h.get(name);
    let zero = || c(0);
    r.need_fact(token(&key, MEM, zero(), zero(), g("k"), zero(), zero()));
    r.need_fact(token(
        &key,
        REC,
        zero(),
        zero(),
        g("nrecs"),
        g("nrulestot"),
        zero(),
    ));
    r.need_fact(token(
        &key,
        SLOT,
        zero(),
        zero(),
        g("nslots"),
        g("ncls"),
        g("nminors"),
    ));
    r.need_fact(token(
        &key,
        CLS,
        zero(),
        zero(),
        g("ncls"),
        g("nminors"),
        zero(),
    ));
    r.need_fact(token(&key, TBL, zero(), zero(), g("ntbls"), zero(), zero()));
    r.need_fact(token(&key, AUX, zero(), zero(), g("naux"), zero(), zero()));
}

/// Member `t` of `shape.members` (`NestedPublicLayout.lean:80–84`): `cvT = ⟨num former.index,
/// formals nu, encode type⟩`, `nIdx`, its constructors (child table `CTOR`), with `typeR =
/// NpLInst(type, shLv)` (`docs/nested-public/contract.md` §0), the target hole `fvar(nP + t,
/// typeR)` and the member application `const(slot, shLv)` applied to `params`. The member's `rank =
/// q`, `fresh` and the published attributes are checked by the seal's publication rows
/// (`docs/nested-public/contract.md` §1.18), not here.
fn mem(r: &mut Rule<'_>) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    read_hdra(r, &key);
    let [t, slot_id, nidx, nctors, ty, typer, x, lnil, th, app, head] = [
        "t", "slot", "nidx", "nctors", "type", "typer", "x", "lnil", "th", "app", "head",
    ]
    .map(|name| r.n(name));
    let [params, tholes, shlv, memberapps] =
        ["params", "tholes", "shlv", "memberapps"].map(|name| r.n(name));
    // `shLv` covers the block's `nu` universe parameters (as the `hdr` row states it), so the
    // instantiation of the raw type below is its encoding.
    length(r, shlv.clone(), h.get("nu"), true);
    step(
        r,
        &key,
        MEM,
        [c(0), c(0)],
        t.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    child(r, &key, CTOR, t.clone(), c(0), nctors.clone());
    r.need(Bus::Get, [key[0].clone(), t.clone(), x.clone()]);
    name(r, x, slot_id.clone(), lnil);
    let record = slot(&mut r.s, &r.g, slot_id.clone());
    r.eq(record.kind, c(IND));
    r.eq(record.ty, ty.clone());
    r.eq(record.u, h.get("nu"));
    r.need_fact(np_linst(ty.clone(), shlv.clone(), typer.clone()));
    r.need(Bus::Get, [tholes, t.clone(), th.clone()]);
    r.ex(th, FVAR, &[h.get("np") + t.clone(), typer.clone()]);
    r.need(Bus::Get, [memberapps, t.clone(), app.clone()]);
    r.ex(head.clone(), CONST, &[slot_id.clone(), shlv]);
    r.need(Bus::Apps, [head, params, app]);
    r.give_fact(np_mem(&key, t, slot_id, nidx, nctors, ty, typer));
}

/// Constructor `j` of member `t` (`NestedPublicLayout.lean:84` `ctors = [(⟨num k.index,
/// formals nu, encode k.type⟩, k.numFields)]`): `CtorOf(slot, mem.slot, j)`, a block slot
/// (`rank = q`) at `nu` universes, `typeR = NpLInst(type, shLv)`.
fn ctor(r: &mut Rule<'_>) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    read_hdra(r, &key);
    let [t, j, slot_id, nf, ty, typer, mslot, mnidx, mnctors, mtype, mtyper] = [
        "t", "j", "slot", "nf", "type", "typer", "mslot", "mnidx", "mnctors", "mtype", "mtyper",
    ]
    .map(|name| r.n(name));
    step(
        r,
        &key,
        CTOR,
        [t.clone(), c(0)],
        j.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.need_fact(np_mem(
        &key,
        t.clone(),
        mslot.clone(),
        mnidx,
        mnctors,
        mtype,
        mtyper,
    ));
    r.need(Bus::CtorOf, [slot_id.clone(), mslot, j.clone()]);
    let record = slot(&mut r.s, &r.g, slot_id.clone());
    r.eq(record.rank, h.get("q"));
    r.eq(record.u, h.get("nu"));
    r.eq(record.ty, ty.clone());
    let shlv = r.n("shlv");
    // `shLv` covers the block's `nu` universe parameters (as the `hdr` row states it).
    length(r, shlv.clone(), h.get("nu"), true);
    r.need_fact(np_linst(ty.clone(), shlv, typer.clone()));
    r.give_fact(np_ctor_e(&key, t, j, slot_id, nf, ty, typer));
}

/// Recursor `r` of `shape.recs` (`NestedPublicLayout.lean:85–90`, `p.recursors`,
/// `NestedPublicData.lean:41–43`): `cvR = ⟨num r.index, recursorFormals, encode r.type⟩`, its rules
/// (child table `RULE`), `tgt = min i members.length`, `recCls[r]`, `gtys[r]`. An original (`r <
/// k`, `tgt = r`) is member `r`'s recursor with its indices and one rule per constructor; an
/// auxiliary (`r ≥ k`) has `tgt = k`. The recursor slot's kind, rank and published attributes are
/// checked by the seal's publication rows (`docs/nested-public/contract.md` §1.18), not here.
fn rec(r: &mut Rule<'_>, original: bool) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    read_hdra(r, &key);
    let [index, a1, slot_id, nidx, tgt, nrules, ty, cls, gty, x, lnil] = [
        "r", "a1", "slot", "nidx", "tgt", "nrules", "type", "cls", "gty", "x", "lnil",
    ]
    .map(|name| r.n(name));
    step(
        r,
        &key,
        REC,
        [c(0), c(0)],
        index.clone(),
        [a1.clone(), c(0)],
        [a1 + nrules.clone(), c(0)],
    );
    child(r, &key, RULE, index.clone(), c(0), nrules.clone());
    let recs = r.n("recs");
    r.need(Bus::Get, [recs, index.clone(), x.clone()]);
    name(r, x, slot_id.clone(), lnil);
    let record = slot(&mut r.s, &r.g, slot_id.clone());
    r.eq(record.u, h.get("nu") + h.get("large"));
    r.eq(record.ty, ty.clone());
    r.lt(cls.clone(), h.get("ncls"));
    if original {
        r.lt(index.clone(), h.get("k"));
        r.eq(tgt.clone(), index.clone());
        let [mslot, mtype, mtyper] = ["mslot", "mtype", "mtyper"].map(|name| r.n(name));
        r.need_fact(np_mem(
            &key,
            index.clone(),
            mslot,
            nidx.clone(),
            nrules.clone(),
            mtype,
            mtyper,
        ));
    } else {
        r.le(h.get("k"), index.clone());
        r.eq(tgt.clone(), h.get("k"));
    }
    r.give_fact(np_rec_e(
        &key, index, slot_id, nidx, tgt, nrules, ty, cls, gty,
    ));
}

/// Rule `j` of recursor `r` (`NestedPublicLayout.lean:89` `rules = [{ctor := num row.ctor,
/// nfields := row.numFields, …, rhs := encode rs rhs}]`) with the generated right-hand side
/// `gens[r][j]`; C7 `Syntax (nu + L) row.rhs` (`NestedPublicRelaxedCertificate.lean:186–187`).
/// An original's rule is its constructor `j` (C13).
fn rule_entry(r: &mut Rule<'_>, original: bool) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    let [index, j, ctor, nf, rhs, gen] =
        ["r", "j", "ctor", "nf", "rhs", "gen"].map(|name| r.n(name));
    step(
        r,
        &key,
        RULE,
        [index.clone(), c(0)],
        j.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    let node = expression(&mut r.s, &r.g, rhs.clone());
    declaration_expr(&mut r.s, &r.g, &node, h.get("nu") + h.get("large"));
    if original {
        r.lt(index.clone(), h.get("k"));
        let [ctype, ctyper] = ["ctype", "ctyper"].map(|name| r.n(name));
        r.need_fact(np_ctor_e(
            &key,
            index.clone(),
            j.clone(),
            ctor.clone(),
            nf.clone(),
            ctype,
            ctyper,
        ));
    } else {
        r.le(h.get("k"), index.clone());
    }
    r.give_fact(np_rule_e(&key, index, j, ctor, nf, rhs, gen));
}

/// Slot `s` of `w.read.slots`: a motive (its class ordinal is the number of motives before it)
/// or a minor with its IHs (child table `IH`). Its variable `pvars[nP + s]` is
/// `fvar(nP + s, sort zero)` (`docs/nested-public/contract.md` §1.6).
fn slot_entry(r: &mut Rule<'_>, motive: bool) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    let [pre, pvars] = ["pre", "pvars"].map(|name| r.n(name));
    r.need_fact(np_gen_hdr(&key, pre, pvars.clone()));
    let [s, a1, a2, ind, lvls, ds, cls, ctor, v, vty, vlv] = [
        "s", "a1", "a2", "ind", "lvls", "ds", "cls", "ctor", "v", "vty", "vlv",
    ]
    .map(|name| r.n(name));
    // `ClassSlot` has no key or constructor on the other variant: the row pins them so that
    // readers can rely on them (a motive's `ctor = ind`, `nIhs = 0`; a minor's `ind = ctor`, no `lvls`/`ds`).
    let nihs = if motive {
        r.eq(cls.clone(), a1.clone());
        r.eq(ctor.clone(), ind.clone());
        c(0)
    } else {
        r.eq(ind.clone(), ctor.clone());
        length(r, lvls.clone(), c(0), true);
        length(r, ds.clone(), c(0), false);
        r.n("nihs")
    };
    let next = if motive {
        [a1.clone() + c(1), a2.clone()]
    } else {
        [a1.clone(), a2.clone() + c(1)]
    };
    step(r, &key, SLOT, [c(0), c(0)], s.clone(), [a1, a2], next);
    child(r, &key, IH, s.clone(), c(0), nihs.clone());
    let np = h.get("np");
    r.need(Bus::Get, [pvars, np.clone() + s.clone(), v.clone()]);
    r.ex(v, FVAR, &[np + s.clone(), vty.clone()]);
    r.ex(vty, SORT, std::slice::from_ref(&vlv));
    r.lev(vlv, ZERO, &[]);
    let bit = c(u32::from(motive));
    r.give_fact(np_slot(&key, s, bit, ind, lvls, ds, cls, ctor, nihs));
}

/// IH `l` of minor slot `s`.
fn ih(r: &mut Rule<'_>) {
    let key = key(r);
    let [s, l, field, cls] = ["s", "l", "field", "cls"].map(|name| r.n(name));
    step(
        r,
        &key,
        IH,
        [s.clone(), c(0)],
        l.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.give_fact(np_ih(&key, s, l, field, cls));
}

/// Class `c` of `w.classes` (`member` 0 for none, else `t + 1`), with its constructors (child
/// tables `CLS_CTOR` and `GEN_CTOR`, `nCtors` each). The running sum of constructor counts is
/// closed at `nMinors` (C34).
fn cls(r: &mut Rule<'_>) {
    let k = key(r);
    let h = read_hdr(r, k);
    let key = h.key.clone();
    let [index, a1, ind, lvls, ds, npc, nidx, member, nctors, formerty] = [
        "c", "a1", "ind", "lvls", "ds", "npc", "nidx", "member", "nctors", "formerty",
    ]
    .map(|name| r.n(name));
    step(
        r,
        &key,
        CLS,
        [c(0), c(0)],
        index.clone(),
        [a1.clone(), c(0)],
        [a1 + nctors.clone(), c(0)],
    );
    child(r, &key, CLS_CTOR, index.clone(), c(0), nctors.clone());
    child(r, &key, GEN_CTOR, index.clone(), c(0), nctors.clone());
    r.lt(member.clone(), h.get("k") + c(1));
    r.give_fact(np_cls(
        &key, index, ind, lvls, ds, npc, nidx, member, nctors, formerty,
    ));
}

/// Constructor `j` of class `c`: `M.ctors[j]`.
fn cls_ctor(r: &mut Rule<'_>) {
    let key = key(r);
    let [index, j, slot_id, nf] = ["c", "j", "slot", "nf"].map(|name| r.n(name));
    step(
        r,
        &key,
        CLS_CTOR,
        [index.clone(), c(0)],
        j.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.give_fact(np_cls_ctor(&key, index, j, slot_id, nf));
}

/// `w.gen.ctors[c][j]` with its minor slot `s`: the class constructor `j` (same slot and field
/// count), and its field kinds (child table `KIND`, `nF` entries).
fn gen_ctor(r: &mut Rule<'_>) {
    let key = key(r);
    let [index, j, slot_id, nf, tyd, tyn, s] =
        ["c", "j", "slot", "nf", "tyd", "tyn", "s"].map(|name| r.n(name));
    step(
        r,
        &key,
        GEN_CTOR,
        [index.clone(), c(0)],
        j.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.need_fact(np_cls_ctor(
        &key,
        index.clone(),
        j.clone(),
        slot_id.clone(),
        nf.clone(),
    ));
    child(r, &key, KIND, index.clone(), j.clone(), nf.clone());
    r.give_fact(np_gen_ctor(&key, index, j, slot_id, nf, tyd, tyn, s));
}

/// Field kind `i` of generated constructor `(c, j)`: `kinds[i]`.
fn kind(r: &mut Rule<'_>) {
    let key = key(r);
    let [index, j, i, code, t, tele] = ["c", "j", "i", "code", "t", "tele"].map(|name| r.n(name));
    step(
        r,
        &key,
        KIND,
        [index.clone(), j.clone()],
        i.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.give_fact(np_kind(&key, index, j, i, code, t, tele));
}

/// Table `t` of `w.tables` with its bodies (child table `TBL_BODY`, `nFields` entries).
fn tbl(r: &mut Rule<'_>) {
    let key = key(r);
    let [t, member, ctor, nfields] = ["t", "member", "ctor", "nfields"].map(|name| r.n(name));
    step(
        r,
        &key,
        TBL,
        [c(0), c(0)],
        t.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    child(r, &key, TBL_BODY, t.clone(), c(0), nfields.clone());
    r.give_fact(np_tbl(&key, t, member, ctor, nfields));
}

/// Body `i` of table `t`: `(w.tables[t]).bodies[i]` (`Witness.tables`,
/// `NestedPublicLayout.lean:93`; con-leche `ProjTable.bodies`, `Kernel/Env.lean:266`).
fn tbl_body(r: &mut Rule<'_>) {
    let key = key(r);
    let [t, i, body] = ["t", "i", "body"].map(|name| r.n(name));
    step(
        r,
        &key,
        TBL_BODY,
        [t.clone(), c(0)],
        i.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.give_fact(np_tbl_body(&key, t, i, body));
}

/// C12 `auxRules` (`NestedPublicRelaxedCertificate.lean:200–205`) for auxiliary `a`
/// (recursor `k + a`): `∃ g ∈ groups, ∃ m ∈ g.members, ∃ dom body us args,
/// PiTail a.constant.type (p.recPrefix + a.numIndices) (.pi dom body) ∧
/// Spine dom (.const m.former.index us) args ∧ m.former.index ∉ originals`, and the rule count
/// `|a.rules| = |m.ctors|`. `m` is an inductive before the block (`rank(m) < first`, ranked
/// `IndData(m)` giving `g.numParams` and `|m.ctors|`). It is entry `a` of the auxiliary table;
/// its rules (child table `AUX_RULE`, `nRules` entries) follow in `np-header-auxrule`.
fn aux(r: &mut Rule<'_>) {
    let key = at_first(r);
    let h = read_hdr(r, key.clone());
    let a = r.n("a");
    step(r, &key, AUX, [c(0), c(0)], a, [c(0), c(0)], [c(0), c(0)]);
    let [a, slot_id, nidx, tgt, nrules, ty, cls, gty] =
        ["a", "slot", "nidx", "tgt", "nrules", "type", "cls", "gty"].map(|name| r.n(name));
    let [tail, dom, body, head, us, args, m, gnp, gnidx, gnctors, grec] = [
        "tail", "dom", "body", "head", "us", "args", "m", "gnp", "gnidx", "gnctors", "grec",
    ]
    .map(|name| r.n(name));
    r.need_fact(np_rec_e(
        &key,
        h.get("k") + a.clone(),
        slot_id,
        nidx.clone(),
        tgt,
        nrules.clone(),
        ty.clone(),
        cls,
        gty,
    ));
    r.need(Bus::PiTail, [ty, h.get("recprefix") + nidx, tail.clone()]);
    r.ex(tail, PI, &[dom.clone(), body]);
    r.need(Bus::Spine, [dom, head.clone(), args]);
    r.ex(head, CONST, &[m.clone(), us]);
    let record = slot(&mut r.s, &r.g, m.clone());
    r.lt(record.rank, key[1].clone());
    r.premise(
        0,
        Bus::IndData,
        [m.clone(), gnp.clone(), gnidx, gnctors.clone(), grec],
    );
    r.need(Bus::IndMember, [m.clone(), key[0].clone(), c(0)]);
    r.eq(nrules.clone(), gnctors.clone());
    child(r, &key, AUX_RULE, a.clone(), c(0), nrules);
    r.give_fact(np_aux(&key, a.clone(), m, gnp, gnctors));
    r.give_fact(np_aux_rule(&key, a, c(0)));
}

/// C12 for rule `j` of auxiliary `a` (`NestedPublicRelaxedCertificate.lean:203–205`):
/// `a.rules.map (·.ctor) = m.ctors.map (·.index)` entry `j` (`CtorOf(ctor, m, j)`) and
/// `∃ q, before.2.ctorData k.index g.numParams row.numFields q` (ranked `CtorData` before the
/// block). It is entry `j` of auxiliary `a`'s rule table; `NpAuxRule(K, a, j)` says the rules
/// below `j` are checked.
fn aux_rule(r: &mut Rule<'_>) {
    let key = at_first(r);
    let h = read_hdr(r, key.clone());
    let [a, j, m, gnp, gnctors, ctor, nf, rhs, gen] =
        ["a", "j", "m", "gnp", "gnctors", "ctor", "nf", "rhs", "gen"].map(|name| r.n(name));
    step(
        r,
        &key,
        AUX_RULE,
        [a.clone(), c(0)],
        j.clone(),
        [c(0), c(0)],
        [c(0), c(0)],
    );
    r.need_fact(np_aux(&key, a.clone(), m.clone(), gnp.clone(), gnctors));
    r.need_fact(np_aux_rule(&key, a.clone(), j.clone()));
    r.need_fact(np_rule_e(
        &key,
        h.get("k") + a.clone(),
        j.clone(),
        ctor.clone(),
        nf.clone(),
        rhs,
        gen,
    ));
    r.need(Bus::CtorOf, [ctor.clone(), m, j.clone()]);
    r.premise(0, Bus::CtorData, [ctor, gnp, nf]);
    r.give_fact(np_aux_rule(&key, a, j + c(1)));
}
