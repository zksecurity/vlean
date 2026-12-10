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
        "np-classes-crih-nil"
        | "np-classes-crih-hit"
        | "np-classes-crih-skip-head"
        | "np-classes-crih-skip-motive"
        | "np-classes-crih-skip-noargs"
        | "np-classes-crih-skip-lasthead"
        | "np-classes-crih-skip-below" => crih(r, rule),
        "np-classes-crminor" => crminor(r),
        "np-classes-npc-member"
        | "np-classes-npc-ind"
        | "np-classes-npc-other-kind"
        | "np-classes-npc-other-block" => npc(r, rule),
        "np-classes-crslots-nil" | "np-classes-crslots-motive" | "np-classes-crslots-minor" => {
            crslots(r, rule)
        }
        "np-classes-crrecall-nil" | "np-classes-crrecall-step" => crrecall(r, rule),
        "np-classes-cread" => cread(r),
        "np-classes-memscan-nil" | "np-classes-memscan-hit" | "np-classes-memscan-miss" => {
            memscan(r, rule)
        }
        "np-classes-memscanall-nil" | "np-classes-memscanall-step" => memscanall(r, rule),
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

/// The certificate key `(block, first)` of a keyed row.
pub(super) fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The header fields of a row, in `NpHdr` order.
pub(super) const HDR: [&str; 16] = [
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
pub(super) const N_P: usize = 2;
pub(super) const N_RECS: usize = 5;
pub(super) const N_SLOTS: usize = 7;
pub(super) const N_CLS: usize = 8;
pub(super) const REC_PREFIX: usize = 12;

/// The scalar header `NpHdr(K, …)` of the row's block, read from the row's header fields.
pub(super) fn hdr(r: &mut Rule<'_>) -> [E; 16] {
    let k = key(r);
    let f = HDR.map(|name| r.n(name));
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

/// `NpSlot(K, s, …)` read from the row's slot fields (`motive`, `ind`, `lvls`, `ds`, `cls`,
/// `ctor`, `n_ihs`), with `s` and `n_ihs` given.
fn slot_entry(r: &mut Rule<'_>, s: E, n_ihs: E) -> [E; 5] {
    let k = key(r);
    let [motive, ind, lvls, ds, cls, ctor] =
        ["motive", "ind", "lvls", "ds", "cls", "ctor"].map(|name| r.n(name));
    r.need_fact(np_slot(
        &k,
        s,
        motive.clone(),
        ind.clone(),
        lvls.clone(),
        ds.clone(),
        cls.clone(),
        ctor,
        n_ihs,
    ));
    [motive, ind, lvls, ds, cls]
}

/// The kind of `e` is not `kind`.
fn not_kind(r: &mut Rule<'_>, e: E, kind: u32) {
    let node = expression(&mut r.s, &r.g, e);
    differ(r, node.kind, c(kind));
}

/// `classReadMinor`'s IH filterMap (`ClassRead.lean:92–104`) at binder `q` of `fvs`: one rule
/// per case of the `match`, each reaching its case through the earlier ones.
fn crih(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [mp, d, fvs, q, s, l] = ["mp", "d", "fvs", "q", "s", "l"].map(|name| r.n(name));
    if rule == "np-classes-crih-nil" {
        // `List.range fvs.length` is exhausted: the IHs read are all of slot `s`'s.
        let [_, _, _, len, _, _] = r.ea(fvs.clone());
        r.eq(len, q.clone());
        slot_entry(r, s.clone(), l.clone());
        r.give_fact(np_crih(&k, mp, d, fvs, q, s, l));
        return;
    }
    let [fv, ty, pn, pds, res, h, args] =
        ["fv", "ty", "pn", "pds", "res", "h", "args"].map(|name| r.n(name));
    // `(fvs.getD q default).fvarTypeD.piResult.getAppFn`
    get(r, fvs.clone(), q.clone(), fv.clone());
    let [_, annotation, _] = r.ex(fv, FVAR, &[]).fields;
    r.eq(annotation, ty.clone());
    r.need_fact(np_pi_all(ty, pn, pds, res.clone()));
    r.need(Bus::Spine, [res, h.clone(), args.clone()]);
    // The skips keep `l` and read the rest of the binders.
    let skip = np_crih(
        &k,
        mp.clone(),
        d.clone(),
        fvs.clone(),
        q.clone() + c(1),
        s.clone(),
        l.clone(),
    );
    let done = np_crih(
        &k,
        mp.clone(),
        d.clone(),
        fvs.clone(),
        q.clone(),
        s.clone(),
        l.clone(),
    );
    // `| _ => none`: the head is not a free variable.
    if rule == "np-classes-crih-skip-head" {
        not_kind(r, h, FVAR);
        r.need_fact(skip);
        r.give_fact(done);
        return;
    }
    // `| .fvar p' _ => match classOfMotiveVar nP motPos p' with`
    let [p, ..] = r.ex(h, FVAR, &[]).fields;
    let n_p = hdr(r)[N_P].clone();
    let [_, _, _, motives, _, _] = r.ea(mp.clone());
    if rule == "np-classes-crih-skip-motive" {
        // `| none => none`: `classOfMotiveVar` is `none` below the parameters or when
        // `findIdx?` misses (`low` selects which).
        let low = r.s.flag(&r.g, "low");
        let below = r.s.and(r.g.clone(), low.clone());
        let above = r.g.clone() - below.clone();
        r.s.lt(&below, p.clone(), n_p.clone());
        r.s.le(&above, n_p.clone(), p.clone());
        r.need_fact_when(np_find_n(mp, p - n_p, c(0), motives), above);
        r.need_fact(skip);
        r.give_fact(done);
        return;
    }
    // `| some t => match …getAppArgs.getLast? with`
    let t = r.n("t");
    r.le(n_p.clone(), p.clone());
    r.need_fact(np_find_n(mp.clone(), p - n_p, c(0), t.clone()));
    r.lt(t.clone(), motives);
    let [nonempty, _, a, ..] = r.ea(args);
    if rule == "np-classes-crih-skip-noargs" {
        // `| none => none`
        r.eq(nonempty, c(0));
        r.need_fact(skip);
        r.give_fact(done);
        return;
    }
    // `| some a => match a.getAppFn with`
    r.eq(nonempty, c(1));
    let [h2, args2] = ["h2", "args2"].map(|name| r.n(name));
    r.need(Bus::Spine, [a, h2.clone(), args2]);
    if rule == "np-classes-crih-skip-lasthead" {
        // `| _ => none`
        not_kind(r, h2, FVAR);
        r.need_fact(skip);
        r.give_fact(done);
        return;
    }
    // `| .fvar f _ => if d ≤ f then some (f - d, t) else none`
    let [f, ..] = r.ex(h2, FVAR, &[]).fields;
    if rule == "np-classes-crih-skip-below" {
        r.lt(f, d);
        r.need_fact(skip);
        r.give_fact(done);
        return;
    }
    r.le(d.clone(), f.clone());
    r.need_fact(np_ih(&k, s.clone(), l.clone(), f - d.clone(), t));
    r.need_fact(np_crih(
        &k,
        mp.clone(),
        d,
        fvs.clone(),
        q.clone() + c(1),
        s,
        l.clone() + c(1),
    ));
    r.give_fact(done);
}

// ClassRead.lean classReadMinor (`:83–106`): the binders `n := dom.piBinders.1.length` opened at
// `d`, the conclusion `motive_c … (C …)`, and the IHs.
fn crminor(r: &mut Rule<'_>) {
    let k = key(r);
    let [mp, d, dom, s, n, pds, res, fvs, concl, h, args, cls, h2, args2] = [
        "mp", "d", "dom", "s", "n", "pds", "res", "fvs", "concl", "h", "args", "c", "h2", "args2",
    ]
    .map(|name| r.n(name));
    // `let n := dom.piBinders.1.length`
    r.need_fact(np_pi_all(dom.clone(), n.clone(), pds, res));
    // `let (fvs, concl) ← openPisAtFvars n dom d`
    r.need_fact(np_open(
        dom.clone(),
        n,
        d.clone(),
        fvs.clone(),
        concl.clone(),
    ));
    // `let .fvar p _ := concl.getAppFn | none`
    r.need(Bus::Spine, [concl, h.clone(), args.clone()]);
    let [p, ..] = r.ex(h, FVAR, &[]).fields;
    // `let c ← classOfMotiveVar nP motPos p`
    let n_p = hdr(r)[N_P].clone();
    let [_, _, _, motives, _, _] = r.ea(mp.clone());
    r.le(n_p.clone(), p.clone());
    r.need_fact(np_find_n(mp.clone(), p - n_p, c(0), cls.clone()));
    r.lt(cls.clone(), motives);
    // `let .const C _ := (← concl.getAppArgs.getLast?).getAppFn | none`
    let [nonempty, _, last, ..] = r.ea(args);
    r.eq(nonempty, c(1));
    r.need(Bus::Spine, [last, h2.clone(), args2]);
    let [ctor, ..] = r.ex(h2, CONST, &[]).fields;
    // `pure (.minor c C ihs)`: slot `s` is that minor, its IHs read from the binders.
    let [ind, lvls, ds, n_ihs] = ["ind", "lvls", "ds", "n_ihs"].map(|name| r.n(name));
    r.need_fact(np_slot(
        &k,
        s.clone(),
        c(0),
        ind,
        lvls,
        ds,
        cls,
        ctor,
        n_ihs,
    ));
    r.need_fact(np_crih(
        &k,
        mp.clone(),
        d.clone(),
        fvs,
        c(0),
        s.clone(),
        c(0),
    ));
    r.give_fact(np_crminor(&k, mp, d, dom, s));
}

/// GenRec.lean classNPcOf (`:490–494`): `if p.memberNames.contains I then p.nP else match
/// fe.find? I with | some (.indInfo _ caps) => caps.nparams | _ => 0`, one rule per case; `fe`
/// is the source view (level 0).
fn npc(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let i = r.n("i");
    let member = if rule == "np-classes-npc-member" {
        1
    } else {
        0
    };
    r.need(Bus::IndMember, [i.clone(), k[0].clone(), c(member)]);
    let n = match rule {
        "np-classes-npc-member" => hdr(r)[N_P].clone(),
        // `| some (.indInfo _ caps) => caps.nparams`
        "np-classes-npc-ind" => {
            let [arity, ty, nparams, n_idx, all, ctors] =
                ["arity", "ty", "nparams", "n_idx", "all", "ctors"].map(|name| r.n(name));
            r.need_fact(np_view_ind(
                &k,
                c(0),
                i.clone(),
                arity,
                ty,
                nparams.clone(),
                n_idx,
                all,
                ctors,
            ));
            nparams
        }
        // `| _ => 0`: a source record of another kind, or none.
        "np-classes-npc-other-kind" => {
            r.need_fact(np_view_not(&k, i.clone(), c(0)));
            c(0)
        }
        // `| _ => 0`: a constant of the block that is not a member has no source record.
        _ => {
            let rank = slot(&mut r.s, &r.g, i.clone()).rank;
            r.le(k[1].clone(), rank);
            c(0)
        }
    };
    r.give_fact(np_npc(&k, i, n));
}

/// ClassRead.lean classReadSlots (`:111–125`), one rule per case; the `none` cases (`n + 1` at a
/// term that is no `∀`, and the `none`s of the motive reading and of `classReadMinor`) have none.
fn crslots(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [mp, d, e, s] = ["mp", "d", "e", "s"].map(|name| r.n(name));
    if rule == "np-classes-crslots-nil" {
        // `| 0, _, _, _ => some []`: the slots end here.
        let n_slots = hdr(r)[N_SLOTS].clone();
        r.eq(s.clone(), n_slots);
        r.give_fact(np_crslots(&k, c(0), mp, d, e, s));
        return;
    }
    // `| n + 1, motPos, d, .forallE dom body => do`
    let [n, dom, body, m, bs, res, fv, body2] =
        ["n", "dom", "body", "m", "bs", "res", "fv", "body2"].map(|name| r.n(name));
    r.lt(c(0), n.clone());
    r.ex(e.clone(), PI, &[dom.clone(), body.clone()]);
    r.need_fact(np_pi_all(dom.clone(), m, bs.clone(), res.clone()));
    let mp2 = if rule == "np-classes-crslots-motive" {
        // `| .sort _ => do let (bs, _) := dom.piBinders; let mdom ← bs.getLast?;
        //   let .const I us := mdom.getAppFn | none;
        //   pure (ClassSlot.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)`
        r.ex(res, SORT, &[]);
        let [nonempty, _, mdom, ..] = r.ea(bs);
        r.eq(nonempty, c(1));
        let [h, args, npc, ds, ctor, n_ihs, mp2, x] =
            ["h", "args", "npc", "ds", "ctor", "n_ihs", "mp2", "x"].map(|name| r.n(name));
        r.need(Bus::Spine, [mdom, h.clone(), args.clone()]);
        let [ind, us, _] = r.ex(h, CONST, &[]).fields;
        r.need_fact(np_npc(&k, ind.clone(), npc.clone()));
        r.need_fact(np_take(args, npc, ds.clone()));
        // The motive is class `|motPos|`.
        let [_, _, _, motives, _, _] = r.ea(mp.clone());
        r.need_fact(np_slot(
            &k,
            s.clone(),
            c(1),
            ind,
            us,
            ds,
            motives,
            ctor,
            n_ihs,
        ));
        // `let motPos' := … motPos ++ [d - np]`
        let n_p = hdr(r)[N_P].clone();
        r.le(n_p.clone(), d.clone());
        r.ex(x.clone(), BVAR, &[d.clone() - n_p]);
        r.array(false, mp2.clone(), mp.clone(), x);
        mp2
    } else {
        // `| _ => classReadMinor np motPos d dom`
        not_kind(r, res, SORT);
        r.need_fact(np_crminor(
            &k,
            mp.clone(),
            d.clone(),
            dom.clone(),
            s.clone(),
        ));
        mp.clone()
    };
    // `let rest ← classReadSlots nPc np n motPos' (d + 1) (body.instantiate1 (.fvar d dom))`
    r.ex(fv.clone(), FVAR, &[d.clone(), dom]);
    r.need_fact(np_inst1(body, fv, c(0), body2.clone()));
    r.need_fact(np_crslots(
        &k,
        n.clone() - c(1),
        mp2,
        d.clone() + c(1),
        body2,
        s.clone() + c(1),
    ));
    r.give_fact(np_crslots(&k, n, mp, d, e, s));
}

/// ClassRead.lean classRead (`:136–142`), `recs.mapM fun rc => …` over the recursors in order:
/// `nil`, and `step` reading recursor `r`'s class (`NpCRRec`).
fn crrecall(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-classes-crrecall-nil" {
        r.give_fact(np_crrec_all(&k, c(0)));
        return;
    }
    let rec = r.n("r");
    r.need_fact(np_crrec_all(&k, rec.clone()));
    r.need_fact(np_crrec(&k, rec.clone()));
    r.give_fact(np_crrec_all(&k, rec + c(1)));
}

/// ClassRead.lean classRead (`:129–143`): `let rc0 ← recs.head?; let (_, body) ← openPisAtFvars
/// nP rc0.cvR.type 0; let slots ← classReadSlots nPc nP (rc0.rP - nP) [] nP body`, then every
/// recursor's class. `rc0.rP` is the header's `recPrefix`.
fn cread(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r);
    let [rslot, r_n_idx, tgt, n_rules, ty, cls, gty, fvs, body, nil] = [
        "rslot", "r_n_idx", "tgt", "n_rules", "ty", "cls", "gty", "fvs", "body", "nil",
    ]
    .map(|name| r.n(name));
    r.need_fact(np_rec_e(
        &k,
        c(0),
        rslot,
        r_n_idx,
        tgt,
        n_rules,
        ty.clone(),
        cls,
        gty,
    ));
    let n_p = h[N_P].clone();
    r.need_fact(np_open(ty, n_p.clone(), c(0), fvs, body.clone()));
    let [nonempty, ..] = r.ea(nil.clone());
    r.eq(nonempty, c(0));
    let rec_prefix = h[REC_PREFIX].clone();
    r.le(n_p.clone(), rec_prefix.clone());
    r.need_fact(np_crslots(
        &k,
        rec_prefix - n_p.clone(),
        nil,
        n_p,
        body,
        c(0),
    ));
    r.need_fact(np_crrec_all(&k, h[N_RECS].clone()));
    r.give_fact(np_cread(&k));
}

/// The class table entry `NpCls(K, c, …)` read from the row's class fields (`ind`, `lvls`,
/// `ds`, `n_pc`, `n_idx`, `n_ctors`, `former_ty`) with `member` given.
fn cls_entry(r: &mut Rule<'_>, cls: E, member: E) -> [E; 7] {
    let k = key(r);
    let f = ["ind", "lvls", "ds", "n_pc", "n_idx", "n_ctors", "former_ty"].map(|name| r.n(name));
    let [ind, lvls, ds, n_pc, n_idx, n_ctors, former_ty] = f.clone();
    r.need_fact(np_cls(
        &k, cls, ind, lvls, ds, n_pc, n_idx, member, n_ctors, former_ty,
    ));
    f
}

/// C24 memberClasses (`NestedPublicRelaxedCertificate.lean:235–236`): `(w.classes.filter
/// (·.member == some t)).length`, counted over the classes below `c` (`member` is `t + 1`).
fn memscan(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let t = r.n("t");
    if rule == "np-classes-memscan-nil" {
        r.give_fact(np_mem_scan(&k, t, c(0), c(0)));
        return;
    }
    let [cls, hits] = ["c", "hits"].map(|name| r.n(name));
    r.need_fact(np_mem_scan(&k, t.clone(), cls.clone(), hits.clone()));
    let next = if rule == "np-classes-memscan-hit" {
        // `·.member == some t`: kept.
        cls_entry(r, cls.clone(), t.clone() + c(1));
        hits + c(1)
    } else {
        // Dropped: `member` is `none` (0) or another member.
        let member = r.n("member");
        cls_entry(r, cls.clone(), member.clone());
        differ(r, member, t.clone() + c(1));
        hits
    };
    r.give_fact(np_mem_scan(&k, t, cls + c(1), next));
}

/// C24 memberClasses: `(List.range k).all (fun t => … .length == 1)`, over the members below
/// `t`.
fn memscanall(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-classes-memscanall-nil" {
        r.give_fact(np_mem_scan_all(&k, c(0)));
        return;
    }
    let t = r.n("t");
    let n_cls = hdr(r)[N_CLS].clone();
    r.need_fact(np_mem_scan_all(&k, t.clone()));
    r.need_fact(np_mem_scan(&k, t.clone(), n_cls, c(1)));
    r.give_fact(np_mem_scan_all(&k, t + c(1)));
}
