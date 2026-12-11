//! The `classes` rules of the nested public certificate (`docs/nested-public/classes.md`):
//! con-leche's class reader (`Kernel/Inductives/ClassRead.lean`) and the class checks C20–C24 of
//! the relaxed certificate, one rule per case (`docs/nested-public/contract.md` §1.13).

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
        | "np-classes-crih-skip-motive-low"
        | "np-classes-crih-skip-motive-miss"
        | "np-classes-crih-skip-noargs"
        | "np-classes-crih-skip-lasthead"
        | "np-classes-crih-skip-below" => crih(r, rule),
        "np-classes-crminor" => crminor(r),
        "np-classes-npc-member" | "np-classes-npc-ind" | "np-classes-npc-other-kind" => {
            npc(r, rule)
        }
        "np-classes-crslots-nil" | "np-classes-crslots-motive" | "np-classes-crslots-minor" => {
            crslots(r, rule)
        }
        "np-classes-crrecall-nil" | "np-classes-crrecall-step" => crrecall(r, rule),
        "np-classes-cread" => cread(r),
        "np-classes-memscan-nil" | "np-classes-memscan-hit" | "np-classes-memscan-miss" => {
            memscan(r, rule)
        }
        "np-classes-memscanall-nil" | "np-classes-memscanall-step" => memscanall(r, rule),
        "np-classes-motpos-nil" | "np-classes-motpos-motive" | "np-classes-motpos-minor" => {
            motpos(r, rule)
        }
        "np-classes-reccls" => reccls(r),
        "np-classes-key" => key_ok(r),
        "np-classes-major-member" => major_member(r),
        "np-classes-major-outside" => major_outside(r),
        "np-classes-clsctors-nil"
        | "np-classes-clsctors-member"
        | "np-classes-clsctors-outside" => clsctors(r, rule),
        "np-classes-pins-member" | "np-classes-pins-outside" => pins(r, rule),
        "np-classes-pinsds-nil" | "np-classes-pinsds-step" => pinsds(r, rule),
        "np-classes-classes-step-nil" | "np-classes-classes-step-step" => classes_step(r, rule),
        "np-classes-classes-done" => classes_done(r),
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

// List.findIdx? (· == v), as `classOfMotiveVar` (`ClassRead.lean:79–80`) uses it on the bvar-coded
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
    // `motive` read free: only `crih-nil` reads this, after `crminor` fixed `motive = 0` at `s`
    // (the header's slot rows pin the fields a slot kind does not use).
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
    if rule == "np-classes-crih-skip-motive-miss" {
        // `| none => none`, `classOfMotiveVar`'s `if nP ≤ p then motPos.findIdx? (· == p - nP)`
        // at `none`: `findIdx?` misses.
        r.le(n_p.clone(), p.clone());
        r.need_fact(np_find_n(mp, p - n_p, c(0), motives));
        r.need_fact(skip);
        r.give_fact(done);
        return;
    }
    if rule == "np-classes-crih-skip-motive-low" {
        // `| none => none`, `classOfMotiveVar`'s `else none`: `p < nP`.
        r.lt(p, n_p);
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
    // Relies on `motive = 0` fixed here: `ind`, `lvls`, `ds` (no field of `.minor`) stay
    // unread; the header's slot rows pin them.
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
        // `| _ => 0`: no `indInfo` record (another kind, or none) in the source view.
        _ => {
            r.need_fact(np_view_not(&k, i.clone(), c(0)));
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
        // Relies on `motive = 1` fixed here: `ctor`, `nIhs` (no field of `.motive`) stay unread;
        // the header's slot rows pin them.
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

/// ClassRead.lean classRead (`:136–139`), `recs.mapM fun rc => …` over the recursors from `r`
/// (`List.mapM`): `nil` at the end (`[] ↦ pure []`), and `step` (`rc :: rcs`) reading recursor
/// `r`'s class (`NpCRRec`), then the rest.
fn crrecall(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-classes-crrecall-nil" {
        let n_recs = hdr(r)[N_RECS].clone();
        r.give_fact(np_crrec_all(&k, n_recs));
        return;
    }
    let rec = r.n("r");
    r.need_fact(np_crrec(&k, rec.clone()));
    r.need_fact(np_crrec_all(&k, rec.clone() + c(1)));
    r.give_fact(np_crrec_all(&k, rec));
}

/// ClassRead.lean classRead (`:130–140`): `let rc0 ← recs.head?; let (_, body) ← openPisAtFvars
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
    r.need_fact(np_crrec_all(&k, c(0)));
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
/// (·.member == some t)).length` over the classes from `c` (`List.filter`, then `List.length`):
/// `nil` at the end, `hit` and `miss` the two branches of `filter`'s `a :: l` (`member` is
/// `t + 1`).
fn memscan(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let t = r.n("t");
    if rule == "np-classes-memscan-nil" {
        let n_cls = hdr(r)[N_CLS].clone();
        r.give_fact(np_mem_scan(&k, t, n_cls, c(0)));
        return;
    }
    let [cls, hits] = ["c", "hits"].map(|name| r.n(name));
    r.need_fact(np_mem_scan(&k, t.clone(), cls.clone() + c(1), hits.clone()));
    let count = if rule == "np-classes-memscan-hit" {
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
    r.give_fact(np_mem_scan(&k, t, cls, count));
}

/// C24 memberClasses: `(List.range k).all (fun t => … .length == 1)` over the members from `t`
/// (`List.all`): `nil` at `k`, `step` (`t :: ts`) reading member `t`'s count, then the rest.
fn memscanall(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-classes-memscanall-nil" {
        let members = hdr(r)[4].clone();
        r.give_fact(np_mem_scan_all(&k, members));
        return;
    }
    let t = r.n("t");
    r.need_fact(np_mem_scan(&k, t.clone(), c(0), c(1)));
    r.need_fact(np_mem_scan_all(&k, t.clone() + c(1)));
    r.give_fact(np_mem_scan_all(&k, t));
}

/// ClassRead.lean classRead (`:134–135`): `motPos := (List.range slots.length).filter fun s =>
/// match slots[s]? with | some (.motive _) => true | _ => false`, over the slots below `s`.
fn motpos(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let mp = r.n("mp");
    if rule == "np-classes-motpos-nil" {
        // `List.range 0 = []`.
        let [nonempty, ..] = r.ea(mp.clone());
        r.eq(nonempty, c(0));
        r.give_fact(np_mot_pos(&k, c(0), mp));
        return;
    }
    let [s, ind, lvls, ds, cls, ctor, n_ihs] =
        ["s", "ind", "lvls", "ds", "cls", "ctor", "n_ihs"].map(|name| r.n(name));
    r.need_fact(np_mot_pos(&k, s.clone(), mp.clone()));
    let next = if rule == "np-classes-motpos-motive" {
        // `| some (.motive _) => true`: `s` is kept.
        // Relies on `motive = 1` fixed here: no other slot field is read.
        r.need_fact(np_slot(
            &k,
            s.clone(),
            c(1),
            ind,
            lvls,
            ds,
            cls,
            ctor,
            n_ihs,
        ));
        let [mp2, x] = ["mp2", "x"].map(|name| r.n(name));
        r.ex(x.clone(), BVAR, std::slice::from_ref(&s));
        r.array(false, mp2.clone(), mp, x);
        mp2
    } else {
        // `| _ => false`: a minor premise is dropped.
        // Relies on `motive = 0` fixed here: no other slot field is read.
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
        mp
    };
    r.give_fact(np_mot_pos(&k, s + c(1), next));
}

// ClassRead.lean classRead (`:136–139`): `let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type
// 0; let .fvar p _ := concl.getAppFn | none; classOfMotiveVar nP motPos p` at recursor `r`, whose
// `mI` is `recPrefix + nIdx` (`NestedPublicLayout.lean:38`) and whose `recCls` entry is `cls`.
fn reccls(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r);
    let [rec, rslot, r_n_idx, tgt, n_rules, ty, cls, gty, fvs, concl, head, args, mp] = [
        "r", "rslot", "r_n_idx", "tgt", "n_rules", "ty", "cls", "gty", "fvs", "concl", "head",
        "args", "mp",
    ]
    .map(|name| r.n(name));
    r.need_fact(np_rec_e(
        &k,
        rec.clone(),
        rslot,
        r_n_idx.clone(),
        tgt,
        n_rules,
        ty.clone(),
        cls.clone(),
        gty,
    ));
    let m_i = h[REC_PREFIX].clone() + r_n_idx;
    r.need_fact(np_open(ty, m_i + c(1), c(0), fvs, concl.clone()));
    r.need(Bus::Spine, [concl, head.clone(), args]);
    let [p, ..] = r.ex(head, FVAR, &[]).fields;
    // `classOfMotiveVar nP motPos p = if nP ≤ p then motPos.findIdx? (· == p - nP) else none`,
    // at `some cls`.
    let n_p = h[N_P].clone();
    r.need_fact(np_mot_pos(&k, h[N_SLOTS].clone(), mp.clone()));
    r.le(n_p.clone(), p.clone());
    let [_, _, _, motives, _, _] = r.ea(mp.clone());
    r.need_fact(np_find_n(mp, p - n_p, c(0), cls.clone()));
    r.lt(cls, motives);
    r.give_fact(np_crrec(&k, rec));
}

/// The header arrays `NpHdrA(K, …)` of the row's block, read from the row's `hdra_*` fields.
pub(super) const HDRA: [&str; 12] = [
    "hdra_params",
    "hdra_holes",
    "hdra_t_holes",
    "hdra_phs",
    "hdra_chs",
    "hdra_id_lv",
    "hdra_sh_lv",
    "hdra_rec_lv",
    "hdra_elim",
    "hdra_names",
    "hdra_recs",
    "hdra_member_apps",
];

/// Positions in [`HDRA`].
pub(super) const PARAMS: usize = 0;
pub(super) const SH_LV: usize = 6;

/// The header arrays `NpHdrA(K, …)`, read from the row's `hdra_*` fields.
pub(super) fn hdra(r: &mut Rule<'_>) -> [E; 12] {
    let k = key(r);
    let f = HDRA.map(|name| r.n(name));
    let [params, holes, t_holes, phs, chs, id_lv, sh_lv, rec_lv, elim, names, recs, member_apps] =
        f.clone();
    r.need_fact(np_hdr_a(
        &k,
        params,
        holes,
        t_holes,
        phs,
        chs,
        id_lv,
        sh_lv,
        rec_lv,
        elim,
        names,
        recs,
        member_apps,
    ));
    f
}

/// Class `c`'s key `w.read.classes[c]`: the motive slot `NpSlot(K, s, 1, ind, lvls, ds, c, …)` (a
/// motive's `cls` is its class ordinal), moved to the block's parameters by GenRec.lean
/// classKeyCanon (`:485–487`, `ds.map (targetCanonParams params)`, op 7 of `NpMap` with `params`
/// the header's). Op 7 reads no level array, so the map is read at the row's empty level array
/// `lnil`, as every producer of op 7 states it (`docs/nested-public/contract.md` §1.1, `NpMap`'s
/// ignored arrays). Returns `ind`, `lvls` and the moved `ds`.
fn class_key(r: &mut Rule<'_>, cls: E, params: E) -> [E; 3] {
    let k = key(r);
    let [s, ind, lvls, ds, ctor, n_ihs, dsc, lnil] =
        ["s", "ind", "lvls", "ds", "ctor", "n_ihs", "dsc", "lnil"].map(|name| r.n(name));
    let [snoc, ..] = r.la(lnil.clone());
    r.eq(snoc, c(0));
    // Relies on `motive = 1` fixed here: `ctor`, `nIhs` (no field of `.motive`) stay unread;
    // the header's slot rows pin them.
    r.need_fact(np_slot(
        &k,
        s,
        c(1),
        ind.clone(),
        lvls.clone(),
        ds.clone(),
        cls,
        ctor,
        n_ihs,
    ));
    r.need_fact(np_map(
        c(7),
        c(0),
        c(0),
        c(0),
        params,
        lnil,
        ds,
        dsc.clone(),
    ));
    [ind, lvls, dsc]
}

// NestedPublicRelaxedCertificate.lean classScopes (`:227–228`) at class `c`:
// `(classKeyCanon w.params key).ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP)` (`NpScopeA`).
fn key_ok(r: &mut Rule<'_>) {
    let k = key(r);
    let cls = r.n("c");
    let params = hdra(r)[PARAMS].clone();
    let n_p = hdr(r)[N_P].clone();
    let [_, _, dsc] = class_key(r, cls.clone(), params);
    r.need_fact(np_scope_a(dsc, n_p, c(0)));
    r.give_fact(np_key_ok(&k, cls));
}

// NestedPublicGenerator.lean MajorLiteral.member (`:73–79`) at class `c`, the key
// `classKeyCanon w.params w.read.classes[c]` and `M = w.classes[c]` (`classes`,
// `NestedPublicRelaxedCertificate.lean:230–234`); with the same reads, pubMajor's `| some t` arm
// (`NestedPublicGenerator.lean:39–45`):
// `let ms ← p.members[t]?; if key.lvls == p.lps.map .param && key.ds.take p.nP ==
// pfvs.take p.nP then pure {…}` at its `true` branch, `pfvs = w.params`.
fn major_member(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, t, m_n_idx, m_n_ctors, m_type, m_type_r, pt, former_ty, pre] = [
        "c",
        "t",
        "m_n_idx",
        "m_n_ctors",
        "m_type",
        "m_type_r",
        "pt",
        "former_ty",
        "pre",
    ]
    .map(|name| r.n(name));
    let a = hdra(r);
    let n_p = hdr(r)[N_P].clone();
    let [ind, lvls, dsc] = class_key(r, cls.clone(), a[PARAMS].clone());
    // `member : p.memberNames.findIdx? (· == I) = some t`: `I` is no member name before `t`,
    // and `atMember : p.members[t]? = some m` names `I`.
    r.need_fact(np_take(k[0].clone(), t.clone(), pre.clone()));
    r.need(Bus::IndMember, [ind.clone(), pre, c(0)]);
    r.need_fact(np_mem(
        &k,
        t.clone(),
        ind.clone(),
        m_n_idx.clone(),
        m_n_ctors.clone(),
        m_type,
        m_type_r,
    ));
    // `levels : us = p.lps.map .param`
    r.eq(lvls.clone(), a[SH_LV].clone());
    // `parameters : args.take p.nP = params.take p.nP`
    r.need_fact(np_take(dsc, n_p.clone(), pt.clone()));
    r.need_fact(np_take(a[PARAMS].clone(), n_p.clone(), pt.clone()));
    // `{ ind := I, lvls := us, ds := params.take p.nP, nPc := p.nP, nIdx := m.nIdx,
    //    ctors := m.ctors, member := some t, … }`; the constructors are matched by `NpClsCtors`.
    r.need_fact(np_cls(
        &k,
        cls.clone(),
        ind,
        lvls,
        pt,
        n_p,
        m_n_idx,
        t + c(1),
        m_n_ctors,
        former_ty,
    ));
    r.give_fact(np_major(&k, cls));
}

// NestedPublicGenerator.lean MajorLiteral.outside (`:80–97`) at class `c`; with the same reads,
// pubMajor's `| none` arm (`:46–55`): `I ≠ quotName`, `targetCtorsOf` (`constructors`), the
// `if ds.length == nPc && ds.all … && ds.any …` at `true` (`arity`, `scope`, `nested`), and
// pubOutsideIdx (`:27–33`): pubOutsideFormer's `indInfo` arm at `formerDefHeaded cv = false`
// (`stored`, `literal`, the `NpLInst`), `instPisWith ds ty` (`inst`) and `piBinders`' `(ibs,
// .sort _)` arm (`sort`), `nIdx = ibs.length`. `sameLevel` (`ClEq`) is MajorLiteral's alone.
fn major_outside(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, np, cs, dst, arity, vty, nparams, v_n_idx, all, ctors, pn, pbs, pres, ty0, ty, n_idx, ibs, ires, former_ty] =
        [
            "c",
            "np",
            "cs",
            "dst",
            "arity",
            "vty",
            "nparams",
            "v_n_idx",
            "all",
            "ctors",
            "pn",
            "pbs",
            "pres",
            "ty0",
            "ty",
            "n_idx",
            "ibs",
            "ires",
            "former_ty",
        ]
        .map(|name| r.n(name));
    let params = hdra(r)[PARAMS].clone();
    let h = hdr(r);
    let n_p = h[N_P].clone();
    let [ind, lvls, dsc] = class_key(r, cls.clone(), params);
    // `notMember : p.memberNames.findIdx? (· == I) = none`
    r.need(Bus::IndMember, [ind.clone(), k[0].clone(), c(0)]);
    // `notQuot : I ≠ quotName` holds of every encoded name (`docs/nested-public/contract.md` §0).
    // `constructors : targetCtorsOf fe I = some (np, ctors)`
    r.need_fact(np_container_res(&k, ind.clone(), np.clone(), cs.clone()));
    // `arity : (args.take np).length = np`
    r.need_fact(np_take(dsc, np.clone(), dst.clone()));
    let [_, _, _, len, _, _] = r.ea(dst.clone());
    r.eq(len, np.clone());
    // `scope : (args.take np).all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP)`
    r.need_fact(np_scope_a(dst.clone(), n_p, c(0)));
    // `nested : (args.take np).any (fun x => x.nestOcc p.memberNames 0 0)`
    r.need_fact(np_occ_any(
        dst.clone(),
        k[0].clone(),
        c(0),
        c(0),
        c(0),
        c(1),
    ));
    // `stored : fe.find? I = some (.indInfo cv caps)`, `fe` the source view
    r.need_fact(np_view_ind(
        &k,
        c(0),
        ind.clone(),
        arity.clone(),
        vty.clone(),
        nparams,
        v_n_idx,
        all,
        ctors,
    ));
    // `literal : formerDefHeaded cv = false`: `cv.type.piResult` is a sort.
    r.need_fact(np_pi_all(vty.clone(), pn, pbs, pres.clone()));
    r.ex(pres, SORT, &[]);
    // `inst : instPisWith (args.take np) (cv.type.instantiateLevelParams cv.levelParams us) =
    //   some ty`
    // The level list covers the declaration's universe parameters: Lean's `Level.subst` keeps a
    // parameter past the list as `param (num j)`, which the instantiation of the raw type cannot
    // express (raw `param j` is not `num j` when `L = 1`), so the circuit reads only lists that
    // cover them, as every honest certificate's do.
    let [_, _, _, n_lvls, _] = r.la(lvls.clone());
    r.le(arity, n_lvls);
    r.need_fact(np_linst(vty, lvls.clone(), ty0.clone()));
    r.need_fact(np_inst_pis(dst.clone(), ty0, ty.clone()));
    // `sort : ty.piBinders.2 = .sort s`
    r.need_fact(np_pi_all(ty, n_idx.clone(), ibs, ires.clone()));
    let [s, ..] = r.ex(ires, SORT, &[]).fields;
    // `sameLevel : Level.isEquiv s p.resSort = some true`
    r.need_fact(cl_eq(s, h[13].clone(), c(2)));
    // `{ ind := I, lvls := us, ds := args.take np, nPc := np, nIdx := ty.piBinders.1.length,
    //    ctors := ctors, member := none, … }`; the constructors are matched by `NpClsCtors`.
    let [_, _, _, n_ctors, _, _] = r.ea(cs);
    r.need_fact(np_cls(
        &k,
        cls.clone(),
        ind,
        lvls,
        dst,
        np,
        n_idx,
        c(0),
        n_ctors,
        former_ty,
    ));
    r.give_fact(np_major(&k, cls));
}

/// `M.ctors` of class `c` against the class table's constructors `NpClsCtor(K, c, j, …)` from
/// `j` (list equality, `[]` and `a :: as`): `nil` at the table's count, and per entry one rule per
/// constructor of `MajorLiteral`: a member's `m.ctors`, an outside class's `ctors` of
/// `targetCtorsOf fe I` (RecCheck.lean:213, `nestContainer`'s `cs.map fun c => (c.1, c.2.2)`).
fn clsctors(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cls = r.n("c");
    if rule == "np-classes-clsctors-nil" {
        let member = r.n("member");
        let [.., n_ctors, _] = cls_entry(r, cls.clone(), member);
        r.give_fact(np_cls_ctors(&k, cls, n_ctors));
        return;
    }
    let [j, slot, nf] = ["j", "slot", "nf"].map(|name| r.n(name));
    r.need_fact(np_cls_ctors(&k, cls.clone(), j.clone() + c(1)));
    r.need_fact(np_cls_ctor(
        &k,
        cls.clone(),
        j.clone(),
        slot.clone(),
        nf.clone(),
    ));
    let member = if rule == "np-classes-clsctors-member" {
        // NestedPublicGenerator.lean MajorLiteral.member: `ctors := m.ctors`, member `t`.
        let [t, cty, cty_r] = ["t", "cty", "cty_r"].map(|name| r.n(name));
        r.need_fact(np_ctor_e(&k, t.clone(), j.clone(), slot, nf, cty, cty_r));
        t + c(1)
    } else {
        // NestedPublicGenerator.lean MajorLiteral.outside: `ctors` of `targetCtorsOf fe I`.
        let [ind, cs, x, n_pc, e_n_pc] = ["ind", "cs", "x", "n_pc", "e_n_pc"].map(|name| r.n(name));
        r.need_fact(np_container_res(&k, ind.clone(), n_pc, cs.clone()));
        get(r, cs, j.clone(), x.clone());
        r.ex(x, CONST, std::slice::from_ref(&slot));
        r.need_fact(np_ctor_entry(&k, ind, slot, c(1), e_n_pc, nf));
        c(0)
    };
    // The class table entry of `c`, at the member code of the case.
    let f = ["ind", "lvls", "ds", "n_pc", "n_idx", "n_ctors", "former_ty"].map(|name| r.n(name));
    let [ind, lvls, ds, n_pc, n_idx, n_ctors, former_ty] = f;
    r.need_fact(np_cls(
        &k,
        cls.clone(),
        ind,
        lvls,
        ds,
        n_pc,
        n_idx,
        member,
        n_ctors,
        former_ty,
    ));
    r.give_fact(np_cls_ctors(&k, cls, j));
}

// NestedPublicRelaxedCertificate.lean PinsAt (`:134–140`): `M.member = none → …`, at class `c`.
fn pins(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cls = r.n("c");
    if rule == "np-classes-pins-member" {
        // `M.member = some _`: the implication holds.
        let member = r.n("member");
        cls_entry(r, cls.clone(), member.clone());
        differ(r, member, c(0));
        r.give_fact(np_pins(&k, cls));
        return;
    }
    // `M.member = none`.
    let [ind, lvls, ds, ..] = cls_entry(r, cls.clone(), c(0));
    let n_p = hdr(r)[N_P].clone();
    // `∀ a ∈ M.ds, ∃ ty, b.infer source d a ty`
    r.need_fact(np_pins_ds(&k, cls.clone(), c(0)));
    // `fe.find? M.ind = some (.indInfo cv caps)`, `fe` the source view
    let [arity, vty, nparams, v_n_idx, all, ctors, pn, pbs, pres, ty0, sh] = [
        "arity", "vty", "nparams", "v_n_idx", "all", "ctors", "pn", "pbs", "pres", "ty0", "sh",
    ]
    .map(|name| r.n(name));
    r.need_fact(np_view_ind(
        &k,
        c(0),
        ind,
        arity.clone(),
        vty.clone(),
        nparams,
        v_n_idx,
        all,
        ctors,
    ));
    // `M.lvls.length = cv.levelParams.length`
    let [_, _, _, len, _] = r.la(lvls.clone());
    r.eq(len, arity);
    // `ConLeche.formerDefHeaded cv = false`
    r.need_fact(np_pi_all(vty.clone(), pn, pbs, pres.clone()));
    r.ex(pres, SORT, &[]);
    // `SpineAt source b.stage b.formals b.view d (cv.type.instantiateLevelParams cv.levelParams
    //   M.lvls) M.ds`, `b` the formers' bundle (1) and `d = nP`
    r.need_fact(np_linst(vty, lvls, ty0.clone()));
    r.need_fact(np_spine(&k, c(1), sh, n_p, ty0, ds, c(0)));
    r.give_fact(np_pins(&k, cls));
}

// NestedPublicRelaxedCertificate.lean PinsAt (`:137`): `∀ a ∈ M.ds, ∃ ty, b.infer source d a ty`
// over `M.ds.drop j`: `nil` at the end, `step` at entry `j`.
fn pinsds(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, j] = ["c", "j"].map(|name| r.n(name));
    let [_, _, ds, ..] = cls_entry(r, cls.clone(), c(0));
    if rule == "np-classes-pinsds-nil" {
        let [_, _, _, len, _, _] = r.ea(ds);
        r.eq(len, j.clone());
        r.give_fact(np_pins_ds(&k, cls, j));
        return;
    }
    let [a, aty, ih] = ["a", "aty", "ih"].map(|name| r.n(name));
    let n_p = hdr(r)[N_P].clone();
    get(r, ds, j.clone(), a.clone());
    r.need_fact(np_infer(&k, c(1), ih, n_p, a, aty));
    r.need_fact(np_pins_ds(&k, cls.clone(), j.clone() + c(1)));
    r.give_fact(np_pins_ds(&k, cls, j));
}

/// NestedPublicRelaxedCertificate.lean classScopes and classes (`:227–234`) over the classes
/// from `c`, following NestedPublicGenerator.lean pubMajors (`:63–67`, `rd.classes.mapM fun k =>
/// do let key ← classKeyOf …; pubMajor …`, `List.mapM`): `nil` at the end (`[] ↦ pure []`), and
/// `step` (`k :: ks`) reading class `c`'s key (`classKeyOf`: `NpKeyOk`), major (`NpMajor`), pins
/// and constructors, then the rest.
fn classes_step(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-classes-classes-step-nil" {
        let n_cls = hdr(r)[N_CLS].clone();
        r.give_fact(np_classes_step(&k, n_cls));
        return;
    }
    let cls = r.n("c");
    r.need_fact(np_key_ok(&k, cls.clone()));
    r.need_fact(np_major(&k, cls.clone()));
    r.need_fact(np_pins(&k, cls.clone()));
    r.need_fact(np_cls_ctors(&k, cls.clone(), c(0)));
    r.need_fact(np_classes_step(&k, cls.clone() + c(1)));
    r.give_fact(np_classes_step(&k, cls));
}

// NestedPublicRelaxedCertificate.lean C20–C24 (`:224–236`): `classRead` (`NpCRead`), classScopes
// and classes over every class, classCount (`w.read.classes.length = w.classes.length`: the
// motive positions counted over every slot), and memberClasses over every member.
fn classes_done(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r);
    let mp = r.n("mp");
    r.need_fact(np_cread(&k));
    r.need_fact(np_classes_step(&k, c(0)));
    r.need_fact(np_mot_pos(&k, h[N_SLOTS].clone(), mp.clone()));
    let [_, _, _, motives, _, _] = r.ea(mp);
    r.eq(motives, h[N_CLS].clone());
    r.need_fact(np_mem_scan_all(&k, c(0)));
    r.give_fact(np_classes(&k));
}
