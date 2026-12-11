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
        | "np-generator-scan-miss-cls"
        | "np-generator-scan-miss-ctor"
        | "np-generator-scan-motive" => scan(r, rule),
        "np-generator-minorslot" => minorslot(r),
        "np-generator-ihscan-nil" | "np-generator-ihscan-hit" | "np-generator-ihscan-miss" => {
            ihscan(r, rule)
        }
        "np-generator-fields-nil" | "np-generator-fields-ord" | "np-generator-fields-rec" => {
            fields_of(r, rule)
        }
        "np-generator-formerty-member" | "np-generator-formerty-outside" => formerty(r, rule),
        "np-generator-ctor-member" | "np-generator-ctor-outside" => ctor(r, rule),
        "np-generator-ctorgenall-nil" | "np-generator-ctorgenall-cons" => ctorgenall(r, rule),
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
const N_P: usize = 2;
const K: usize = 4;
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
        // `… else none`, `c' == c` false (`false && _ = false`).
        "np-generator-scan-miss-cls" => {
            let [cls2, ctor2] = fields(r, ["cls", "sctor"]);
            slot_entry(r, "", s.clone(), c(0), cls2.clone(), ctor2);
            differ(r, cls2, cls.clone());
            (hits, at)
        }
        // `… else none`, `c' == c` true and `C' == C` false (`true && b = b`).
        "np-generator-scan-miss-ctor" => {
            let ctor2 = r.n("sctor");
            slot_entry(r, "", s.clone(), c(0), cls.clone(), ctor2.clone());
            differ(r, ctor2, ctor.clone());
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

/// The class entry `NpCls(K, c, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy)`, read from
/// the row's fields with `member` given; returns `[ind, lvls, ds, nPc, nIdx, nCtors, formerTy]`.
fn cls_entry(r: &mut Rule<'_>, cls: E, member: E) -> [E; 7] {
    let k = key(r);
    let f = fields(
        r,
        ["ind", "lvls", "ds", "n_pc", "n_idx", "n_ctors", "former_ty"],
    );
    let [ind, lvls, ds, n_pc, n_idx, n_ctors, former_ty] = f.clone();
    r.need_fact(np_cls(
        &k, cls, ind, lvls, ds, n_pc, n_idx, member, n_ctors, former_ty,
    ));
    f
}

/// The class's `member`: `some t` (`t + 1`, `t` a field) or `none` (0).
fn member(r: &Rule<'_>, rule: &str) -> E {
    if rule.ends_with("-member") {
        r.n("t") + c(1)
    } else {
        c(0)
    }
}

/// `pubFormerTy fe p M` (`NestedPublicGenerator.lean:57–61`) is the class entry's `formerTy`.
fn formerty(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cls = r.n("c");
    let m = member(r, rule);
    let [ind, lvls, _, _, _, _, former_ty] = cls_entry(r, cls.clone(), m);
    if rule == "np-generator-formerty-member" {
        // `| some t => some (p.formers.getD t default).type`: the former's shape type `T*`.
        let [t, mslot, m_n_idx, m_n_ctors, mtype] =
            fields(r, ["t", "mslot", "m_n_idx", "m_n_ctors", "mtype"]);
        r.need_fact(np_mem(&k, t, mslot, m_n_idx, m_n_ctors, mtype, former_ty));
    } else {
        // `| none => (pubOutsideFormer fe M.ind M.lvls).map (·.2)`: `fe.find? I = some (.indInfo
        // cv _)` in the source view, `formerDefHeaded cv = false` (its `piResult` is a sort),
        // `cv.type.instantiateLevelParams cv.levelParams us`.
        let [arity, vtype, nparams, v_n_idx, all, ctors, pn, pds, pres] = fields(
            r,
            [
                "arity", "vtype", "nparams", "v_n_idx", "all", "ctors", "pn", "pds", "pres",
            ],
        );
        r.need_fact(np_view_ind(
            &k,
            c(0),
            ind,
            arity,
            vtype.clone(),
            nparams,
            v_n_idx,
            all,
            ctors,
        ));
        r.need_fact(np_pi_all(vtype.clone(), pn, pds, pres.clone()));
        r.ex(pres, SORT, &[]);
        r.need_fact(np_linst(vtype, lvls, former_ty));
    }
    r.give_fact(np_former_ty(&k, cls));
}

/// `pubCtorWith p rd M c ctor tyN` (`NestedPublicWalkedGenerator.lean:23–30`) gives the generator
/// entry `NpGenCtor(K, c, j, …)` of the class's constructor `j`, its kinds the `NpKind` entries.
fn ctor(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, j] = fields(r, ["c", "j"]);
    let m = member(r, rule);
    let [_, lvls, ds, _, _, _, _] = cls_entry(r, cls.clone(), m);
    let [slot, n_f, ty_d, ty_n, s] = fields(r, ["slot", "n_f", "ty_d", "ty_n", "s"]);
    r.need_fact(np_gen_ctor(
        &k,
        cls.clone(),
        j.clone(),
        slot.clone(),
        n_f.clone(),
        ty_d.clone(),
        ty_n.clone(),
        s.clone(),
    ));
    // `let tyD ← instPisWith M.ds (targetCtorAt M ctor.1)`.
    let at = if rule == "np-generator-ctor-member" {
        // `targetCtorAt`: `| some _ => c.type`, the constructor's shape type `T*`.
        let [t, ce_type, ce_type_r] = fields(r, ["t", "ce_type", "ce_type_r"]);
        r.need_fact(np_ctor_e(
            &k,
            t,
            j.clone(),
            slot.clone(),
            n_f.clone(),
            ce_type,
            ce_type_r.clone(),
        ));
        ce_type_r
    } else {
        // `| none => c.type.instantiateLevelParams c.levelParams M.lvls`, `c` the constructor's
        // record in the source view.
        let [arity, vtype, v_np, v_nf, parent, at] =
            fields(r, ["arity", "vtype", "v_np", "v_nf", "parent", "at"]);
        r.need_fact(np_view_ctor(
            &k,
            c(0),
            slot.clone(),
            arity,
            vtype.clone(),
            v_np,
            v_nf,
            parent,
        ));
        r.need_fact(np_linst(vtype, lvls, at.clone()));
        at
    };
    r.need_fact(np_inst_pis(ds, at, ty_d));
    // `let (_, ihs) ← (classMinorSlot rd c ctor.1.name).toOption`.
    r.need_fact(np_minor_slot(&k, cls.clone(), slot, s.clone()));
    // `let (fvs, _) ← openPisAtFvars ctor.2 tyN (p.nP + p.k)`.
    let h = hdr(r);
    let [fvs, body] = fields(r, ["fvs", "body"]);
    r.need_fact(np_open(
        ty_n,
        n_f,
        h[N_P].clone() + h[K].clone(),
        fvs.clone(),
        body,
    ));
    // `let kinds ← (classFieldsOf p ctor.1.name ihs 0 fvs).toOption`.
    r.need_fact(np_fields_of(&k, cls.clone(), j.clone(), s, fvs, c(0)));
    r.give_fact(np_ctor_gen(&k, cls, j));
}

/// `pubCtorsWith`' `(M.ctors.zip ds).mapM fun q => pubCtorWith …` (`NestedPublicWalkedGenerator.lean:40`)
/// by `List.mapM`'s equations, on the constructors `j' ≥ j` of class `c`.
fn ctorgenall(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cls = r.n("c");
    if rule == "np-generator-ctorgenall-nil" {
        // `mapM f [] = pure []`, at `M.ctors.drop nCtors`.
        let m = r.n("member");
        let [_, _, _, _, _, n_ctors, _] = cls_entry(r, cls.clone(), m);
        r.give_fact(np_ctor_gen_all(&k, cls, n_ctors));
        return;
    }
    // `mapM f (a :: as) = do let b ← f a; let bs ← mapM f as; pure (b :: bs)`.
    let j = r.n("j");
    r.need_fact(np_ctor_gen(&k, cls.clone(), j.clone()));
    r.need_fact(np_ctor_gen_all(&k, cls.clone(), j.clone() + c(1)));
    r.give_fact(np_ctor_gen_all(&k, cls, j));
}
