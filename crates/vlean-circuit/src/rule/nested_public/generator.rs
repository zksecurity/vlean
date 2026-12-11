//! The `generator` rules of the nested public certificate (`docs/nested-public/generator.md`):
//! con-leche's recursor generator (`Kernel/Inductives/GenRec.lean`) and the generator input of
//! the relaxed certificate (`pubGenWithData`, `NestedPublicWalkedGenerator.lean`), one rule per
//! case (`docs/nested-public/contract.md` §1.14).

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
        "np-generator-major" => major(r),
        "np-generator-motivety" => motivety(r),
        "np-generator-ihparts" => ihparts(r),
        "np-generator-minorty" => minorty(r),
        "np-generator-minorihs-nil" | "np-generator-minorihs-ord" | "np-generator-minorihs-rec" => {
            minorihs(r, rule)
        }
        "np-generator-pre-motive" | "np-generator-pre-minor" => pre(r, rule),
        "np-generator-prefind-hit" | "np-generator-prefind-miss" => prefind(r, rule),
        "np-generator-preall-nil" | "np-generator-preall-step" => preall(r, rule),
        "np-generator-rectype" => rectype(r),
        "np-generator-recofscan-nil" | "np-generator-recofscan-miss" | "np-generator-recof" => {
            recof(r, rule)
        }
        "np-generator-rule" => gen_rule(r),
        "np-generator-ruleihs-nil" | "np-generator-ruleihs-ord" | "np-generator-ruleihs-rec" => {
            ruleihs(r, rule)
        }
        "np-generator-genstep-nil" | "np-generator-genstep-step" | "np-generator-gen" => {
            gen(r, rule)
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
const N_P: usize = 2;
const K: usize = 4;
const N_SLOTS: usize = 7;
const N_CLS: usize = 8;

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
        // `| _, [] => pure []`: `fvs.drop i` is empty, and so is `kinds.drop i` (the constructor's
        // `nF` kinds, `NpGenCtor`).
        let [_, _, _, len, _, _] = r.ea(fvs.clone());
        r.le(len, i.clone());
        let [gslot, n_f, gty_d, gty_n, gs] = fields(r, ["gslot", "n_f", "gty_d", "gty_n", "gs"]);
        r.need_fact(np_gen_ctor(
            &k,
            cls.clone(),
            j.clone(),
            gslot,
            n_f.clone(),
            gty_d,
            gty_n,
            gs,
        ));
        r.le(n_f, i.clone());
        r.give_fact(np_fields_of(&k, cls, j, s, fvs, i));
        return;
    }
    // `| i, f :: fs => do let w := f.fvarTypeD` (`.fvar _ ty => ty`: `f` is opened).
    let [f, fidx, w] = fields(r, ["f", "fidx", "w"]);
    r.need(Bus::Get, [fvs.clone(), i.clone(), f.clone()]);
    r.ex(f, FVAR, &[fidx, w.clone()]);
    let names = k[0].clone();
    if rule == "np-generator-fields-ord" {
        // `| false, [] => pure ClassField.ordinary`. `.ordinary` has no payload: `kt`, `ktele` only
        // match the header's one `NpKind` entry at `(c, j, i)`, and no rule reads them at code 0.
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
            arity.clone(),
            vtype.clone(),
            nparams,
            v_n_idx,
            all,
            ctors,
        ));
        r.need_fact(np_pi_all(vtype.clone(), pn, pds, pres.clone()));
        r.ex(pres, SORT, &[]);
        // The level list covers the declaration's universe parameters: Lean's `Level.subst` keeps a
        // parameter past the list as `param (num j)`, which the instantiation of the raw type cannot
        // express (raw `param j` is not `num j` when `L = 1`), so the circuit reads only lists that
        // cover them, as every honest certificate's do.
        let [_, _, _, n_lvls, _] = r.la(lvls.clone());
        r.le(arity, n_lvls);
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
            arity.clone(),
            vtype.clone(),
            v_np,
            v_nf,
            parent,
        ));
        // The level list covers the declaration's universe parameters: Lean's `Level.subst` keeps a
        // parameter past the list as `param (num j)`, which the instantiation of the raw type cannot
        // express (raw `param j` is not `num j` when `L = 1`), so the circuit reads only lists that
        // cover them, as every honest certificate's do.
        let [_, _, _, n_lvls, _] = r.la(lvls.clone());
        r.le(arity, n_lvls);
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

/// `pubCtorsWith`' `(M.ctors.zip ds).mapM fun q => pubCtorWith …`
/// (`NestedPublicWalkedGenerator.lean:40`) by `List.mapM`'s equations, on the constructors `j' ≥ j`
/// of class `c`.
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

/// The header arrays `NpHdrA(K, …)` of the row's block, read from the row's `hdra_*` fields.
fn hdr_a(r: &mut Rule<'_>) -> [E; 12] {
    let k = key(r);
    let f = fields(
        r,
        [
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
        ],
    );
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

/// Position of `elim` in [`hdr_a`].
const ELIM: usize = 8;

/// `g.slotVar s` (`GenRec.lean:113`): `v = .fvar idx (.sort .zero)`, by records.
fn slot_var(r: &mut Rule<'_>, v: E, idx: E, sz: E, z: E) {
    r.ex(v, FVAR, &[idx, sz.clone()]);
    r.ex(sz, SORT, std::slice::from_ref(&z));
    r.lev(z, ZERO, &[]);
}

/// `g.motVar c` (`GenRec.lean:116–117`): `g.slotVar ((ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD
/// 0)`, with `motiveSlot r c = ms[c]?` for `ms := (List.range r.slots.length).filter isMotive`
/// (`ClassRead.lean:70–73`): `NpMotPos(K, nSlots, {p}mp)` and `Get({p}mp, c) = bvar({p}s)`
/// (`docs/nested-public/contract.md` §1.14; `getD`'s default is not reached at a class `c < nCls`),
/// then the variable `{p}mv`; returns it.
fn mot_var(r: &mut Rule<'_>, p: &str, cls: E, h: &[E; 16]) -> E {
    let k = key(r);
    let [mp, me, s, mv, sz, z] =
        ["mp", "me", "s", "mv", "sz", "z"].map(|f| r.n(&format!("{p}{f}")));
    r.need_fact(np_mot_pos(&k, h[N_SLOTS].clone(), mp.clone()));
    r.need(Bus::Get, [mp, cls, me.clone()]);
    r.ex(me, BVAR, std::slice::from_ref(&s));
    slot_var(r, mv.clone(), h[N_P].clone() + s, sz, z);
    mv
}

/// `ClassGen.major g c d` (`GenRec.lean:120–124`).
fn major(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, d, member, ty, ifs, body, args, head, maj] = fields(
        r,
        [
            "c", "d", "member", "ty", "ifs", "body", "args", "head", "maj",
        ],
    );
    let [ind, lvls, ds, _, n_idx, _, former_ty] = cls_entry(r, cls.clone(), member);
    // `let ty ← instPisWith ci.ds (g.formerTys.getD c default)`.
    r.need_fact(np_inst_pis(ds.clone(), former_ty, ty.clone()));
    // `let (ifs, _) ← openPisAtFvars ci.nIdx ty d`.
    r.need_fact(np_open(ty, n_idx, d.clone(), ifs.clone(), body));
    // `pure (ifs, Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))`.
    r.need(Bus::Concat, [ds, ifs.clone(), args.clone()]);
    r.ex(head.clone(), CONST, &[ind, lvls]);
    r.need(Bus::Apps, [head, args, maj.clone()]);
    r.give_fact(np_major_at(&k, cls, d, ifs, maj));
}

/// `ClassGen.motiveTy g c d` (`GenRec.lean:127–129`).
fn motivety(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, d, ifs, maj, enil, lnil, doms, body, srt, out] = fields(
        r,
        [
            "c", "d", "ifs", "maj", "enil", "lnil", "doms", "body", "srt", "out",
        ],
    );
    let elim = hdr_a(r)[ELIM].clone();
    // `let (ifs, maj) ← g.major c d`.
    r.need_fact(np_major_at(
        &k,
        cls.clone(),
        d.clone(),
        ifs.clone(),
        maj.clone(),
    ));
    // `closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim))`.
    r.need_fact(np_map(
        c(9),
        c(0),
        c(0),
        c(0),
        enil,
        lnil,
        ifs,
        doms.clone(),
    ));
    r.ex(body.clone(), PI, &[maj, srt.clone()]);
    r.ex(srt, SORT, &[elim]);
    r.need_fact(np_close_t(doms, c(0), d.clone(), body, out.clone()));
    r.give_fact(np_motive_ty(&k, cls, d, out));
}

/// `ClassGen.ihParts g t tele w d` (`GenRec.lean:134–137`).
fn ihparts(r: &mut Rule<'_>) {
    let k = key(r);
    let [t, tele, w, d, xs, leaf, head, args, member, idx] = fields(
        r,
        [
            "t", "tele", "w", "d", "xs", "leaf", "head", "args", "member", "idx",
        ],
    );
    // `let (xs, leaf) ← openPisAtFvars tele w d`.
    r.need_fact(np_open(
        w.clone(),
        tele.clone(),
        d.clone(),
        xs.clone(),
        leaf.clone(),
    ));
    // `pure (xs, leaf.getAppArgs.drop (g.cls.getD t default).nPc)`.
    r.need(Bus::Spine, [leaf, head, args.clone()]);
    let [_, _, _, n_pc, _, _, _] = cls_entry(r, t.clone(), member);
    r.need_fact(np_drop_l(args, n_pc, idx.clone()));
    r.give_fact(np_ih_parts(&k, t, tele, w, d, xs, idx));
}

/// The generator entry `NpGenCtor(K, c, j, slot, nF, tyD, tyN, s)` read from the row's fields;
/// returns `[slot, nF, tyD, tyN, s]`.
fn gen_ctor(r: &mut Rule<'_>, cls: E, j: E) -> [E; 5] {
    let k = key(r);
    let f = fields(r, ["slot", "n_f", "ty_d", "ty_n", "s"]);
    let [slot, n_f, ty_d, ty_n, s] = f.clone();
    r.need_fact(np_gen_ctor(&k, cls, j, slot, n_f, ty_d, ty_n, s));
    f
}

/// `ClassGen.minorTy g c x d` (`GenRec.lean:143–159`) at `x = g.ctors[c][j]`, its IHs the
/// `NpMinorIhs` list over every field.
fn minorty(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, j, d, member] = fields(r, ["c", "j", "d", "member"]);
    let [_, lvls, ds, n_pc, _, _, _] = cls_entry(r, cls.clone(), member);
    let [slot, n_f, ty_d, ty_n, _] = gen_ctor(r, cls.clone(), j.clone());
    let [fvs, res, ws, rest, acc] = fields(r, ["fvs", "res", "ws", "rest", "acc"]);
    // `let (fvs, res) ← openPisAtFvars x.nF x.tyD d`.
    r.need_fact(np_open(
        ty_d,
        n_f.clone(),
        d.clone(),
        fvs.clone(),
        res.clone(),
    ));
    // `let ws ← targetPiDomsWith fvs x.tyN`.
    r.need_fact(np_pi_doms_with(fvs.clone(), ty_n, ws.clone(), rest));
    // `let ihs ← …` over the fields.
    r.need_fact(np_minor_ihs(
        &k,
        cls.clone(),
        j.clone(),
        d.clone(),
        fvs.clone(),
        ws,
        n_f,
        acc.clone(),
    ));
    // `let concl := Expr.mkAppN (g.motVar c) (res.getAppArgs.drop ci.nPc ++
    //   [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])`.
    let [rh, rargs, ridx, cargs, chead, capp, margs, concl] = fields(
        r,
        [
            "rh", "rargs", "ridx", "cargs", "chead", "capp", "margs", "concl",
        ],
    );
    r.need(Bus::Spine, [res, rh, rargs.clone()]);
    r.need_fact(np_drop_l(rargs, n_pc, ridx.clone()));
    r.need(Bus::Concat, [ds, fvs.clone(), cargs.clone()]);
    r.ex(chead.clone(), CONST, &[slot, lvls]);
    r.need(Bus::Apps, [chead, cargs, capp.clone()]);
    r.array(false, margs.clone(), ridx, capp);
    let h = hdr(r);
    let mv = mot_var(r, "m", cls.clone(), &h);
    r.need(Bus::Apps, [mv, margs, concl.clone()]);
    // `pure (closeTelescope (fvs.map g.binder ++ ihs) d concl)`.
    let [enil, lnil, fdoms, doms, out] = fields(r, ["enil", "lnil", "fdoms", "doms", "out"]);
    r.need_fact(np_map(
        c(9),
        c(0),
        c(0),
        c(0),
        enil,
        lnil,
        fvs,
        fdoms.clone(),
    ));
    r.need(Bus::Concat, [fdoms, acc, doms.clone()]);
    r.need_fact(np_close_t(doms, c(0), d.clone(), concl, out.clone()));
    r.give_fact(np_minor_ty(&k, cls, j, d, out));
}

/// `minorTy`'s IHs (`GenRec.lean:147–156`): `recs`, the recursive fields of `List.range x.nF` in
/// order, and per `recs[l]` the IH at depth `d + x.nF + l`, accumulated over the fields `< i`.
fn minorihs(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, j, d, fvs, ws, acc] = fields(r, ["c", "j", "d", "fvs", "ws", "acc"]);
    if rule == "np-generator-minorihs-nil" {
        let [snoc, ..] = r.ea(acc.clone());
        r.eq(snoc, c(0));
        r.give_fact(np_minor_ihs(&k, cls, j, d, fvs, ws, c(0), acc));
        return;
    }
    let i = r.n("i");
    r.need_fact(np_minor_ihs(
        &k,
        cls.clone(),
        j.clone(),
        d.clone(),
        fvs.clone(),
        ws.clone(),
        i.clone(),
        acc.clone(),
    ));
    let acc2 = if rule == "np-generator-minorihs-ord" {
        // `| .ordinary => none`. `.ordinary` has no payload: `kt`, `ktele` only match the header's
        // one `NpKind` entry at `(c, j, i)`, and no rule reads them at code 0.
        let [kt, ktele] = fields(r, ["kt", "ktele"]);
        r.need_fact(np_kind(
            &k,
            cls.clone(),
            j.clone(),
            i.clone(),
            c(0),
            kt,
            ktele,
        ));
        acc
    } else {
        // `| .recursive t tele => some (i, t, tele)`, then at `l = |acc|`:
        let [t, tele] = fields(r, ["t", "tele"]);
        r.need_fact(np_kind(
            &k,
            cls.clone(),
            j.clone(),
            i.clone(),
            c(1),
            t.clone(),
            tele.clone(),
        ));
        let [_, n_f, _, _, _] = gen_ctor(r, cls.clone(), j.clone());
        let [_, _, _, l, _, _] = r.ea(acc.clone());
        // `let e := d + x.nF + l; let (xs, idx) ← g.ihParts t tele (ws.getD i default) e`.
        let [w, f, xs, idx] = fields(r, ["w", "f", "xs", "idx"]);
        r.need(Bus::Get, [ws.clone(), i.clone(), w.clone()]);
        r.need(Bus::Get, [fvs.clone(), i.clone(), f.clone()]);
        let e = d.clone() + n_f + l;
        r.need_fact(np_ih_parts(
            &k,
            t.clone(),
            tele,
            w,
            e.clone(),
            xs.clone(),
            idx.clone(),
        ));
        // `pure (closeTelescope (xs.map g.binder) e
        //   (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])))`.
        let [enil, lnil, xdoms, fx, margs, body, ih, acc2] = fields(
            r,
            ["enil", "lnil", "xdoms", "fx", "margs", "body", "ih", "acc2"],
        );
        r.need_fact(np_map(
            c(9),
            c(0),
            c(0),
            c(0),
            enil,
            lnil,
            xs.clone(),
            xdoms.clone(),
        ));
        r.need(Bus::Apps, [f, xs, fx.clone()]);
        r.array(false, margs.clone(), idx, fx);
        let h = hdr(r);
        let mv = mot_var(r, "m", t, &h);
        r.need(Bus::Apps, [mv, margs, body.clone()]);
        r.need_fact(np_close_t(xdoms, c(0), e, body, ih.clone()));
        r.array(false, acc2.clone(), acc, ih);
        acc2
    };
    r.give_fact(np_minor_ihs(&k, cls, j, d, fvs, ws, i + c(1), acc2));
}

/// `ClassGen.prefixBinders`' `slotBs` (`GenRec.lean:163–172`): `(List.range g.slots.length).mapM`,
/// element-wise, entry `s` of `sb = pre.drop nP` (`NpGenHdr.pre`, `NpDropL`) at depth `d := g.nP +
/// s`; `gen` reads the `++` (`docs/nested-public/contract.md` §1.14).
fn pre(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [pre, pvars, sb, s, cls, sctor, out] =
        fields(r, ["pre", "pvars", "sb", "s", "cls", "sctor", "out"]);
    r.need_fact(np_gen_hdr(&k, pre.clone(), pvars));
    let n_p = hdr(r)[N_P].clone();
    r.need_fact(np_drop_l(pre, n_p.clone(), sb.clone()));
    let d = n_p + s.clone();
    if rule == "np-generator-pre-motive" {
        // `| .motive _ => let c := ((List.range s).filter fun s' => match g.slots.getD s' default
        // with | .motive _ => true | _ => false).length; g.motiveTy c d`: `NpMotPos(K, s, mp)`,
        // `c = |mp|`. The slot's own `cls` is not read.
        let mp = r.n("mp");
        slot_entry(r, "", s.clone(), c(1), cls, sctor);
        r.need_fact(np_mot_pos(&k, s.clone(), mp.clone()));
        let [_, _, _, motives, _, _] = r.ea(mp);
        r.need_fact(np_motive_ty(&k, motives, d, out.clone()));
    } else {
        // `| .minor c C _ => let x ← (g.ctors.getD c []).find? (·.cv.name == C);
        // g.minorTy c x d`.
        let x = r.n("x");
        slot_entry(r, "", s.clone(), c(0), cls.clone(), sctor.clone());
        r.need_fact(np_pre_find(&k, cls.clone(), sctor, c(0), x.clone()));
        r.need_fact(np_minor_ty(&k, cls, x, d, out.clone()));
    }
    r.need(Bus::Get, [sb, s.clone(), out]);
    r.give_fact(np_pre_ok(&k, s));
}

/// `(g.ctors.getD c []).find? (·.cv.name == C)` (`GenRec.lean:172`) by `List.find?`'s equations,
/// on the generator entries `j' ≥ j` of class `c`.
fn prefind(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, ctor, j, n_f, ty_d, ty_n, s] =
        fields(r, ["c", "ctor", "j", "n_f", "ty_d", "ty_n", "s"]);
    let x = if rule == "np-generator-prefind-hit" {
        // `find? p (a :: as) = match p a with | true => some a`.
        r.need_fact(np_gen_ctor(
            &k,
            cls.clone(),
            j.clone(),
            ctor.clone(),
            n_f,
            ty_d,
            ty_n,
            s,
        ));
        j.clone()
    } else {
        // `| false => find? p as`.
        let [slot, x] = fields(r, ["slot", "x"]);
        r.need_fact(np_gen_ctor(
            &k,
            cls.clone(),
            j.clone(),
            slot.clone(),
            n_f,
            ty_d,
            ty_n,
            s,
        ));
        differ(r, slot, ctor.clone());
        r.need_fact(np_pre_find(
            &k,
            cls.clone(),
            ctor.clone(),
            j.clone() + c(1),
            x.clone(),
        ));
        x
    };
    r.give_fact(np_pre_find(&k, cls, ctor, j, x));
}

/// `NpPreOk` for every entry `< i` of `NpGenHdr.pre`.
fn preall(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    if rule == "np-generator-preall-nil" {
        r.give_fact(np_pre_all(&k, c(0)));
        return;
    }
    let i = r.n("i");
    r.need_fact(np_pre_all(&k, i.clone()));
    r.need_fact(np_pre_ok(&k, i.clone()));
    r.give_fact(np_pre_all(&k, i + c(1)));
}

/// The generator header `NpGenHdr(K, pre, pvars)` read from the row's fields `pre` and `{p}pvars`;
/// returns `pre` and `rP = pre.length`.
fn gen_hdr(r: &mut Rule<'_>, p: &str) -> (E, E) {
    let k = key(r);
    let pre = r.n("pre");
    let pvars = r.n(&format!("{p}pvars"));
    r.need_fact(np_gen_hdr(&k, pre.clone(), pvars));
    let [_, _, _, r_p, _, _] = r.ea(pre.clone());
    (pre, r_p)
}

/// `classGenRecTy g c` (`GenRec.lean:177–183`).
fn rectype(r: &mut Rule<'_>) {
    let k = key(r);
    let cls = r.n("c");
    // `let pre := g.pre; let rP := pre.length`.
    let (pre, r_p) = gen_hdr(r, "");
    // `let (ifs, maj) ← g.major c rP`.
    let [ifs, maj, t] = fields(r, ["ifs", "maj", "t"]);
    r.need_fact(np_major_at(
        &k,
        cls.clone(),
        r_p.clone(),
        ifs.clone(),
        maj.clone(),
    ));
    // `let t : Expr := .fvar (rP + ifs.length) maj`.
    let [_, _, _, n_ifs, _, _] = r.ea(ifs.clone());
    r.ex(t.clone(), FVAR, &[r_p + n_ifs, maj.clone()]);
    // `pure (closeTelescope (pre ++ ifs.map g.binder ++ [maj]) 0
    //   (Expr.mkAppN (g.motVar c) (ifs ++ [t])))`.
    let [enil, lnil, idoms, pdoms, doms, margs, body, out] = fields(
        r,
        [
            "enil", "lnil", "idoms", "pdoms", "doms", "margs", "body", "out",
        ],
    );
    r.need_fact(np_map(
        c(9),
        c(0),
        c(0),
        c(0),
        enil,
        lnil,
        ifs.clone(),
        idoms.clone(),
    ));
    r.need(Bus::Concat, [pre, idoms, pdoms.clone()]);
    r.array(false, doms.clone(), pdoms, maj);
    r.array(false, margs.clone(), ifs, t);
    let h = hdr(r);
    let mv = mot_var(r, "m", cls.clone(), &h);
    r.need(Bus::Apps, [mv, margs, body.clone()]);
    r.need_fact(np_close_t(doms, c(0), c(0), body, out.clone()));
    r.give_fact(np_gen_rec_ty(&k, cls, out));
}

/// The recursor entry `NpRecE(K, r, slot, nIdx, tgt, nRules, type, cls, gty)` read from the row's
/// fields, with `cls` given; returns `slot`.
fn rec_entry(r: &mut Rule<'_>, rec: E, cls: E) -> E {
    let k = key(r);
    let [slot, n_idx, tgt, n_rules, rty, gty] =
        fields(r, ["slot", "n_idx", "tgt", "n_rules", "rty", "gty"]);
    r.need_fact(np_rec_e(
        &k,
        rec,
        slot.clone(),
        n_idx,
        tgt,
        n_rules,
        rty,
        cls,
        gty,
    ));
    slot
}

/// `classRecOf recCls cvGs t` (`GenRec.lean:539–541`): `(List.range cvGs.length).find? fun r =>
/// recCls.getD r 0 == t`, the range walked element by element in index order
/// (`docs/nested-public/contract.md` §0): `NpRecOfScan(K, t, r)` is "the predicate is false at
/// every `r' < r`", and `recof` is the first `r` where it is true, mapped to `(cvGs.getD r
/// default).name`.
fn recof(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let t = r.n("t");
    if rule == "np-generator-recofscan-nil" {
        // The walk's start at the head of `List.range cvGs.length` (nothing visited), not `find?`'s
        // `[]` equation: that one gives `none` and has no rule, as no reader needs it
        // (`docs/nested-public/contract.md` §1.14): the element-wise reading's empty-prefix base
        // (`docs/nested-public/contract.md` §0, "Core list combinators").
        r.give_fact(np_rec_of_scan(&k, t, c(0)));
        return;
    }
    let rec = r.n("r");
    r.need_fact(np_rec_of_scan(&k, t.clone(), rec.clone()));
    if rule == "np-generator-recofscan-miss" {
        // `find? p (a :: as) = match p a with | false => find? p as`: `recCls.getD r 0 ≠ t`.
        let cls = r.n("cls");
        rec_entry(r, rec.clone(), cls.clone());
        differ(r, cls, t.clone());
        r.give_fact(np_rec_of_scan(&k, t, rec + c(1)));
        return;
    }
    // `| true => some a`, then `.map fun r => (cvGs.getD r default).name`.
    let slot = rec_entry(r, rec, t.clone());
    r.give_fact(np_rec_of(&k, t, slot));
}

/// `classGenRule g recOf rlvls c x` (`GenRec.lean:189–208`) at `x = g.ctors[c][j]`, its IHs the
/// `NpRuleIhs` list over every field.
fn gen_rule(r: &mut Rule<'_>) {
    let k = key(r);
    let [cls, j, rlvls] = fields(r, ["c", "j", "rlvls"]);
    let [slot, n_f, ty_d, ty_n, _] = gen_ctor(r, cls.clone(), j.clone());
    // `let pre := g.pre; let rP := pre.length`.
    let (pre, r_p) = gen_hdr(r, "");
    // `pvars` stands for `(List.range rP).map fun i => if i < g.nP then g.params.getD i default
    // else g.slotVar (i - g.nP)` (`GenRec.lean:197–198`), a `List.range` list the header checks
    // element by element, read from `NpGenHdr` (`docs/nested-public/contract.md` §1.6).
    let pvars = r.n("pvars");
    // `let (s, _) ← (List.range g.slots.length).zip g.slots |>.find? fun (_, sl) => match sl with
    //   | .minor c' C _ => c' == c && C == x.cv.name | _ => false`: no slot below `rs` is a hit
    // (`NpMinorScan` with no hit) and slot `rs` is. This `find?` tests the same expression as
    // `classMinorSlot`'s filter (`GenRec.lean:221–224`) over the same slots in index order, so
    // `NpMinorScan`'s steps below `rs` with `hits = 0` are its false arms
    // (`docs/nested-public/contract.md` §1.14).
    let rs = r.n("rs");
    r.need_fact(np_minor_scan(
        &k,
        cls.clone(),
        slot.clone(),
        rs.clone(),
        c(0),
        c(0),
    ));
    slot_entry(r, "", rs.clone(), c(0), cls.clone(), slot);
    // `let (fvs, _) ← openPisAtFvars x.nF x.tyD rP`.
    let [fvs, obody, ws, rest, acc] = fields(r, ["fvs", "obody", "ws", "rest", "acc"]);
    r.need_fact(np_open(ty_d, n_f.clone(), r_p, fvs.clone(), obody));
    // `let ws ← targetPiDomsWith fvs x.tyN`.
    r.need_fact(np_pi_doms_with(fvs.clone(), ty_n, ws.clone(), rest));
    // `let pvars := …; let ihs ← (List.range x.nF).filterMapM …`.
    r.need_fact(np_rule_ihs(
        &k,
        cls.clone(),
        j.clone(),
        rlvls.clone(),
        fvs.clone(),
        ws,
        pvars,
        n_f,
        acc.clone(),
    ));
    // `pure (closeLams (pre ++ fvs.map g.binder) 0 (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)))`.
    let [enil, lnil, fdoms, doms, sv, sz, z, args, body, out] = fields(
        r,
        [
            "enil", "lnil", "fdoms", "doms", "sv", "sz", "z", "args", "body", "out",
        ],
    );
    r.need_fact(np_map(
        c(9),
        c(0),
        c(0),
        c(0),
        enil,
        lnil,
        fvs.clone(),
        fdoms.clone(),
    ));
    r.need(Bus::Concat, [pre, fdoms, doms.clone()]);
    let n_p = hdr(r)[N_P].clone();
    slot_var(r, sv.clone(), n_p + rs, sz, z);
    r.need(Bus::Concat, [fvs, acc, args.clone()]);
    r.need(Bus::Apps, [sv, args, body.clone()]);
    r.need_fact(np_close_l(doms, c(0), c(0), body, out.clone()));
    r.give_fact(np_gen_rule(&k, cls, j, rlvls, out));
}

/// `classGenRule`'s IHs (`GenRec.lean:199–207`): `(List.range x.nF).filterMapM` element by element
/// in index order, accumulated over the fields `< i`.
fn ruleihs(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [cls, j, rlvls, fvs, ws, pvars, acc] =
        fields(r, ["c", "j", "rlvls", "fvs", "ws", "pvars", "acc"]);
    if rule == "np-generator-ruleihs-nil" {
        // `filterMapM f [] = pure []`.
        let [snoc, ..] = r.ea(acc.clone());
        r.eq(snoc, c(0));
        r.give_fact(np_rule_ihs(&k, cls, j, rlvls, fvs, ws, pvars, c(0), acc));
        return;
    }
    let i = r.n("i");
    r.need_fact(np_rule_ihs(
        &k,
        cls.clone(),
        j.clone(),
        rlvls.clone(),
        fvs.clone(),
        ws.clone(),
        pvars.clone(),
        i.clone(),
        acc.clone(),
    ));
    let acc2 = if rule == "np-generator-ruleihs-ord" {
        // `| .ordinary => some none`. `.ordinary` has no payload: `kt`, `ktele` only match the
        // header's one `NpKind` entry at `(c, j, i)`, and no rule reads them at code 0.
        let [kt, ktele] = fields(r, ["kt", "ktele"]);
        r.need_fact(np_kind(
            &k,
            cls.clone(),
            j.clone(),
            i.clone(),
            c(0),
            kt,
            ktele,
        ));
        acc
    } else {
        // `| .recursive t tele => do`
        let [t, tele] = fields(r, ["t", "tele"]);
        r.need_fact(np_kind(
            &k,
            cls.clone(),
            j.clone(),
            i.clone(),
            c(1),
            t.clone(),
            tele.clone(),
        ));
        let [_, n_f, _, _, _] = gen_ctor(r, cls.clone(), j.clone());
        let (_, r_p) = gen_hdr(r, "h");
        // `let f := fvs.getD i default`.
        let [w, f, xs, idx, rslot] = fields(r, ["w", "f", "xs", "idx", "rslot"]);
        r.need(Bus::Get, [fvs.clone(), i.clone(), f.clone()]);
        // `let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)`.
        r.need(Bus::Get, [ws.clone(), i.clone(), w.clone()]);
        let e = r_p + n_f;
        r.need_fact(np_ih_parts(
            &k,
            t.clone(),
            tele,
            w,
            e.clone(),
            xs.clone(),
            idx.clone(),
        ));
        // `let r ← recOf t`.
        r.need_fact(np_rec_of(&k, t, rslot.clone()));
        // `pure (some (closeLams (xs.map g.binder) (rP + x.nF)
        //   (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))))`.
        let [enil, lnil, xdoms, fx, pargs, cargs, head, body, ih, acc2] = fields(
            r,
            [
                "enil", "lnil", "xdoms", "fx", "pargs", "cargs", "head", "body", "ih", "acc2",
            ],
        );
        r.need_fact(np_map(
            c(9),
            c(0),
            c(0),
            c(0),
            enil,
            lnil,
            xs.clone(),
            xdoms.clone(),
        ));
        r.need(Bus::Apps, [f, xs, fx.clone()]);
        r.need(Bus::Concat, [pvars.clone(), idx, pargs.clone()]);
        r.array(false, cargs.clone(), pargs, fx);
        r.ex(head.clone(), CONST, &[rslot, rlvls.clone()]);
        r.need(Bus::Apps, [head, cargs, body.clone()]);
        r.need_fact(np_close_l(xdoms, c(0), e, body, ih.clone()));
        r.array(false, acc2.clone(), acc, ih);
        acc2
    };
    r.give_fact(np_rule_ihs(
        &k,
        cls,
        j,
        rlvls,
        fvs,
        ws,
        pvars,
        i + c(1),
        acc2,
    ));
}

/// `pubGenWithData` (`NestedPublicWalkedGenerator.lean:45–53`, C28 with C31–C34): `genstep` walks
/// the classes as a suffix, `Ms.drop c` (`docs/nested-public/contract.md` §1.14: `Ms.mapM
/// (pubFormerTy fe p)` by `List.mapM`'s equations, with `pubCtorsWith`' `(List.range
/// Ms.length).mapM` at the same class); `gen` reads it at 0 with `pubMajors` (`NpClasses`) and the
/// prefix (`NpPreAll`).
fn gen(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    match rule {
        "np-generator-genstep-nil" => {
            // `mapM f [] = pure []`, at `Ms.drop nCls`.
            let n_cls = hdr(r)[N_CLS].clone();
            r.give_fact(np_gen_step(&k, n_cls));
        }
        "np-generator-genstep-step" => {
            // `mapM f (M :: Ms)` at class `c`: its former type (`pubFormerTy`) and, element-wise,
            // `pubCtorsWith`' entry `c` (`NpCtorGenAll` from 0); then the classes from `c + 1`.
            let cls = r.n("c");
            r.need_fact(np_ctor_gen_all(&k, cls.clone(), c(0)));
            r.need_fact(np_former_ty(&k, cls.clone()));
            r.need_fact(np_gen_step(&k, cls.clone() + c(1)));
            r.give_fact(np_gen_step(&k, cls));
        }
        _ => {
            // `let Ms ← pubMajors fe p params rd; let ctors ← pubCtorsWith p rd Ms data;
            // let formerTys ← Ms.mapM (pubFormerTy fe p); …; let pre ← g0.prefixBinders`.
            // `NpClasses` gives `pubMajors fe p params rd = some Ms` (`NestedPublicGenerator.lean:
            // 63–67`) by `rd.classes.mapM`'s own equations (the `classes` family's suffix chain,
            // `docs/nested-public/contract.md` §1.14).
            let h = hdr(r);
            r.need_fact(np_classes(&k));
            r.need_fact(np_gen_step(&k, c(0)));
            // `pure (g.params.map g.binder ++ slotBs)` (`GenRec.lean:172`): `pmap`, then `sb`
            // named by `pre.drop nP`, with `|sb| = nSlots` and every entry checked (`NpPreAll`).
            let (pre, _) = gen_hdr(r, "");
            let [enil, lnil, pmap, sb] = fields(r, ["enil", "lnil", "pmap", "sb"]);
            let params = hdr_a(r)[0].clone();
            r.need_fact(np_map(
                c(9),
                c(0),
                c(0),
                c(0),
                enil,
                lnil,
                params,
                pmap.clone(),
            ));
            r.need_fact(np_drop_l(pre.clone(), h[N_P].clone(), sb.clone()));
            let [_, _, _, n_sb, _, _] = r.ea(sb.clone());
            r.eq(n_sb, h[N_SLOTS].clone());
            r.need(Bus::Concat, [pmap, sb, pre]);
            r.need_fact(np_pre_all(&k, h[N_SLOTS].clone()));
            r.give_fact(np_gen(&k));
        }
    }
}
