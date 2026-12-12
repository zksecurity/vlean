//! The `recursor` rules of the nested public certificate (`docs/nested-public/recursor.md`): the
//! stream recursors against the generated family, one rule per conjunct group of
//! `NestedPublicRelaxedCertificate.lean:261–302` and per case of the con-leche functions they
//! read (`docs/nested-public/contract.md` §1.15).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        _ if rule.starts_with("np-recursor-rec-") => rec(r, rule),
        "np-recursor-shape-nil" => shape_nil(r),
        "np-recursor-shape-step" => shape_step(r),
        "np-recursor-keys-nil" => keys_nil(r),
        "np-recursor-keys-step" => keys_step(r),
        "np-recursor-nested-plain" => nested_plain(r),
        "np-recursor-nested-aux" => nested_aux(r),
        "np-recursor-recty" => recty(r),
        "np-recursor-rectydom-nil" => rectydom_nil(r),
        "np-recursor-rectydom-step" => rectydom_step(r),
        "np-recursor-rule-eq" => rule_ok(r, true),
        "np-recursor-rule-at" => rule_ok(r, false),
        "np-recursor-resall-nil" => resall_nil(r),
        "np-recursor-resall-step" => resall_step(r),
        "np-recursor-agree" => agree(r),
        "np-recursor-recsstep-nil" => recsstep_nil(r),
        "np-recursor-recsstep-rule" => recsstep_rule(r),
        "np-recursor-recsstep-next" => recsstep_next(r),
        "np-recursor-done" => done(r),
        _ => unreachable!("{rule} has no recursor implementation"),
    }
}

/// The bundle codes of `docs/nested-public/contract.md` §0 (`b`) and the view level of `ctorView`
/// (`view(b)`).
pub(super) const CTOR_REC: u32 = 3;
pub(super) const STREAM: u32 = 4;
pub(super) const CTOR_VIEW: u32 = 2;

/// The certificate key `(block, first)` of the row.
pub(super) fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The scalar header `NpHdr`, read from the row's `h_*` fields.
pub(super) struct Hdr {
    pub nu: E,
    pub n_p: E,
    pub large: E,
    pub k: E,
    pub n_recs: E,
    pub n_slots: E,
    pub n_cls: E,
    pub rec_prefix: E,
    pub is_prop: E,
}

pub(super) fn hdr(r: &mut Rule<'_>, key: &Key) -> Hdr {
    let [q, nu, n_p, large, k, n_recs, n_aux, n_slots, n_cls, n_minors, n_rules_tot, n_tbls, rec_prefix, sort, is_prop, recursive] =
        [
            "q",
            "nu",
            "n_p",
            "large",
            "k",
            "n_recs",
            "n_aux",
            "n_slots",
            "n_cls",
            "n_minors",
            "n_rules_tot",
            "n_tbls",
            "rec_prefix",
            "sort",
            "is_prop",
            "recursive",
        ]
        .map(|name| r.n(&format!("h_{name}")));
    r.need_fact(np_hdr(
        key,
        q,
        nu.clone(),
        n_p.clone(),
        large.clone(),
        k.clone(),
        n_recs.clone(),
        n_aux,
        n_slots.clone(),
        n_cls.clone(),
        n_minors,
        n_rules_tot,
        n_tbls,
        rec_prefix.clone(),
        sort,
        is_prop.clone(),
        recursive,
    ));
    Hdr {
        nu,
        n_p,
        large,
        k,
        n_recs,
        n_slots,
        n_cls,
        rec_prefix,
        is_prop,
    }
}

/// The array header `NpHdrA`, read from the row's `a_*` fields; returns `recLv`.
pub(super) fn hdr_a(r: &mut Rule<'_>, key: &Key) -> E {
    let [params, holes, t_holes, phs, chs, id_lv, sh_lv, rec_lv, elim, names, recs, apps] = [
        "params",
        "holes",
        "t_holes",
        "phs",
        "chs",
        "id_lv",
        "sh_lv",
        "rec_lv",
        "elim",
        "names",
        "recs",
        "member_apps",
    ]
    .map(|name| r.n(&format!("a_{name}")));
    r.need_fact(np_hdr_a(
        key,
        params,
        holes,
        t_holes,
        phs,
        chs,
        id_lv,
        sh_lv,
        rec_lv.clone(),
        elim,
        names,
        recs,
        apps,
    ));
    rec_lv
}

/// The recursor entry `NpRecE(K, r, …)` (`sh.recs[r]` with `recCls[r]`, `gtys[r]`), read from
/// the row's unprefixed fields.
pub(super) struct RecE {
    pub n_idx: E,
    pub tgt: E,
    pub n_rules: E,
    pub ty: E,
    pub cls: E,
    pub gty: E,
}

pub(super) fn rec_e(r: &mut Rule<'_>, key: &Key, rr: E) -> RecE {
    let [slot, n_idx, tgt, n_rules, ty, cls, gty] =
        ["slot", "n_idx", "tgt", "n_rules", "ty", "cls", "gty"].map(|name| r.n(name));
    r.need_fact(np_rec_e(
        key,
        rr,
        slot,
        n_idx.clone(),
        tgt.clone(),
        n_rules.clone(),
        ty.clone(),
        cls.clone(),
        gty.clone(),
    ));
    RecE {
        n_idx,
        tgt,
        n_rules,
        ty,
        cls,
        gty,
    }
}

/// The class `NpCls(K, c, …)` (`w.classes[c]`), read from the row's `c_*` fields.
pub(super) struct Cls {
    pub lvls: E,
    pub ds: E,
    pub n_idx: E,
    pub member: E,
    pub n_ctors: E,
}

pub(super) fn cls(r: &mut Rule<'_>, key: &Key, class: E) -> Cls {
    let [ind, lvls, ds, n_pc, n_idx, member, n_ctors, former_ty] = [
        "ind",
        "lvls",
        "ds",
        "n_pc",
        "n_idx",
        "member",
        "n_ctors",
        "former_ty",
    ]
    .map(|name| r.n(&format!("c_{name}")));
    r.need_fact(np_cls(
        key,
        class,
        ind,
        lvls.clone(),
        ds.clone(),
        n_pc,
        n_idx.clone(),
        member.clone(),
        n_ctors.clone(),
        former_ty,
    ));
    Cls {
        lvls,
        ds,
        n_idx,
        member,
        n_ctors,
    }
}

/// The rule entry `NpRuleE(K, r, j, ctor, nf, rhs, gen)` (`rc.rules[j]` with `gens[r][j]`).
pub(super) fn rule_e(r: &mut Rule<'_>, key: &Key, rr: E, j: E) -> [E; 4] {
    let fields = ["ctor", "nf", "rhs", "gen"].map(|name| r.n(name));
    let [ctor, nf, rhs, gen] = fields.clone();
    r.need_fact(np_rule_e(key, rr, j, ctor, nf, rhs, gen));
    fields
}

/// `e.looseBVarsBounded 0 = true ∧ e.hasFvar = false ∧ e.allLevelParamsDefined (recursorFormals) =
/// true`, each read from its relation (`docs/nested-public/contract.md` §0, "Attribute premises";
/// `recursorFormals` is the positional range `[0, nu + L)`).
fn closed(r: &mut Rule<'_>, e: E, h: &Hdr) {
    r.need_fact(np_lbb(e.clone(), c(0)));
    r.need_fact(np_no_fv(e.clone()));
    r.need_fact(np_lp_in(e, c(0), h.nu.clone() + h.large.clone()));
}

/// `x ≠ 0` on a valid row.
fn nonzero(r: &mut Rule<'_>, x: E) {
    let zero = r.s.is_zero(&r.g, x);
    r.eq(zero, c(0));
}

/// The case of `recKExpected` and the C44 disjunct (`true` for `-eq`) a `rec-*` rule names.
fn rec_case(rule: &str) -> (&str, bool) {
    let (case, eq) = if let Some(case) = rule.strip_suffix("-eq") {
        (case, true)
    } else if let Some(case) = rule.strip_suffix("-at") {
        (case, false)
    } else {
        unreachable!("{rule} is not a recursor rule")
    };
    match case {
        "np-recursor-rec-outside"
        | "np-recursor-rec-many"
        | "np-recursor-rec-k"
        | "np-recursor-rec-prop"
        | "np-recursor-rec-fields" => (case, eq),
        _ => unreachable!("{rule} is not a recursor rule"),
    }
}

/// One stream recursor `rc = sh.recs[r]`, `c = recCls[r]`, `t = gtys[r]`:
/// `streamTyped` (C37), `generatedTypes` (C38), `recursorK` (C40), `ruleShapes` (C41),
/// `majorsFire` (C42) and `streamTypes` (C44) of `NestedPublicRelaxedCertificate.lean:261–298`.
/// `rc.rP = recPrefix` and `rc.mI = recPrefix + nIdx` (`shape`, `NestedPublicLayout.lean`).
/// One rule per case of C38a's `Option.getD` and C40's `recKExpected sh M = false`
/// (`RecCheck.lean:463–466`; `rc.isK = false` by `shape`), `docs/nested-public/contract.md` §1.15:
/// * `rec-outside`: `member = none`, so `getD` is `| none, d => d` (`tgt = k`) and
///   `recKExpected` is `| _, _ => false`;
/// * the others: `member = some t`, so `getD` is `| some t, _ => t` (`tgt = t`), and
///   * `rec-many`: `M.ctors` is not `[c]`, `| _, _ => false`;
///   * `| some _, [c] => p.k == 1 && p.isProp && c.2 == 0` false at its first `&&` arm
///     (`rec-k`, `k ≠ 1`), its second (`rec-prop`, `isProp = false`) or its third
///     (`rec-fields`, `c.2 ≠ 0`, `c = NpClsCtor(c, 0)`).
///
/// C44 (`rc.cvR.type = t ∨ RecTypeAt …`) gives each case two rules, one per disjunct
/// (`docs/nested-public/contract.md` §0: disjuncts with different reads split): `-eq` (the ids
/// equal) and `-at` (`NpRecTy`, read whatever the ids).
fn rec(r: &mut Rule<'_>, rule: &str) {
    let (rule, eq) = rec_case(rule);
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let m = cls(r, &key, e.cls.clone());
    // `cls < nCls`: `w.classes.getD c` reads an entry (its `default` cannot arise).
    r.lt(e.cls.clone(), h.n_cls.clone());
    // C37: `∃ u, InferAt ctorRec 0 rc.cvR.type (.sort u)`.
    let [inf_h, inf_ty, g_h, g_ty] = ["inf_h", "inf_ty", "g_h", "g_ty"].map(|name| r.n(name));
    r.ex(inf_ty.clone(), SORT, &[]);
    r.need_fact(np_infer(
        &key,
        c(CTOR_REC),
        inf_h,
        c(0),
        e.ty.clone(),
        inf_ty,
    ));
    // C38a and C40, by case (`member` is 0 for none, else `t + 1`).
    if rule == "np-recursor-rec-outside" {
        r.eq(m.member.clone(), c(0));
        r.eq(e.tgt.clone(), h.k.clone());
    } else {
        nonzero(r, m.member.clone());
        r.eq(e.tgt.clone(), m.member.clone() - c(1));
        match rule {
            "np-recursor-rec-many" => nonzero(r, m.n_ctors.clone() - c(1)),
            "np-recursor-rec-k" => {
                r.eq(m.n_ctors.clone(), c(1));
                nonzero(r, h.k.clone() - c(1));
            }
            "np-recursor-rec-prop" => {
                r.eq(m.n_ctors.clone(), c(1));
                r.eq(h.k.clone(), c(1));
                r.eq(h.is_prop.clone(), c(0));
            }
            "np-recursor-rec-fields" => {
                r.eq(m.n_ctors.clone(), c(1));
                r.eq(h.k.clone(), c(1));
                r.eq(h.is_prop.clone(), c(1));
                let [k0_slot, k0_nf] = ["k0_slot", "k0_nf"].map(|name| r.n(name));
                r.need_fact(np_cls_ctor(
                    &key,
                    e.cls.clone(),
                    c(0),
                    k0_slot,
                    k0_nf.clone(),
                ));
                nonzero(r, k0_nf);
            }
            _ => unreachable!("{rule} is not a recursor case"),
        }
    }
    // C38b: `rc.rP = w.gen.nP + |w.gen.slots|`.
    r.eq(h.rec_prefix.clone(), h.n_p.clone() + h.n_slots.clone());
    // C38c: `rc.mI = rc.rP + (w.gen.cls[c]).nIdx`.
    r.eq(
        h.rec_prefix.clone() + e.n_idx.clone(),
        h.rec_prefix.clone() + m.n_idx.clone(),
    );
    // C38d: `classGenRecTy w.gen c = some t`.
    r.need_fact(np_gen_rec_ty(&key, e.cls.clone(), e.gty.clone()));
    // C38e–g: `t.looseBVarsBounded 0`, `t.hasFvar = false`,
    // `t.allLevelParamsDefined rc.cvR.levelParams`.
    closed(r, e.gty.clone(), &h);
    // C38h: `∃ u, InferAt ctorRec 0 t (.sort u)`.
    r.ex(g_ty.clone(), SORT, &[]);
    r.need_fact(np_infer(&key, c(CTOR_REC), g_h, c(0), e.gty.clone(), g_ty));
    // C38i: `CompareAt ctorRec 0 rc.cvR.type t`.
    r.need_fact(np_cmp_at(
        &key,
        c(CTOR_REC),
        c(0),
        e.ty.clone(),
        e.gty.clone(),
    ));
    // C41: `rc.rules.map (ctor, nfields) = M.ctors.map (name, nF)`: equal lengths (which is
    // also C39a, `|w.gen.ctors[c]| = |gens|`, since `gens[r]` is carried rule by rule) and the
    // prefix `NpShape` over every rule.
    r.eq(e.n_rules.clone(), m.n_ctors.clone());
    r.need_fact(np_shape(&key, rr.clone(), e.n_rules.clone()));
    // C42: `streamNestedOk rc.cvR.type rc.mI rc.rP (generatedFire M rc.rP) = true`.
    r.need_fact(np_nested_ok(&key, rr.clone()));
    // C44: `rc.cvR.type = t` (`-eq`) or `RecTypeAt … rc.cvR.type t` (`-at`).
    if eq {
        r.eq(e.ty.clone(), e.gty.clone());
    } else {
        r.need_fact(np_rec_ty(&key, rr.clone()));
    }
    r.give_fact(np_rec_ok(&key, rr));
}

/// `ruleShapes` (C41) prefix over no rule.
fn shape_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    r.give_fact(np_shape(&key, rr, c(0)));
}

/// `ruleShapes` (C41), rule `j`: `(rc.rules[j].ctor, rc.rules[j].nfields) = (M.ctors[j].1.name,
/// M.ctors[j].2)`, slots compared by value.
fn shape_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    let [ctor, nf, _, _] = rule_e(r, &key, rr.clone(), j.clone());
    let e = rec_e(r, &key, rr.clone());
    r.need_fact(np_shape(&key, rr.clone(), j.clone()));
    r.need_fact(np_cls_ctor(&key, e.cls, j.clone(), ctor, nf));
    r.give_fact(np_shape(&key, rr, j + c(1)));
}

/// `ruleKeys` (C13, `NestedPublicRelaxedCertificate.lean:207`), rule `j` against no earlier rule.
fn keys_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    r.give_fact(np_keys(&key, rr, j, c(0)));
}

/// `ruleKeys` (C13): rule `j`'s constructor slot differs from rule `j2`'s (slots by value).
fn keys_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j, j2] = ["r", "j", "j2"].map(|name| r.n(name));
    let [ctor, ..] = rule_e(r, &key, rr.clone(), j.clone());
    let [ctor2, nf2, rhs2, gen2] = ["ctor2", "nf2", "rhs2", "gen2"].map(|name| r.n(name));
    r.need_fact(np_rule_e(
        &key,
        rr.clone(),
        j2.clone(),
        ctor2.clone(),
        nf2,
        rhs2,
        gen2,
    ));
    r.need_fact(np_keys(&key, rr.clone(), j.clone(), j2.clone()));
    nonzero(r, ctor - ctor2);
    r.give_fact(np_keys(&key, rr, j, j2 + c(1)));
}

/// `generatedFire M rP` at `| some _ => .plain` (`StreamRecs.lean:135`), then
/// `streamNestedOk ty mI rP .plain = true` (`| .plain => true`, `StreamRecs.lean:119`).
fn nested_plain(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let m = cls(r, &key, e.cls);
    nonzero(r, m.member);
    r.give_fact(np_nested_ok(&key, rr));
}

/// `generatedFire M rP` at `| none => auxRuleFire M rP = .nested M.lvls (M.ds.map
/// (abstractPrefix rP 0))`, then `streamNestedOk ty mI rP (.nested lvls pins)`
/// (`StreamRecs.lean:119–131`): `ty.stripPis mI = some (_, .forallE dom _)`,
/// `dom.getAppFn = .const _ us` with `us == lvls`, and `dom.getAppArgs == pins.map
/// (liftLooseBVars (mI - rP) 0) ++ (List.range (mI - rP)).map (fun i => bvar (mI - rP - 1 - i))`.
fn nested_aux(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let m = cls(r, &key, e.cls);
    r.eq(m.member, c(0));
    let [pins, lifted, bv, pre, body, dom, head, args] =
        ["pins", "lifted", "bv", "pre", "body", "dom", "head", "args"].map(|name| r.n(name));
    let rp = h.rec_prefix.clone();
    let mi = h.rec_prefix + e.n_idx;
    r.need_fact(np_map(
        c(6),
        rp.clone(),
        c(0),
        c(0),
        r.n("ea"),
        r.n("la"),
        m.ds,
        pins.clone(),
    ));
    r.need_fact(np_strip(e.ty, mi.clone(), pre, body.clone()));
    r.ex(body, PI, std::slice::from_ref(&dom));
    r.need(Bus::Spine, [dom, head.clone(), args.clone()]);
    let [_, us, _] = r.ex(head, CONST, &[]).fields;
    r.eq(us, m.lvls);
    let n = mi - rp;
    r.need_fact(np_map(
        c(2),
        n.clone(),
        c(0),
        c(0),
        r.n("ea"),
        r.n("la"),
        pins,
        lifted.clone(),
    ));
    let [_, _, _, len, _, _] = r.ea(bv.clone());
    r.eq(len, n.clone());
    r.need_fact(np_bvar_seq(bv.clone(), n));
    r.need(Bus::Concat, [lifted, bv, args]);
    r.give_fact(np_nested_ok(&key, rr));
}

/// `RecTypeAt source streamBundle rc.cvR.levelParams (rc.mI + 1) rc.cvR.type t`
/// (`NestedPublicRelaxedCertificate.lean:145–157`): `closed`, `typed`, and `opened` with the
/// domains by `NpRecTyDom` and the residues compared at depth `n`.
fn recty(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let [inf_h, inf_ty, sfvs, srest, gfvs, grest, st_h] =
        ["inf_h", "inf_ty", "sfvs", "srest", "gfvs", "grest", "st_h"].map(|name| r.n(name));
    // closed: `s.looseBVarsBounded 0 ∧ s.hasFvar = false ∧ g.hasFvar = false ∧
    // s.allLevelParamsDefined lps`.
    closed(r, e.ty.clone(), &h);
    r.need_fact(np_no_fv(e.gty.clone()));
    // typed: `∃ u, b.infer source 0 s (.sort u)`.
    r.ex(inf_ty.clone(), SORT, &[]);
    r.need_fact(np_infer(&key, c(STREAM), inf_h, c(0), e.ty.clone(), inf_ty));
    // opened, with `n = rc.mI + 1`.
    let n = h.rec_prefix + e.n_idx + c(1);
    r.need_fact(np_open(e.ty, n.clone(), c(0), sfvs, srest.clone()));
    r.need_fact(np_open(e.gty, n.clone(), c(0), gfvs, grest.clone()));
    r.need_fact(np_rec_ty_dom(&key, rr.clone(), n.clone()));
    r.need_fact(np_stream(&key, c(STREAM), st_h, n, srest, grest));
    r.give_fact(np_rec_ty(&key, rr));
}

/// `RecTypeAt.opened`, the domains below `0`: none.
fn rectydom_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    r.give_fact(np_rec_ty_dom(&key, rr, c(0)));
}

/// `RecTypeAt.opened`, domain `j`: `sfvs[j]? = some x ∧ gfvs[j]? = some y ∧
/// b.streamCompare source j x.fvarTypeD y.fvarTypeD`. The opened variables are `fvar` nodes
/// (`openPisAtFvars`), whose `fvarTypeD` is the annotation.
fn rectydom_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let [sfvs, srest, gfvs, grest, x, y, st_h] =
        ["sfvs", "srest", "gfvs", "grest", "x", "y", "st_h"].map(|name| r.n(name));
    r.need_fact(np_rec_ty_dom(&key, rr.clone(), j.clone()));
    let n = h.rec_prefix + e.n_idx + c(1);
    r.need_fact(np_open(e.ty, n.clone(), c(0), sfvs.clone(), srest));
    r.need_fact(np_open(e.gty, n, c(0), gfvs.clone(), grest));
    r.need(Bus::Get, [sfvs, j.clone(), x.clone()]);
    r.need(Bus::Get, [gfvs, j.clone(), y.clone()]);
    let [_, xt, _] = r.ex(x, FVAR, &[]).fields;
    let [_, yt, _] = r.ex(y, FVAR, &[]).fields;
    r.need_fact(np_stream(&key, c(STREAM), st_h, j.clone(), xt, yt));
    r.give_fact(np_rec_ty_dom(&key, rr, j + c(1)));
}

/// Rule `j` of the stream recursor `r`: `generatedRules` (C39b–g) at `x = w.gen.ctors[c][j]`,
/// `g = gens[r][j]`, `ruleBinders` (C43), `streamRules` (C45) and `ruleKeys` (C13) of
/// `NestedPublicRelaxedCertificate.lean:207, 273–302`.
///
/// C45 (`rule.rhs = g ∨ RuleAgreeAt …`) gives two rules, one per disjunct
/// (`docs/nested-public/contract.md` §0): `-eq` (the ids equal) and `-at` (`NpRuleAgree`, read
/// whatever the ids).
fn rule_ok(r: &mut Rule<'_>, eq: bool) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    let [_, nf, rhs, gen] = rule_e(r, &key, rr.clone(), j.clone());
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let rec_lv = hdr_a(r, &key);
    let [x_slot, x_nf, x_ty_d, x_ty_n, x_s, rbs, gbody, rds, rbody, inf_h, inf_ty] = [
        "x_slot", "x_nf", "x_ty_d", "x_ty_n", "x_s", "rbs", "gbody", "rds", "rbody", "inf_h",
        "inf_ty",
    ]
    .map(|name| r.n(name));
    // `(w.gen.ctors.getD c [])[j]? = some x`.
    r.need_fact(np_gen_ctor(
        &key,
        e.cls.clone(),
        j.clone(),
        x_slot,
        x_nf.clone(),
        x_ty_d,
        x_ty_n,
        x_s,
    ));
    // C39b: `classGenRule w.gen (classRecOf …) (rc.cvR.levelParams.map .param) c x = some g`.
    r.need_fact(np_gen_rule(&key, e.cls, j.clone(), rec_lv, gen.clone()));
    // C39c–e.
    closed(r, gen.clone(), &h);
    // C39f: `g.stripLams (w.gen.nP + |w.gen.slots| + x.nF) = some (rbs, _)`, each resolving.
    r.need_fact(np_strip_l(
        gen.clone(),
        h.n_p.clone() + h.n_slots.clone() + x_nf,
        rbs.clone(),
        gbody,
    ));
    r.need_fact(np_res_all(&key, rr.clone(), j.clone(), rbs, c(0)));
    // C39g: `∃ ty, InferAt rules 0 g ty`.
    r.need_fact(np_infer(&key, c(STREAM), inf_h, c(0), gen.clone(), inf_ty));
    // C43: `(rule.rhs.stripLams (rc.rP + rule.nfields)).isSome`.
    r.need_fact(np_strip_l(rhs.clone(), h.rec_prefix + nf, rds, rbody));
    // C45: `rule.rhs = g` (`-eq`) or `RuleAgreeAt … rule.rhs g` (`-at`).
    if eq {
        r.eq(rhs, gen);
    } else {
        r.need_fact(np_rule_agree(&key, rr.clone(), j.clone()));
    }
    // C13: rule `j`'s constructor differs from every earlier rule's.
    r.need_fact(np_keys(&key, rr.clone(), j.clone(), j.clone()));
    r.give_fact(np_rule_ok(&key, rr, j));
}

/// `∀ b ∈ rbs.drop |rbs|, ResolvesAt …`: nothing left.
fn resall_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j, rbs, len] = ["r", "j", "rbs", "len"].map(|name| r.n(name));
    let [_, _, _, stored, _, _] = r.ea(rbs.clone());
    r.eq(stored, len.clone());
    r.give_fact(np_res_all(&key, rr, j, rbs, len));
}

/// `∀ b ∈ rbs.drop i, ResolvesAt before.1 ctorView b`, entry `i`.
fn resall_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j, rbs, i, b] = ["r", "j", "rbs", "i", "b"].map(|name| r.n(name));
    r.need_fact(np_res_all(
        &key,
        rr.clone(),
        j.clone(),
        rbs.clone(),
        i.clone() + c(1),
    ));
    r.need(Bus::Get, [rbs.clone(), i.clone(), b.clone()]);
    r.need_fact(np_res(&key, c(CTOR_VIEW), b));
    r.give_fact(np_res_all(&key, rr, j, rbs, i));
}

/// `RuleAgreeAt source streamBundle rc.cvR.levelParams rule.rhs g`
/// (`NestedPublicRelaxedCertificate.lean:159–164`).
fn agree(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    let [_, _, rhs, gen] = rule_e(r, &key, rr.clone(), j.clone());
    let h = hdr(r, &key);
    let [ts, tg, h1, h2, h3, h4] = ["ts", "tg", "h1", "h2", "h3", "h4"].map(|name| r.n(name));
    // closed.
    closed(r, rhs.clone(), &h);
    r.need_fact(np_no_fv(gen.clone()));
    // typed: `∃ ts tg, infer 0 s ts ∧ infer 0 g tg ∧ streamCompare 0 ts tg ∧
    // streamCompare 0 s g`.
    r.need_fact(np_infer(&key, c(STREAM), h1, c(0), rhs.clone(), ts.clone()));
    r.need_fact(np_infer(&key, c(STREAM), h2, c(0), gen.clone(), tg.clone()));
    r.need_fact(np_stream(&key, c(STREAM), h3, c(0), ts, tg));
    r.need_fact(np_stream(&key, c(STREAM), h4, c(0), rhs, gen));
    r.give_fact(np_rule_agree(&key, rr, j));
}

/// The loop over the stream recursors and their rules: nothing done yet.
fn recsstep_nil(r: &mut Rule<'_>) {
    let key = key(r);
    r.give_fact(np_recs_step(&key, c(0), c(0)));
}

/// The loop: rule `j` of recursor `r` is done.
fn recsstep_rule(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    r.need_fact(np_recs_step(&key, rr.clone(), j.clone()));
    r.need_fact(np_rule_ok(&key, rr.clone(), j.clone()));
    r.give_fact(np_recs_step(&key, rr, j + c(1)));
}

/// The loop: every rule of recursor `r` and the recursor itself are done.
fn recsstep_next(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, j] = ["r", "j"].map(|name| r.n(name));
    let e = rec_e(r, &key, rr.clone());
    r.need_fact(np_recs_step(&key, rr.clone(), j.clone()));
    r.eq(j, e.n_rules);
    r.need_fact(np_rec_ok(&key, rr.clone()));
    r.give_fact(np_recs_step(&key, rr + c(1), c(0)));
}

/// The loop is closed at `nRecs`: C37–C45 and C13 for every stream recursor.
fn done(r: &mut Rule<'_>) {
    let key = key(r);
    let h = hdr(r, &key);
    r.need_fact(np_recs_step(&key, h.n_recs, c(0)));
    r.give_fact(np_recs_done(&key));
}
