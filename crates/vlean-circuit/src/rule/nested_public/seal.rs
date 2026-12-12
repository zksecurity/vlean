//! The `seal` rules of the nested public certificate (`docs/nested-public/seal.md`): one check
//! per certificate field of `fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean` that no
//! other family checks, the loops over members, constructors, classes and auxiliaries, the
//! certified fact, and the admission and publication rows (`docs/nested-public/contract.md` §1.18).

use super::contract::*;
use vlean_hash::tag;

use crate::air::{c, Bus, D, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-seal-member" => member(r),
        "np-seal-memidx-nil" => memidx_nil(r),
        "np-seal-memidx-step" => memidx_step(r),
        "np-seal-ctor" => ctor(r),
        "np-seal-recflag-nil" => recflag_nil(r),
        "np-seal-recflag-hit" | "np-seal-recflag-miss" => recflag_ctor(r, rule),
        "np-seal-recflag-next" => recflag_next(r),
        "np-seal-memokall-nil" => all_nil(r, np_mem_ok_all),
        "np-seal-memokall-step" => memokall_step(r),
        "np-seal-ctorokall-nil" => ctorokall_nil(r),
        "np-seal-ctorokall-step" => ctorokall_step(r),
        "np-seal-ctorokall-next" => ctorokall_next(r),
        "np-seal-seedall-nil" => all_nil(r, np_seed_all),
        "np-seal-seedall-member" | "np-seal-seedall-outside" => seedall_step(r, rule),
        "np-seal-auxall-nil" => all_nil(r, np_aux_all),
        "np-seal-auxall-step" => auxall_step(r),
        "np-seal-certified" => certified(r),
        "np-seal-spec-nil" => spec_nil(r),
        "np-seal-spec-ctor-nil" | "np-seal-spec-ctor-step" => spec_ctor(r, rule),
        "np-seal-spec-member" => spec_member(r),
        "np-seal-spec-root" => spec_root(r),
        "np-seal-adm" => adm(r),
        "np-seal-publish-type" | "np-seal-publish-aux" => publish_type(r, rule),
        "np-seal-publish-ctor" | "np-seal-publish-rule" => publish_rule(r, rule),
        _ if rule.starts_with("np-seal-ok-") => ok(r, &rule["np-seal-ok-".len()..]),
        _ => unreachable!("{rule} has no seal implementation"),
    }
}

/// The certificate key `K = (block, first)` of the row.
fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The fields of `NpHdr(K, …)` a row reads, by their schema names.
struct Hdr {
    q: E,
    nu: E,
    np: E,
    large: E,
    k: E,
    nrecs: E,
    naux: E,
    ncls: E,
    nminors: E,
    nrulestot: E,
    recprefix: E,
    sort: E,
    isprop: E,
    recursive: E,
}

/// Read the scalar header `NpHdr(K, …)`; every field is a schema field of the row.
fn hdr(r: &mut Rule<'_>, k: &Key) -> Hdr {
    let [q, nu, np, large, kk, nrecs, naux, nslots, ncls, nminors, nrulestot, ntbls] = [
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
    ]
    .map(|key| r.n(key));
    let [recprefix, sort, isprop, recursive] =
        ["recprefix", "sort", "isprop", "recursive"].map(|key| r.n(key));
    r.need_fact(np_hdr(
        k,
        q.clone(),
        nu.clone(),
        np.clone(),
        large.clone(),
        kk.clone(),
        nrecs.clone(),
        naux.clone(),
        nslots,
        ncls.clone(),
        nminors.clone(),
        nrulestot.clone(),
        ntbls,
        recprefix.clone(),
        sort.clone(),
        isprop.clone(),
        recursive.clone(),
    ));
    Hdr {
        q: q.clone(),
        nu,
        np,
        large,
        k: kk,
        nrecs,
        naux,
        ncls,
        nminors,
        nrulestot,
        recprefix,
        sort,
        isprop,
        recursive,
    }
}

/// The array header `NpHdrA(K, …)`: the fields `params`, `idlv` and `shlv` a row reads.
struct HdrA {
    params: E,
    idlv: E,
    shlv: E,
}

fn hdr_a(r: &mut Rule<'_>, k: &Key) -> HdrA {
    let [params, holes, tholes, phs, chs, idlv, shlv, reclv, elim, names, recs, memberapps] = [
        "params",
        "holes",
        "tholes",
        "phs",
        "chs",
        "idlv",
        "shlv",
        "reclv",
        "elim",
        "names",
        "recs",
        "memberapps",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_hdr_a(
        k,
        params.clone(),
        holes,
        tholes,
        phs,
        chs,
        idlv.clone(),
        shlv.clone(),
        reclv,
        elim,
        names,
        recs,
        memberapps,
    ));
    HdrA { params, idlv, shlv }
}

/// The member entry `NpMem(K, t, …)` read from the fields `t, slot, nidx, nctors, type, type_r`.
struct Mem {
    t: E,
    slot: E,
    nidx: E,
    nctors: E,
    ty: E,
    ty_r: E,
}

fn mem(r: &mut Rule<'_>, k: &Key) -> Mem {
    let [t, slot, nidx, nctors, ty, ty_r] =
        ["t", "slot", "nidx", "nctors", "type", "type_r"].map(|key| r.n(key));
    r.need_fact(np_mem(
        k,
        t.clone(),
        slot.clone(),
        nidx.clone(),
        nctors.clone(),
        ty.clone(),
        ty_r.clone(),
    ));
    Mem {
        t,
        slot,
        nidx,
        nctors,
        ty,
        ty_r,
    }
}

/// `NestedPublicRelaxedCertificate.lean` `formerTelescopes` (:190–191), `originalMajors`
/// (:196–199), `formersTyped` (:209–210), `formersSort` (:211–212), `opened` (:214–215) and,
/// through `NpMemIdx(K, t, nIdx)`, `indices` (:216–219), for original member `t`.
fn member(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r, &k);
    let a = hdr_a(r, &k);
    let m = mem(r, &k);
    // formerTelescopes: `fieldPiSpine m.former.type = (ds, .sort u)`,
    // `ds.length = numParams + m.numIndices` (`piBinders`, with `n = |ds|`).
    let [ds, res] = ["tele_ds", "tele_res"].map(|key| r.n(key));
    r.need_fact(np_pi_all(
        m.ty.clone(),
        h.np.clone() + m.nidx.clone(),
        ds,
        res.clone(),
    ));
    r.ex(res, SORT, &[]);
    // originalMajors: `PiTail m.recursor.type (recPrefix + m.numIndices) (.pi dom body)`,
    // `Spine dom (.const m.former.index (universes nu large)) args`,
    // `args.take numParams = leadingParams numParams (recPrefix + m.numIndices)`.
    let [rec_slot, rec_nidx, rec_tgt, rec_nrules, rec_type, rec_cls, rec_gty] = [
        "rec_slot",
        "rec_nidx",
        "rec_tgt",
        "rec_nrules",
        "rec_type",
        "rec_cls",
        "rec_gty",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_rec_e(
        &k,
        m.t.clone(),
        rec_slot,
        rec_nidx,
        rec_tgt,
        rec_nrules,
        rec_type.clone(),
        rec_cls,
        rec_gty,
    ));
    let [major, dom, head, args, lead] = [
        "major",
        "major_dom",
        "major_head",
        "major_args",
        "major_lead",
    ]
    .map(|key| r.n(key));
    let mi = h.recprefix.clone() + m.nidx.clone();
    r.need(Bus::PiTail, [rec_type, mi.clone(), major.clone()]);
    r.ex(major, PI, std::slice::from_ref(&dom));
    r.need(Bus::Spine, [dom, head.clone(), args.clone()]);
    r.ex(head, CONST, &[m.slot.clone(), a.shlv]);
    r.need_fact(np_take(args, h.np.clone(), lead.clone()));
    let [_, _, _, lead_len, ..] = r.ea(lead.clone());
    r.eq(lead_len, h.np.clone());
    r.need_fact(np_bvar_seq(lead, mi));
    // formersTyped: `∃ u, InferAt before 0 m.cvT.type (.sort u)` (bundle 0).
    let [typed_h, typed_sort] = ["typed_h", "typed_sort"].map(|key| r.n(key));
    r.need_fact(np_infer(
        &k,
        c(0),
        typed_h,
        c(0),
        m.ty_r.clone(),
        typed_sort.clone(),
    ));
    r.ex(typed_sort, SORT, &[]);
    // formersSort: `m.cvT.type.stripPis (nP + m.nIdx) = some (ds, .sort w.sort)`.
    let [strip_ds, strip_body] = ["strip_ds", "strip_body"].map(|key| r.n(key));
    r.need_fact(np_strip(
        m.ty_r.clone(),
        h.np.clone() + m.nidx.clone(),
        strip_ds,
        strip_body.clone(),
    ));
    r.ex(strip_body, SORT, std::slice::from_ref(&h.sort));
    // opened: `openPisAtFvars nP m.cvT.type 0 = some (w.params, body)`.
    let open_body = r.n("open_body");
    r.need_fact(np_open(m.ty_r, h.np, c(0), a.params, open_body));
    // indices: every index binder, through the closed chain.
    r.need_fact(np_mem_idx(&k, m.t.clone(), m.nidx));
    r.give_fact(np_mem_ok(&k, m.t));
}

/// `indices` (`NestedPublicRelaxedCertificate.lean:216–219`) before index 0: nothing to check.
fn memidx_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let t = r.n("t");
    r.give_fact(np_mem_idx(&k, t, c(0)));
}

/// `indices` (`NestedPublicRelaxedCertificate.lean:216–219`) at index `i`: with
/// `openPisAtFvars (nP + m.nIdx) m.cvT.type 0 = some (tfvs, trest)` and `fv = (tfvs.drop nP)[i]`,
/// `∃ u, InferAt former (nP + i) fv.fvarTypeD (.sort u)` (bundle 1).
fn memidx_step(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r, &k);
    let m = mem(r, &k);
    let [i, tfvs, trest, fv, fv_type, inf_h, inf_sort] =
        ["i", "tfvs", "trest", "fv", "fv_type", "inf_h", "inf_sort"].map(|key| r.n(key));
    r.need_fact(np_mem_idx(&k, m.t.clone(), i.clone()));
    r.need_fact(np_open(
        m.ty_r,
        h.np.clone() + m.nidx,
        c(0),
        tfvs.clone(),
        trest,
    ));
    r.need(Bus::Get, [tfvs, h.np.clone() + i.clone(), fv.clone()]);
    let [_, annotation, _] = r.ex(fv, FVAR, &[]).fields;
    r.eq(annotation, fv_type.clone());
    r.need_fact(np_infer(
        &k,
        c(1),
        inf_h,
        h.np + i.clone(),
        fv_type,
        inf_sort.clone(),
    ));
    r.ex(inf_sort, SORT, &[]);
    r.give_fact(np_mem_idx(&k, m.t, i + c(1)));
}

/// The constructor entry `NpCtorE(K, t, j, …)` read from `j, ctor, nf, ctor_type, ctor_type_r`
/// (its member `t` is the row's `NpMem` field).
struct CtorE {
    j: E,
    nf: E,
    ty: E,
    ty_r: E,
}

fn ctor_e(r: &mut Rule<'_>, k: &Key, t: E) -> CtorE {
    let [j, slot, nf, ty, ty_r] =
        ["j", "ctor", "nf", "ctor_type", "ctor_type_r"].map(|key| r.n(key));
    r.need_fact(np_ctor_e(
        k,
        t,
        j.clone(),
        slot,
        nf.clone(),
        ty.clone(),
        ty_r.clone(),
    ));
    CtorE { j, nf, ty, ty_r }
}

/// `ctorHeads` (`NestedPublicRelaxedCertificate.lean:193–195`) and `ctors` (:221–222,
/// `CtorCertAt before formerBundle sh m c.1 c.2`, :117–132) for constructor `j` of original
/// member `t`.
fn ctor(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r, &k);
    let a = hdr_a(r, &k);
    let m = mem(r, &k);
    let x = ctor_e(r, &k, m.t.clone());
    // ctorHeads: `PiTail k.type (numParams + k.numFields) body`,
    // `Spine body (.const m.former.index (universes nu 0)) args`.
    let [body, head, args] = ["heads_body", "heads_head", "heads_args"].map(|key| r.n(key));
    r.need(
        Bus::PiTail,
        [x.ty, h.np.clone() + x.nf.clone(), body.clone()],
    );
    r.need(Bus::Spine, [body, head.clone(), args]);
    r.ex(head, CONST, &[m.slot.clone(), a.idlv]);
    // CtorCertAt.typed: `∃ u, InferAt former 0 cvC.type (.sort u)` (bundle 1).
    let [typed_h, typed_sort] = ["typed_h", "typed_sort"].map(|key| r.n(key));
    r.need_fact(np_infer(
        &k,
        c(1),
        typed_h,
        c(0),
        x.ty_r.clone(),
        typed_sort.clone(),
    ));
    r.ex(typed_sort, SORT, &[]);
    // CtorCertAt.strip: `cvC.type.stripPis (sh.nP + nF) = some (pre, cbody)`,
    // `cbody.getAppFn = .const ms.cvT.name (sh.lps.map .param)`,
    // `cbody.getAppArgs.length = sh.nP + ms.nIdx`,
    // `cbody.getAppArgs.take sh.nP = structPsAt nF sh.nP`.
    let [pre, cbody, chead, cargs, cps] = [
        "strip_pre",
        "strip_body",
        "strip_head",
        "strip_args",
        "strip_ps",
    ]
    .map(|key| r.n(key));
    let width = h.np.clone() + x.nf.clone();
    r.need_fact(np_strip(x.ty_r.clone(), width.clone(), pre, cbody.clone()));
    r.need(Bus::Spine, [cbody, chead.clone(), cargs.clone()]);
    r.ex(chead, CONST, &[m.slot.clone(), a.shlv.clone()]);
    let [_, _, _, cargs_len, ..] = r.ea(cargs.clone());
    r.eq(cargs_len, h.np.clone() + m.nidx.clone());
    r.need_fact(np_take(cargs, h.np.clone(), cps.clone()));
    r.need_fact(np_bvar_seq(cps, width));
    // CtorCertAt.opened: `openPisAtFvars sh.nP cvC.type 0 = some (ps, rest)`,
    // `openPisAtFvars sh.nP ms.cvT.type 0 = some (ps, tbody)`,
    // `openPisAtFvars nF rest sh.nP = some (xs, resid)`,
    // `resid.getAppFn = .const ms.cvT.name (sh.lps.map .param)`,
    // `resid.getAppArgs.take sh.nP = ps`, `resid.getAppArgs.length = sh.nP + ms.nIdx`,
    // `FieldsAt … sh.isProp sh.large sh.resSort sh.nP xs (resid.getAppArgs.drop sh.nP)`.
    let [ps, rest, tbody, xs, resid, rhead, rargs, idx] = [
        "open_ps",
        "open_rest",
        "open_tbody",
        "open_xs",
        "open_resid",
        "open_head",
        "open_args",
        "open_idx",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_open(
        x.ty_r,
        h.np.clone(),
        c(0),
        ps.clone(),
        rest.clone(),
    ));
    r.need_fact(np_open(m.ty_r, h.np.clone(), c(0), ps.clone(), tbody));
    r.need_fact(np_open(rest, x.nf, h.np.clone(), xs.clone(), resid.clone()));
    r.need(Bus::Spine, [resid, rhead.clone(), rargs.clone()]);
    r.ex(rhead, CONST, &[m.slot, a.shlv]);
    r.need_fact(np_take(rargs.clone(), h.np.clone(), ps));
    let [_, _, _, rargs_len, ..] = r.ea(rargs.clone());
    r.eq(rargs_len, h.np.clone() + m.nidx);
    r.need_fact(np_drop_l(rargs, h.np.clone(), idx.clone()));
    r.need_fact(np_fields(
        &k,
        c(1),
        h.isprop,
        h.large,
        h.sort,
        h.np,
        xs,
        idx,
        c(0),
    ));
    r.give_fact(np_ctor_ok(&k, m.t, x.j));
}

/// `recursiveFlag` (`NestedPublicRelaxedCertificate.lean:192`): `syntacticRecursive b =
/// b.members.any fun m => m.ctors.any fun c => piDomainsMention formers c.type`
/// (`NestedPublicLayout.lean:76–78`), read in core `List.any`'s recursion (`[] => false`, `a :: as
/// => p a || as.any p`). `NpRecFlag(K, t, j, acc)` is the rest from constructor `j` of member `t`:
/// `(m_t.ctors.drop j).any p || (members.drop (t+1)).any …`. `nil`: the members' `[]` arm, past the
/// last member.
fn recflag_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r, &k);
    r.give_fact(np_rec_flag(&k, h.k, c(0), c(0)));
}

/// The constructors' `a :: as` arm, `p a || as.any p`: `hit` is the `true` arm (no tail read),
/// `miss` the `false` arm, which is the rest.
fn recflag_ctor(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let t = r.n("t");
    let x = ctor_e(r, &k, t.clone());
    let hit = rule == "np-seal-recflag-hit";
    r.need_fact(np_pi_dom_ment(x.ty, k[0].clone(), c(u32::from(hit))));
    let acc = if hit {
        c(1)
    } else {
        let acc = r.n("acc");
        r.need_fact(np_rec_flag(&k, t.clone(), x.j.clone() + c(1), acc.clone()));
        acc
    };
    r.give_fact(np_rec_flag(&k, t, x.j, acc));
}

/// The constructors' `[] => false` arm after member `t`'s last constructor: the `false` arm of
/// the members' `q m || ms.any q`, which is the next member's rest.
fn recflag_next(r: &mut Rule<'_>) {
    let k = key(r);
    let m = mem(r, &k);
    let acc = r.n("acc");
    r.need_fact(np_rec_flag(&k, m.t.clone() + c(1), c(0), acc.clone()));
    r.give_fact(np_rec_flag(&k, m.t, m.nctors, acc));
}

/// The start of a loop over members, classes or auxiliaries: nothing below index 0.
fn all_nil(r: &mut Rule<'_>, fact: fn(&Key, E) -> Fact<3>) {
    let k = key(r);
    r.give_fact(fact(&k, c(0)));
}

/// `formerTelescopes`, `originalMajors`, `formersTyped`, `formersSort`, `opened`, `indices`:
/// `∀ m ∈ members`, one member more.
fn memokall_step(r: &mut Rule<'_>) {
    let k = key(r);
    let t = r.n("t");
    r.need_fact(np_mem_ok_all(&k, t.clone()));
    r.need_fact(np_mem_ok(&k, t.clone()));
    r.give_fact(np_mem_ok_all(&k, t + c(1)));
}

/// `ctorHeads`, `ctors`: `∀ m ∈ members, ∀ c ∈ m.ctors`, from the first constructor of the
/// first member.
fn ctorokall_nil(r: &mut Rule<'_>) {
    let k = key(r);
    r.give_fact(np_ctor_ok_all(&k, c(0), c(0)));
}

/// One constructor more.
fn ctorokall_step(r: &mut Rule<'_>) {
    let k = key(r);
    let [t, j] = ["t", "j"].map(|key| r.n(key));
    r.need_fact(np_ctor_ok_all(&k, t.clone(), j.clone()));
    r.need_fact(np_ctor_ok(&k, t.clone(), j.clone()));
    r.give_fact(np_ctor_ok_all(&k, t, j + c(1)));
}

/// After the last constructor of member `t`, the first of member `t + 1`.
fn ctorokall_next(r: &mut Rule<'_>) {
    let k = key(r);
    let m = mem(r, &k);
    r.need_fact(np_ctor_ok_all(&k, m.t.clone(), m.nctors));
    r.give_fact(np_ctor_ok_all(&k, m.t + c(1), c(0)));
}

/// `seeds` (`NestedPublicRelaxedCertificate.lean:243–245`): `∀ seed ∈ classSeeds relaxedCtx w.holes
/// w.classes`, where `classSeeds` (`CL:Kernel/Inductives/GenRec.lean:498–501`) keeps the classes
/// with `M.member = none`. A member class (`member ≠ 0` in `NpCls`) has no seed (`member`); an
/// outside class has its `SeedCertAt` (`outside`).
fn seedall_step(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let cls = r.n("c");
    r.need_fact(np_seed_all(&k, cls.clone()));
    if rule == "np-seal-seedall-member" {
        let [ind, lvls, ds, npc, nidx, member, nctors, former_ty] = [
            "ind",
            "lvls",
            "ds",
            "npc",
            "cls_nidx",
            "member",
            "cls_nctors",
            "former_ty",
        ]
        .map(|key| r.n(key));
        r.need_fact(np_cls(
            &k,
            cls.clone(),
            ind,
            lvls,
            ds,
            npc,
            nidx,
            member.clone(),
            nctors,
            former_ty,
        ));
        let none = r.s.is_zero(&r.g, member);
        r.eq(none, c(0));
    } else {
        r.need_fact(np_seed_ok(&k, cls.clone()));
    }
    r.give_fact(np_seed_all(&k, cls + c(1)));
}

/// `auxRules` (`NestedPublicRelaxedCertificate.lean:200–206`) for auxiliary `a`: its container
/// reading (`NpAux`) and its rule chain closed at the rule count of recursor `k + a`.
fn auxall_step(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r, &k);
    let [aux, m, gnp, gnctors] = ["a", "m", "gnp", "gnctors"].map(|key| r.n(key));
    let [rec_slot, rec_nidx, rec_tgt, rec_nrules, rec_type, rec_cls, rec_gty] = [
        "rec_slot",
        "rec_nidx",
        "rec_tgt",
        "rec_nrules",
        "rec_type",
        "rec_cls",
        "rec_gty",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_aux_all(&k, aux.clone()));
    r.need_fact(np_aux(&k, aux.clone(), m, gnp, gnctors));
    r.need_fact(np_rec_e(
        &k,
        h.k + aux.clone(),
        rec_slot,
        rec_nidx,
        rec_tgt,
        rec_nrules.clone(),
        rec_type,
        rec_cls,
        rec_gty,
    ));
    r.need_fact(np_aux_rule(&k, aux.clone(), rec_nrules));
    r.give_fact(np_aux_all(&k, aux + c(1)));
}

/// The groups of certificate fields, in `NpOk` order (`docs/nested-public/contract.md` §1.18): `0
/// header … 9 aux`.
const GROUPS: [&str; 10] = [
    "header", "members", "ctors", "classes", "root", "gen", "recs", "tables", "iota", "aux",
];

/// `NpOk(K, g)`: the fields of group `g` hold (`NestedPublicRelaxedCertificate.lean`).
/// * `header`: `originals`, `nested`, `parameters`, `nestedClass`, `largeAllowed`, `minors`
///   (:175–176, :213, :249–251, :256), checked by `np-header-hdr` and its closed chains;
/// * `members`: every original member (`NpMemOkAll(K, k)`);
/// * `ctors`: every original constructor (`NpCtorOkAll(K, k, 0)`) and `recursiveFlag` (:192,
///   `syntacticRecursive` from the first constructor of the first member is the header's
///   `recursive`);
/// * `classes`: `classRead`, `classScopes`, `classCount`, `classes`, `memberClasses`
///   (:224–236, `NpClasses`);
/// * `root`: `rootSites`, `root` (:238–242, `NpRootOk`) and `seeds` (:243–245, every class);
/// * `gen`: `generated`, `agree`, `slots`, `kinds` (:247–255, `NpGen`);
/// * `recs`: `streamTyped` … `streamRules` (:261–302, `NpRecsDone`);
/// * `tables`: `tables`, `projections` (:304–305, `NpTablesDone`);
/// * `iota`: `iota` (:306–309) for every rule of every recursor;
/// * `aux`: `auxRules` (:200–206) for every auxiliary.
fn ok(r: &mut Rule<'_>, group: &str) {
    let k = key(r);
    let g = GROUPS.iter().position(|name| *name == group).unwrap();
    match group {
        "classes" => r.need_fact(np_classes(&k)),
        "gen" => r.need_fact(np_gen(&k)),
        "recs" => r.need_fact(np_recs_done(&k)),
        "tables" => r.need_fact(np_tables_done(&k)),
        _ => {
            let h = hdr(r, &k);
            match group {
                "header" => {}
                "members" => r.need_fact(np_mem_ok_all(&k, h.k)),
                "ctors" => {
                    r.need_fact(np_ctor_ok_all(&k, h.k, c(0)));
                    r.need_fact(np_rec_flag(&k, c(0), c(0), h.recursive));
                }
                "root" => {
                    r.need_fact(np_root_ok(&k));
                    r.need_fact(np_seed_all(&k, h.ncls));
                }
                "iota" => r.need_fact(np_iota_all(&k, h.nrecs, c(0))),
                "aux" => r.need_fact(np_aux_all(&k, h.naux)),
                _ => unreachable!("np-seal-ok-{group}"),
            }
        }
    }
    r.give_fact(np_ok(&k, c(g as u32)));
}

/// `Admits.nested.step` (`fv/Spec/TermAdmission/Admitted.lean:85–87`): the relaxed certificate
/// holds when every group of its fields does.
fn certified(r: &mut Rule<'_>) {
    let k = key(r);
    for g in 0..GROUPS.len() {
        r.need_fact(np_ok(&k, c(g as u32)));
    }
    r.give_fact(np_certified(&k));
}

// The specification fold, admission and publication rows restored from `1c75dc83`
// (`crates/vlean-circuit/src/rule/nested/publish.rs`), keyed by `K`. The fold hashes the block
// address that every published member's address is bound to (`docs/rules.md` section 9.3); the
// member and constructor positions come from the header's entry tables (`NpMem`, `NpCtorE`,
// `NpRecE`, `NpRuleE`) in place of the removed `NestedScan`, `NestedCompiled`,
// `NestedRecType`, `NestedRecRule` and `public_ctors` reads.

/// `ADDR_BLOCK [nu, nP, k]`: the initial block specification.
fn block_header(r: &mut Rule<'_>, h: &Hdr) -> D {
    let [_, _, _, count, ..] = r.ea(r.n("block"));
    r.s.tagged(
        &r.g,
        tag::ADDR_BLOCK,
        &[h.nu.clone(), h.np.clone(), count],
        &[],
    )
}

/// `1c75dc83:publish.rs` `nested_spec("nil")`: the fold starts at the block header with no
/// axioms. The digest is also the row's `chain` field, which the reference checker reads.
fn spec_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let h = hdr(r, &k);
    let initial = block_header(r, &h);
    let chain = r.s.digest("chain");
    r.s.digest_eq(&r.g, &chain, &initial);
    r.give_fact(np_spec(&k, c(0), c(0), chain, c(0)));
}

/// `1c75dc83:publish.rs` `nested_spec("ctor-nil" | "ctor-step")`: member `t`'s own entry
/// (`IND_SPEC [nctors]; name, relative type`), then one constructor more per step, each with the
/// block-relative digest and the external axioms of its type. The new fold is also the row's
/// `chain` field, which the reference checker reads.
fn spec_ctor(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let block = k[0].clone();
    let [t, entry, parent] = ["t", "entry", "parent"].map(|key| r.n(key));
    r.need(Bus::Get, [block.clone(), t.clone(), entry.clone()]);
    r.ex(entry, CONST, std::slice::from_ref(&parent));
    let member = if rule == "np-seal-spec-ctor-nil" {
        r.n("slot")
    } else {
        r.n("ctor")
    };
    let entry_slot = slot(&mut r.s, &r.g, member.clone());
    r.lt(c(0), entry_slot.rank.clone());
    let relative = r.s.digest("relative");
    r.need(
        Bus::BlockHash,
        [block.clone(), entry_slot.ty.clone()]
            .into_iter()
            .chain(relative.clone()),
    );
    let own = r.n("type_axioms");
    r.need(Bus::BlockAxioms, [block, entry_slot.ty, own.clone()]);
    if rule == "np-seal-spec-ctor-nil" {
        let m = mem(r, &k);
        r.eq(parent, member);
        r.eq(entry_slot.kind, c(IND));
        let chain = r.s.tagged(
            &r.g,
            tag::IND_SPEC,
            &[m.nctors],
            &[entry_slot.name, relative],
        );
        let out = r.s.digest("chain");
        r.s.digest_eq(&r.g, &out, &chain);
        r.give_fact(np_ctor_spec(&k, t, c(0), out, own));
    } else {
        let x = ctor_e(r, &k, t.clone());
        let previous = r.s.digest("previous");
        let prior = r.n("prior_axioms");
        r.need_fact(np_ctor_spec(
            &k,
            t.clone(),
            x.j.clone(),
            previous.clone(),
            prior.clone(),
        ));
        r.eq(entry_slot.kind, c(CTOR));
        let next = r.n("next_axioms");
        r.need(Bus::AxiomUnion, [next.clone(), prior, own, c(0)]);
        let chain = r.s.compress(&r.g, previous, entry_slot.name);
        let chain = r.s.compress(&r.g, chain, relative);
        let out = r.s.digest("chain");
        r.s.digest_eq(&r.g, &out, &chain);
        r.give_fact(np_ctor_spec(&k, t, x.j + c(1), out, next));
    }
}

/// `1c75dc83:publish.rs` `nested_spec("member")`: member `t`'s constructor fold appended to
/// the block fold, the axiom sets joined.
fn spec_member(r: &mut Rule<'_>) {
    let k = key(r);
    let m = mem(r, &k);
    let offset = r.n("offset");
    let [_, _, _, count, ..] = r.ea(k[0].clone());
    r.lt(m.t.clone(), count);
    let [previous, ctor_spec] = ["previous", "ctor_spec"].map(|key| r.s.digest(key));
    let [prior, member_ax, next_ax] =
        ["prior_axioms", "member_axioms", "next_axioms"].map(|key| r.n(key));
    r.need_fact(np_spec(
        &k,
        m.t.clone(),
        offset.clone(),
        previous.clone(),
        prior.clone(),
    ));
    r.need_fact(np_ctor_spec(
        &k,
        m.t.clone(),
        m.nctors.clone(),
        ctor_spec.clone(),
        member_ax.clone(),
    ));
    let chain = r.s.compress(&r.g, previous, ctor_spec);
    r.need(Bus::AxiomUnion, [next_ax.clone(), prior, member_ax, c(0)]);
    r.give_fact(np_spec(&k, m.t + c(1), offset + m.nctors, chain, next_ax));
}

/// `1c75dc83:publish.rs` `nested_spec("root")`: the fold over every member is the block root,
/// with the block's axiom set.
fn spec_root(r: &mut Rule<'_>) {
    let k = key(r);
    let [offset, ax] = ["offset", "ax"].map(|key| r.n(key));
    let chain = r.s.digest("chain");
    let [_, _, _, count, ..] = r.ea(k[0].clone());
    r.need_fact(np_spec(&k, count, offset, chain.clone(), ax.clone()));
    r.give_fact(np_block_root(&k, chain, ax));
}

/// `Admits.nested` (`fv/Spec/TermAdmission/Admitted.lean:77–87`) as `1c75dc83:publish.rs`
/// `nested_seal` admits it, at rank `q`: the admission span `[first, q]`, the certified fact,
/// the block root with its axiom set, and the publication outer chain from the block header to
/// the block root. The row is unique per rank (it consumes the rank's `InterfaceAdmission`), so
/// `NpAnchor(K, q)` is provided once. Two columns of the old seal are gone: its claimed axiom
/// set, which only fed the publication rows' shared context (they now read the block's set from
/// `NpBlockRoot` and every published slot must carry it), and its completion `BlockDone`,
/// whose only reader is `adm-family-type`'s staging of formers, which the nested certificate
/// replaces by its views; `BlockDone` now carries no kind and only the family seal provides it.
fn adm(r: &mut Rule<'_>) {
    let k = key(r);
    r.s.lookup(Bus::BatchMode, [c(0)], r.g.clone());
    r.interface_admission(r.g.clone());
    let (block, first, q) = (k[0].clone(), k[1].clone(), r.rank.clone());
    r.need(
        Bus::AdmissionSpan,
        [c(1), block.clone(), first.clone(), q.clone()],
    );
    let h = hdr(r, &k);
    r.eq(h.q.clone(), q.clone());
    r.need_fact(np_certified(&k));
    let root = r.s.digest("root");
    r.need_fact(np_block_root(&k, root.clone(), r.n("block_axioms")));
    let initial = block_header(r, &h);
    r.give_fact_once(np_outer(&k, c(0), c(0), c(0), initial));
    let chain = r.s.digest("chain");
    r.s.digest_eq(&r.g, &chain, &root);
    r.need_fact(np_outer(&k, h.nrecs, r.n("offset"), h.nrulestot, chain));
    r.give_fact_once(np_anchor(&k, q));
}

/// Characters of `rec` and `rec_`, as Lean names spell the generated recursors.
const REC_NAME: [u32; 3] = ['r' as u32, 'e' as u32, 'c' as u32];
const DIGIT: u32 = '0' as u32;

/// The entry of `array` at `index` is the constant `slot` at the empty universe array.
fn nested_entry(r: &mut Rule<'_>, array: E, index: E, entry: E, slot: E) {
    r.need(Bus::Get, [array, index, entry.clone()]);
    let [_, levels, _] = r.ex(entry, CONST, &[slot]).fields;
    let [_, _, _, len, _] = r.la(levels);
    r.eq(len, c(0));
}

/// The block root and axiom set the published members are bound to, and the row at rank `q`.
fn publication(r: &mut Rule<'_>, k: &Key, h: &Hdr) -> D {
    r.eq(r.rank.clone(), h.q.clone());
    let root = r.s.digest("root");
    r.need_fact(np_block_root(k, root.clone(), r.n("ax")));
    root
}

/// `PublicBlock.published` (`NestedPublicData.lean:84–90`; `publication`,
/// `NestedPublicRelaxedCertificate.lean:311`) as `1c75dc83:publish.rs` `nested_publish("type" |
/// "aux")` publishes recursor `i`: original member `i` with its recursor (`type`, `i < k`), or
/// auxiliary recursor `i - k` (`aux`). The row advances the outer chain (the type's constructor
/// specification folded in) and starts the recursor's rule chain. The chain's seed is also the
/// row's `seed` column, which the reference checker reads before it can hash the block's own
/// members.
fn publish_type(r: &mut Rule<'_>, rule: &str) {
    let original = rule == "np-seal-publish-type";
    let k = key(r);
    let h = hdr(r, &k);
    let root = publication(r, &k, &h);
    let block = k[0].clone();
    let [i, offset, total, ind, entry] = ["i", "offset", "total", "c", "entry"].map(|key| r.n(key));
    let [_, _, _, original_types, ..] = r.ea(block.clone());
    if original {
        r.lt(i.clone(), original_types.clone());
        nested_entry(r, block.clone(), i.clone(), entry, ind.clone());
    } else {
        r.le(original_types.clone(), i.clone());
        nested_entry(r, block.clone(), c(0), entry, ind.clone());
    }
    let [rec_id, ni, tgt, nctors, rec_type, cls, gty] = [
        "rec_slot",
        "rec_nidx",
        "rec_tgt",
        "rec_nrules",
        "rec_type",
        "rec_cls",
        "rec_gty",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_rec_e(
        &k,
        i.clone(),
        rec_id.clone(),
        ni.clone(),
        tgt,
        nctors.clone(),
        rec_type,
        cls,
        gty,
    ));
    let spec = r.s.digest("spec");
    r.need_fact(np_outer(
        &k,
        i.clone(),
        offset.clone(),
        total.clone(),
        spec.clone(),
    ));
    let (next_offset, next_spec) = if original {
        // Type `i`'s constructors are the specification's.
        let ctor_spec = r.s.digest("ctor_spec");
        let ctor_ax = r.n("ctor_axioms");
        r.need_fact(np_ctor_spec(
            &k,
            i.clone(),
            nctors.clone(),
            ctor_spec.clone(),
            ctor_ax,
        ));
        let next = r.s.compress(&r.g, spec, ctor_spec);
        (offset.clone() + nctors.clone(), next)
    } else {
        (offset.clone(), spec)
    };
    r.give_fact_once(np_outer(
        &k,
        i.clone() + c(1),
        next_offset,
        total + nctors.clone(),
        next_spec,
    ));
    r.need(Bus::SlotPrivate, [rec_id.clone(), c(0)]);
    let rec = slot(&mut r.s, &r.g, rec_id.clone());
    // `withTypes`/`auxTypes` publish a recursor with `kind := .recursorSlot` (hence
    // `eliminator := true`) and `universeCount = numUniverses + large` (`Block.lean:75–96`,
    // `NestedPublicData.lean:53–74`).
    r.eq(rec.kind.clone(), c(REC));
    r.eq(rec.u.clone(), h.nu.clone() + h.large.clone());
    // The recursor is concluded at `p.recPrefix` (`recData … pre = p.recPrefix`,
    // `NestedPublicData.lean:86–87`). Its record carries the kernel's motives and minors, one
    // motive per class and one minor per class constructor (`nCls`, `nMinors`), whose sum with
    // the parameters is that prefix: the header and C38b force it (`recPrefix = nP + nSlots`,
    // `nSlots = nCls + nMinors`), and the row states it, so that an importer rebuilding
    // `RecData` from the record (`boundary.rs`) reads `recPrefix`. `nRecs` and `nRulesTot` need
    // not equal `nCls` and `nMinors`: several recursors may share a class.
    r.eq(
        h.np.clone() + h.ncls.clone() + h.nminors.clone(),
        h.recprefix.clone(),
    );
    let rec_fields = [
        rec.u.clone(),
        h.np.clone(),
        ni.clone(),
        h.ncls.clone(),
        h.nminors.clone(),
        c(0),
        nctors.clone(),
    ];
    r.interface_fields(rec_id.clone(), [c(2), i.clone(), c(0)], &rec_fields, c(0));
    let rec_ty: D = r.s.record(Bus::ExprHash, rec.ty.clone(), &r.g);
    let seed = r.s.tagged(
        &r.g,
        tag::INFO_REC,
        &rec_fields,
        &[rec.name.clone(), rec_ty],
    );
    let seed_out = r.s.digest("seed");
    r.s.digest_eq(&r.g, &seed_out, &seed);
    r.give_fact_once(np_inner(&k, i.clone(), c(0), offset.clone(), seed_out));
    let rules = r.s.digest("rules");
    r.need_fact(np_inner(
        &k,
        i.clone(),
        nctors.clone(),
        offset,
        rules.clone(),
    ));
    let source = slot(&mut r.s, &r.g, ind.clone());
    r.lt(c(0), source.rank.clone());
    let name = if original {
        r.s.tagged(
            &r.g,
            tag::NAME_STR,
            &[c(3), c(REC_NAME[0]), c(REC_NAME[1]), c(REC_NAME[2])],
            std::slice::from_ref(&source.name),
        )
    } else {
        auxiliary_recursor_name(r, i.clone() - original_types + c(1), &source.name)
    };
    r.s.digest_eq(&r.g, &rec.name, &name);
    r.conclusion(
        Bus::RecData,
        [rec_id.clone(), h.recprefix.clone(), ni.clone()],
    );
    r.publish_family_member(rec_id, rec, 2, c(0), &root, rules);
    if original {
        r.need(Bus::SlotPrivate, [ind.clone(), c(0)]);
        r.eq(source.kind.clone(), c(IND));
        r.eq(source.u.clone(), h.nu.clone());
        let ind_fields = [h.nu, h.np.clone(), ni.clone(), nctors.clone(), h.recursive];
        r.interface_fields(ind.clone(), [c(0), i, c(0)], &ind_fields, c(0));
        let ty = r.s.record(Bus::ExprHash, source.ty.clone(), &r.g);
        let info =
            r.s.tagged(&r.g, tag::INFO_IND, &ind_fields, &[source.name.clone(), ty]);
        let [_, np, ni, nctors, is_rec] = ind_fields;
        r.conclusion(Bus::IndData, [ind.clone(), np, ni, nctors, is_rec]);
        r.publish_family_member(ind, source, 0, c(0), &root, info);
    }
}

/// `PublicBlock.published` as `1c75dc83:publish.rs` `nested_publish("ctor" | "rule")`
/// publishes rule `j` of recursor `i` (`RecItem`) and advances the recursor's rule chain (the
/// new link is also the row's `next` column, as `seed`); for an original member (`ctor`,
/// `i < k`) the rule's constructor is published with it.
fn publish_rule(r: &mut Rule<'_>, rule: &str) {
    let is_ctor = rule == "np-seal-publish-ctor";
    let k = key(r);
    let h = hdr(r, &k);
    let root = publication(r, &k, &h);
    let [i, offset, j, ctor_id, nfields, rhs, gen] =
        ["i", "offset", "j", "ctor", "nfields", "rhs", "gen"].map(|key| r.n(key));
    let [rec_id, rec_nidx, rec_tgt, rec_nrules, rec_type, rec_cls, rec_gty] = [
        "rec_slot",
        "rec_nidx",
        "rec_tgt",
        "rec_nrules",
        "rec_type",
        "rec_cls",
        "rec_gty",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_rec_e(
        &k,
        i.clone(),
        rec_id.clone(),
        rec_nidx,
        rec_tgt,
        rec_nrules,
        rec_type,
        rec_cls,
        rec_gty,
    ));
    r.need_fact(np_rule_e(
        &k,
        i.clone(),
        j.clone(),
        ctor_id.clone(),
        nfields.clone(),
        rhs.clone(),
        gen,
    ));
    let [_, _, _, original_types, ..] = r.ea(k[0].clone());
    if is_ctor {
        r.lt(i.clone(), original_types);
        ctor_e(r, &k, i.clone());
    } else {
        r.le(original_types, i.clone());
    }
    let address = r.s.record(Bus::Address, ctor_id.clone(), &r.g);
    r.interface_rule(
        [
            rec_id.clone(),
            j.clone(),
            ctor_id.clone(),
            nfields.clone(),
            rhs.clone(),
        ],
        c(0),
    );
    r.need(Bus::ExprPrivate, [rhs.clone(), c(0)]);
    let rhs_digest = r.s.record(Bus::ExprHash, rhs.clone(), &r.g);
    let item = r.s.tagged(
        &r.g,
        tag::REC_RULE,
        std::slice::from_ref(&nfields),
        &[address, rhs_digest],
    );
    r.give(
        Bus::RecItem,
        [rec_id, j.clone()].into_iter().chain(item.clone()),
    );
    r.family_expression_axioms(rhs);
    let previous = r.s.digest("previous");
    r.need_fact(np_inner(
        &k,
        i.clone(),
        j.clone(),
        offset.clone(),
        previous.clone(),
    ));
    let next = r.s.compress(&r.g, previous, item);
    let next_out = r.s.digest("next");
    r.s.digest_eq(&r.g, &next_out, &next);
    r.give_fact_once(np_inner(&k, i.clone(), j.clone() + c(1), offset, next_out));
    if is_ctor {
        r.need(Bus::SlotPrivate, [ctor_id.clone(), c(0)]);
        let ctor = slot(&mut r.s, &r.g, ctor_id.clone());
        r.eq(ctor.kind.clone(), c(CTOR));
        r.eq(ctor.u.clone(), h.nu.clone());
        let ty = r.s.record(Bus::ExprHash, ctor.ty.clone(), &r.g);
        let ctor_fields = [h.nu, h.np.clone(), nfields.clone()];
        r.interface_fields(ctor_id.clone(), [c(1), i, j.clone()], &ctor_fields, c(0));
        let info =
            r.s.tagged(&r.g, tag::INFO_CTOR, &ctor_fields, &[ctor.name.clone(), ty]);
        r.conclusion(Bus::CtorData, [ctor_id.clone(), h.np, nfields]);
        r.publish_family_member(ctor_id, ctor, 1, j, &root, info);
    }
}

/// `NAME_STR [5 or 6; r, e, c, _, digits]; prefix`: the name `prefix.rec_k` of the k-th
/// auxiliary recursor for `1 <= k <= 99` (`docs/hashing.md` section 8). The decimal digits
/// are witness columns, each range-checked to `0..=9`, without a leading zero. As in the old
/// seal, a block with 100 or more auxiliary recursors is refused (stricter than `auxNames`,
/// `NestedPublicRelaxedCertificate.lean:182–183`, which has no bound).
fn auxiliary_recursor_name(r: &mut Rule<'_>, k: E, prefix: &D) -> D {
    let two = r.s.flag(&r.g, "rec_two_digits");
    let [tens, ones] = ["rec_tens", "rec_ones"].map(|key| r.n(key));
    for digit in [tens.clone(), ones.clone()] {
        r.s.lookup(Bus::Range, [digit.clone()], r.g.clone());
        r.s.lookup(Bus::Range, [digit + c((1 << 16) - 10)], r.g.clone());
    }
    // One digit: `tens = 0`. Two digits: `tens >= 1`, so the spelling has no leading zero.
    r.s.eq(r.g.clone() - two.clone(), tens.clone(), c(0));
    let leading = r.s.and(two.clone(), tens.clone() - c(1));
    r.s.lookup(Bus::Range, [leading], r.g.clone());
    r.eq(k, tens.clone().scale(10) + ones.clone());
    let first = c(DIGIT) + ones.clone() + r.s.and(two.clone(), tens - ones.clone());
    let second = r.s.and(two.clone(), ones + c(DIGIT));
    r.s.tagged(
        &r.g,
        tag::NAME_STR,
        &[
            c(5) + two,
            c(REC_NAME[0]),
            c(REC_NAME[1]),
            c(REC_NAME[2]),
            c('_' as u32),
            first,
            second,
        ],
        std::slice::from_ref(prefix),
    )
}
