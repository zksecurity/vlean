//! The `seal` rules of the nested public certificate (`docs/nested-public/seal.md`): one check
//! per certificate field of `fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean` that no
//! other family checks, the loops over members, constructors, classes and auxiliaries, the
//! certified fact, and the admission and publication rows (N2 §1.18).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-seal-member" => member(r),
        "np-seal-memidx-nil" => memidx_nil(r),
        "np-seal-memidx-step" => memidx_step(r),
        "np-seal-ctor" => ctor(r),
        "np-seal-recflag-nil" => recflag_nil(r),
        "np-seal-recflag-step" => recflag_step(r),
        "np-seal-recflag-next" | "np-seal-recflag-close" => recflag_next(r, rule),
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
        _ if rule.starts_with("np-seal-ok-") => ok(r, &rule["np-seal-ok-".len()..]),
        _ => unreachable!("{rule} has no seal implementation"),
    }
}

/// The certificate key `K = (block, first)` of the row.
fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The fields of `NpHdr(K, …)` a row reads, by their schema names.
#[allow(dead_code)]
struct Hdr {
    nu: E,
    np: E,
    large: E,
    k: E,
    nrecs: E,
    naux: E,
    ncls: E,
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
        q,
        nu.clone(),
        np.clone(),
        large.clone(),
        kk.clone(),
        nrecs.clone(),
        naux.clone(),
        nslots,
        ncls.clone(),
        nminors,
        nrulestot,
        ntbls,
        recprefix.clone(),
        sort.clone(),
        isprop.clone(),
        recursive.clone(),
    ));
    Hdr {
        nu,
        np,
        large,
        k: kk,
        nrecs,
        naux,
        ncls,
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

/// `indices` (:216–219) before index 0: nothing to check.
fn memidx_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let t = r.n("t");
    r.give_fact(np_mem_idx(&k, t, c(0)));
}

/// `indices` (:216–219) at index `i`: with `openPisAtFvars (nP + m.nIdx) m.cvT.type 0 =
/// some (tfvs, trest)` and `fv = (tfvs.drop nP)[i]`, `∃ u, InferAt former (nP + i)
/// fv.fvarTypeD (.sort u)` (bundle 1).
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

/// `ctorHeads` (:193–195) and `ctors` (:221–222, `CtorCertAt before formerBundle sh m c.1 c.2`,
/// :151–165) for constructor `j` of original member `t`.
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

/// `recursiveFlag` (:192, `syntacticRecursive`, `NestedPublicLayout.lean:76–78`): the running
/// `any` over the original constructors starts false.
fn recflag_nil(r: &mut Rule<'_>) {
    let k = key(r);
    r.give_fact(np_rec_flag(&k, c(0), c(0), c(0)));
}

/// `m.ctors.any fun c => piDomainsMention formers c.type`: one constructor more.
fn recflag_step(r: &mut Rule<'_>) {
    let k = key(r);
    let [t, acc, bit] = ["t", "acc", "bit"].map(|key| r.n(key));
    let x = ctor_e(r, &k, t.clone());
    r.need_fact(np_rec_flag(&k, t.clone(), x.j.clone(), acc.clone()));
    r.need_fact(np_pi_dom_ment(x.ty, k[0].clone(), bit.clone()));
    let next = r.bit_or(acc, bit);
    r.give_fact(np_rec_flag(&k, t, x.j + c(1), next));
}

/// `b.members.any …`: after the last constructor of member `t`, the next member (`next`, for
/// `t + 1 < k`), or the end of the members, where the flag is `p.original.recursive` (`close`,
/// `t + 1 = k`).
fn recflag_next(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let h = hdr(r, &k);
    let m = mem(r, &k);
    let acc = r.n("acc");
    r.need_fact(np_rec_flag(&k, m.t.clone(), m.nctors, acc.clone()));
    if rule == "np-seal-recflag-close" {
        r.eq(m.t.clone() + c(1), h.k);
        r.eq(acc.clone(), h.recursive);
    } else {
        r.lt(m.t.clone() + c(1), h.k);
    }
    r.give_fact(np_rec_flag(&k, m.t + c(1), c(0), acc));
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

/// `seeds` (:243–245): `∀ seed ∈ classSeeds relaxedCtx w.holes w.classes`, where `classSeeds`
/// (`CL:Kernel/Inductives/GenRec.lean:498–501`) keeps the classes with `M.member = none`. A member
/// class (`member ≠ 0` in `NpCls`) has no seed (`member`); an outside class has its
/// `SeedCertAt` (`outside`).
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

/// `auxRules` (:200–206) for auxiliary `a`: its container reading (`NpAux`) and its rule chain
/// closed at the rule count of recursor `k + a`.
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

/// The groups of certificate fields, in `NpOk` order (N2 §1.18): `0 header … 9 aux`.
const GROUPS: [&str; 10] = [
    "header", "members", "ctors", "classes", "root", "gen", "recs", "tables", "iota", "aux",
];

/// `NpOk(K, g)`: the fields of group `g` hold.
/// * `header`: `originals`, `nested`, `parameters`, `nestedClass`, `largeAllowed`, `minors`
///   (:175–176, :213, :249–251, :256), checked by `np-header-hdr` and its closed chains;
/// * `members`: every original member (`NpMemOkAll(K, k)`);
/// * `ctors`: every original constructor (`NpCtorOkAll(K, k, 0)`) and `recursiveFlag` (:192, the
///   flag closed at the header's `recursive`);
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
                    r.need_fact(np_ctor_ok_all(&k, h.k.clone(), c(0)));
                    r.need_fact(np_rec_flag(&k, h.k, c(0), h.recursive));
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

/// `Admits.nested.step` (`fv/Spec/TermAdmission/Admitted.lean:84–86`): the relaxed certificate
/// holds when every group of its fields does.
fn certified(r: &mut Rule<'_>) {
    let k = key(r);
    for g in 0..GROUPS.len() {
        r.need_fact(np_ok(&k, c(g as u32)));
    }
    r.give_fact(np_certified(&k));
}
