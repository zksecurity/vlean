//! The `infer` rules of the nested public certificate (`docs/nested-public/infer.md`): the Lean
//! rule's own inference calculus and the readings it uses (`docs/nested-public/contract.md` §1.8),
//! one rule per constructor of `InferAt`, `SpineAt`, `HeadReduction`, `Inert`, `RigidTerm` and
//! `DefinitionPath`, per disjunct of `NormalAt`, and per case of `nonProofHead` and `endsInSort`.
//! Every recursive premise is read at a height below the row's.

use super::contract::*;
use crate::air::{c, Bus, Row, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-infer-sort" => infer_sort(r),
        "np-infer-fvar" => infer_fvar(r),
        "np-infer-const" => infer_const(r),
        "np-infer-app" => infer_app(r),
        "np-infer-pi" => infer_pi(r),
        "np-infer-lams" => infer_lams(r),
        "np-infer-lams-cons" => lams_step(r, true),
        "np-infer-lams-nil" => lams_step(r, false),
        "np-infer-lam" => infer_lam(r),
        "np-infer-let" => infer_let(r),
        "np-infer-nat" => infer_lit(r, NAT),
        "np-infer-string" => infer_lit(r, STR),
        "np-infer-spine-nil" => spine_nil(r),
        "np-infer-spine-cons" => spine_cons(r),
        "np-infer-hr-refl" => hr_refl(r),
        "np-infer-hr-beta" => hr_beta(r),
        "np-infer-hr-zeta" => hr_zeta(r),
        "np-infer-hr-app" => hr_app(r),
        "np-infer-hr-trans" => hr_trans(r),
        "np-infer-inert-sort" => inert_shape(r, SORT),
        "np-infer-inert-pi" => inert_shape(r, PI),
        "np-infer-inert-lam" => inert_shape(r, LAM),
        "np-infer-inert-fvar" => inert_fvar(r, false),
        "np-infer-inert-family" => inert_const(r, false, 1),
        "np-infer-inert-const" => inert_const(r, false, 0),
        "np-infer-hn" => head_normal(r),
        "np-infer-rigid-pi" => rigid_pi(r),
        "np-infer-rigid-fvar" => inert_fvar(r, true),
        "np-infer-rigid-family" => inert_const(r, true, 1),
        "np-infer-def-stop" => def_stop(r),
        "np-infer-def-delta" => def_delta(r),
        "np-infer-norm-hn" => norm_hn(r),
        "np-infer-norm-def" => norm_def(r),
        "np-infer-nph-sort" => nph_shape(r, SORT),
        "np-infer-nph-pi" => nph_shape(r, PI),
        "np-infer-nph-lit" => nph_lit(r),
        "np-infer-nph-fvar" => nph_fvar(r),
        "np-infer-nph-const" => nph_const(r),
        "np-infer-nph-app" => nph_child(r, APP),
        "np-infer-nph-lam" => nph_child(r, LAM),
        "np-infer-nph-let" => nph_child(r, LET),
        "np-infer-nph-bvar" => nph_false(r, BVAR),
        "np-infer-nph-proj" => nph_false(r, PROJ),
        "np-infer-ends-sort" => ends_sort(r),
        "np-infer-ends-pi" => ends_pi(r),
        "np-infer-ends-other" => ends_other(r),
        _ => unreachable!("{rule} has no infer implementation"),
    }
}

/// The certificate key `K = (block, first)` of the row.
pub(super) fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The names of the `NpHdr` fields after `K`, in contract order.
pub(super) const HEADER: [&str; 16] = [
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
];

/// `stage(b)` (equal to `view(b)`) and `ps(b)` of the row's bundle `b`
/// (`docs/nested-public/contract.md` §0 "Bundles": `stage(b) = view(b) = 0, 1, 2, 2, 3` and `ps(b)
/// = 0, 0, 0, 1, 1` for `b = 0, …, 4`). The row carries `ps(b)` as its field `ps`: `ps = 0` with `b
/// ≤ 2`, or `ps = 1` with `3 ≤ b ≤ 4`; then `stage(b) = b − ps`.
pub(super) fn bundle(r: &mut Rule<'_>) -> (E, E) {
    let (b, ps) = (r.n("b"), r.n("ps"));
    r.s.boolean(r.g.clone(), ps.clone());
    let low = r.s.and(r.g.clone(), c(1) - ps.clone());
    let high = r.s.and(r.g.clone(), ps.clone());
    r.s.le(&low, b.clone(), c(2));
    r.s.le(&high, c(3), b.clone());
    r.s.le(&high, b.clone(), c(4));
    (b - ps.clone(), ps)
}

/// The preimage guard of `encode ps` (`docs/nested-public/contract.md` §1.8 inert, §0 level
/// representation): every level parameter of `e` is a name of `ps`, `allLevelParamsDefined ps e`
/// (`Level.lean:254–265`) read as `NpLpIn(e, lo, nu + L)`. With the header's `nu` and `L`, `formals
/// nu` (`ps = 0`) are the raw parameters `[L, nu + L)` and `recursorFormals` (`ps = 1`) are `[0, nu
/// + L)`, so `lo = ps = 0 ? L : 0`.
pub(super) fn guard(r: &mut Rule<'_>, e: E, ps: E) {
    let k = key(r);
    let h = HEADER.map(|name| r.n(name));
    let [q, nu, n_p, large, kk, n_recs, n_aux, n_slots, n_cls, n_minors, n_rules_tot, n_tbls, rec_prefix, sort, is_prop, recursive] =
        h;
    r.need_fact(np_hdr(
        &k,
        q,
        nu.clone(),
        n_p,
        large.clone(),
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
    r.s.boolean(r.g.clone(), ps.clone());
    let lo = r.s.and(c(1) - ps, large.clone());
    r.need_fact(np_lp_in(e, lo, nu + large));
}

/// Read a recursive premise's height `name` below the row's `h`.
pub(super) fn below(r: &mut Rule<'_>, name: &str) -> E {
    let h2 = r.n(name);
    r.lt(h2.clone(), r.n("h"));
    h2
}

/// The `NpInfer` conclusion of the row.
fn give_infer(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, e, ty] = ["b", "h", "d", "e", "ty"].map(|name| r.n(name));
    r.give_fact(np_infer(&k, b, h, d, e, ty));
}

/// `InferAt.sort`: `InferAt d (.sort u) (.sort (.succ u))`.
fn infer_sort(r: &mut Rule<'_>) {
    let [e, ty, u, su] = ["e", "ty", "u", "su"].map(|name| r.n(name));
    r.ex(e, SORT, std::slice::from_ref(&u));
    r.lev(su.clone(), SUCC, &[u]);
    r.ex(ty, SORT, &[su]);
    give_infer(r);
}

/// `InferAt.fvar`: `i < d → InferAt d (.fvar i ty) ty`.
fn infer_fvar(r: &mut Rule<'_>) {
    let [e, ty, d, i] = ["e", "ty", "d", "i"].map(|name| r.n(name));
    r.ex(e, FVAR, &[i.clone(), ty]);
    r.lt(i, d);
    give_infer(r);
}

/// `InferAt.const`: `view.find? c = some ci`, `us.length = ci.levelParams.length`; the type is
/// `ci.type.instantiateLevelParams ci.levelParams us`. Representation
/// (`docs/nested-public/contract.md` §0, "View representation"): `NpViewAny`'s `type` (and
/// `NpViewDefn`'s `type` and `value`) is the raw positional term, level parameter `j` for
/// `ci.levelParams[j]`, so the instantiation is the positional `NpLInst(type, us)`.
fn infer_const(r: &mut Rule<'_>) {
    let (view, _) = bundle(r);
    let k = key(r);
    let [e, ty, slot, us, lvl, arity, ty_c] =
        ["e", "ty", "c", "us", "lvl", "arity", "type"].map(|name| r.n(name));
    r.ex(e, CONST, &[slot.clone(), us.clone()]);
    let [_, _, _, len, _] = r.la(us.clone());
    r.eq(len, arity.clone());
    r.le(lvl.clone(), view);
    r.need_fact(np_view_any(&k, lvl, slot, arity, ty_c.clone()));
    r.need_fact(np_linst(ty_c, us, ty));
    give_infer(r);
}

/// `InferAt.app`: `InferAt d f tf`, `HeadNormalAt tf (.forallE dom body)`, `InferAt d a ta`,
/// `CompareAt d ta dom`; the type is `body.instantiate1 a`.
fn infer_app(r: &mut Rule<'_>) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, d, e, ty, f, a, tf, pi, dom, body, ta] = [
        "b", "d", "e", "ty", "f", "a", "tf", "pi", "dom", "body", "ta",
    ]
    .map(|name| r.n(name));
    let [h_f, h_n, h_a] = ["h_f", "h_n", "h_a"].map(|name| below(r, name));
    r.ex(e, APP, &[f.clone(), a.clone()]);
    r.ex(pi.clone(), PI, &[dom.clone(), body.clone()]);
    r.need_fact(np_infer(&k, b.clone(), h_f, d.clone(), f, tf.clone()));
    r.need_fact(np_hn(&k, stage, ps, h_n, tf, pi));
    r.need_fact(np_infer(
        &k,
        b.clone(),
        h_a,
        d.clone(),
        a.clone(),
        ta.clone(),
    ));
    r.need_fact(np_cmp_at(&k, b, d, ta, dom));
    r.need_fact(np_inst1(body, a, c(0), ty));
    give_infer(r);
}

/// `InferAt.pi`: `InferAt d dom td`, `HeadNormalAt td (.sort u)`,
/// `InferAt (d + 1) (body.instantiate1 (.fvar d dom)) tr`, `HeadNormalAt tr (.sort v)`; the type
/// is `.sort (.imax u v)`.
fn infer_pi(r: &mut Rule<'_>) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, d, e, ty, dom, body, td, su, u, x, opened, tr, sv, v, m] = [
        "b", "d", "e", "ty", "dom", "body", "td", "su", "u", "x", "opened", "tr", "sv", "v", "m",
    ]
    .map(|name| r.n(name));
    let [h_d, h_dn, h_r, h_rn] = ["h_d", "h_dn", "h_r", "h_rn"].map(|name| below(r, name));
    r.ex(e, PI, &[dom.clone(), body.clone()]);
    r.ex(su.clone(), SORT, std::slice::from_ref(&u));
    r.ex(x.clone(), FVAR, &[d.clone(), dom.clone()]);
    r.ex(sv.clone(), SORT, std::slice::from_ref(&v));
    r.lev(m.clone(), IMAX, &[u, v]);
    r.ex(ty, SORT, &[m]);
    r.need_fact(np_infer(&k, b.clone(), h_d, d.clone(), dom, td.clone()));
    r.need_fact(np_hn(&k, stage.clone(), ps.clone(), h_dn, td, su));
    r.need_fact(np_inst1(body, x, c(0), opened.clone()));
    r.need_fact(np_infer(&k, b, h_r, d + c(1), opened, tr.clone()));
    r.need_fact(np_hn(&k, stage, ps, h_rn, tr, sv));
    give_infer(r);
}

/// `InferAt.lam`: `InferAt d dom td`, `HeadNormalAt td (.sort u)`,
/// `InferAt (d + 1) (body.instantiate1 (.fvar d dom)) tb`; the type is
/// `.forallE dom (tb.abstract1 d)`.
fn infer_lam(r: &mut Rule<'_>) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, d, e, ty, dom, body, td, su, x, opened, tb, closed] = [
        "b", "d", "e", "ty", "dom", "body", "td", "su", "x", "opened", "tb", "closed",
    ]
    .map(|name| r.n(name));
    let [h_d, h_dn, h_r] = ["h_d", "h_dn", "h_r"].map(|name| below(r, name));
    r.ex(e, LAM, &[dom.clone(), body.clone()]);
    r.ex(su.clone(), SORT, &[]);
    r.ex(x.clone(), FVAR, &[d.clone(), dom.clone()]);
    r.ex(ty, PI, &[dom.clone(), closed.clone()]);
    r.need_fact(np_infer(&k, b.clone(), h_d, d.clone(), dom, td.clone()));
    r.need_fact(np_hn(&k, stage, ps, h_dn, td, su));
    r.need_fact(np_inst1(body, x, c(0), opened.clone()));
    r.need_fact(np_infer(&k, b, h_r, d.clone() + c(1), opened, tb.clone()));
    r.need_fact(np_abs1(tb, d, c(0), closed));
    give_infer(r);
}

/// NestedTelescope.inferLams starts with no pending substitutions and closes
/// exactly the domains checked by the chain over its inferred leaf type.
fn infer_lams(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, d, vs, e, ds, leaf, ty] = ["b", "d", "vs", "e", "ds", "leaf", "ty"].map(|x| r.n(x));
    let h = below(r, "h_r");
    super::tele::nil(r, vs.clone());
    r.need_fact(np_infer_lams(
        &k,
        b,
        h,
        d.clone(),
        vs,
        e,
        ds.clone(),
        c(0),
        leaf.clone(),
    ));
    r.need_fact(np_close_t(ds, c(0), d, leaf, ty));
    give_infer(r);
}

/// InferLams d vs e (ds.drop j) ty. All recursive edges, including edges
/// back to InferAt, strictly decrease the same derivation height.
fn lams_step(r: &mut Rule<'_>, cons: bool) {
    let k = key(r);
    let [b, h, d, vs, e, ds, j, ty] = ["b", "h", "d", "vs", "e", "ds", "j", "ty"].map(|x| r.n(x));
    let h_r = below(r, "h_r");
    r.give_fact(np_infer_lams(
        &k,
        b.clone(),
        h,
        d.clone(),
        vs.clone(),
        e.clone(),
        ds.clone(),
        j.clone(),
        ty.clone(),
    ));
    if !cons {
        let [_, _, _, len, ..] = r.ea(ds);
        r.le(len, j);
        let opened = r.n("opened");
        r.need_fact(np_inst_l(e, vs, c(0), opened.clone()));
        r.need_fact(np_infer(&k, b, h_r, d, opened, ty));
        return;
    }
    let (stage, ps) = bundle(r);
    let [raw, body, dom, td, su, x, nil, single, next] = [
        "raw", "body", "dom", "td", "su", "x", "nil", "single", "next",
    ]
    .map(|x| r.n(x));
    let [h_d, h_dn] = ["h_d", "h_dn"].map(|name| below(r, name));
    r.ex(e, LAM, &[raw.clone(), body.clone()]);
    r.need_fact(np_inst_l(raw, vs.clone(), c(0), dom.clone()));
    r.need(Bus::Get, [ds.clone(), j.clone(), dom.clone()]);
    r.ex(su.clone(), SORT, &[]);
    r.ex(x.clone(), FVAR, &[d.clone(), dom.clone()]);
    r.need_fact(np_infer(&k, b.clone(), h_d, d.clone(), dom, td.clone()));
    r.need_fact(np_hn(&k, stage, ps, h_dn, td, su));
    super::tele::cons(r, nil, single, x, vs, next.clone());
    r.need_fact(np_infer_lams(
        &k,
        b,
        h_r,
        d + c(1),
        next,
        body,
        ds,
        j + c(1),
        ty,
    ));
}

/// `InferAt.letE`: `InferAt d ty tty`, `HeadNormalAt tty (.sort u)`, `InferAt d v tv`,
/// `CompareAt d tv ty`, `InferAt d (b.instantiate1 v) bty`; the type is `bty`.
fn infer_let(r: &mut Rule<'_>) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, d, e, ty, t, v, body, tt, su, tv, opened] = [
        "b", "d", "e", "ty", "t", "v", "body", "tt", "su", "tv", "opened",
    ]
    .map(|name| r.n(name));
    let [h_t, h_tn, h_v, h_b] = ["h_t", "h_tn", "h_v", "h_b"].map(|name| below(r, name));
    r.ex(e, LET, &[t.clone(), v.clone(), body.clone()]);
    r.ex(su.clone(), SORT, &[]);
    r.need_fact(np_infer(
        &k,
        b.clone(),
        h_t,
        d.clone(),
        t.clone(),
        tt.clone(),
    ));
    r.need_fact(np_hn(&k, stage, ps, h_tn, tt, su));
    r.need_fact(np_infer(
        &k,
        b.clone(),
        h_v,
        d.clone(),
        v.clone(),
        tv.clone(),
    ));
    r.need_fact(np_cmp_at(&k, b.clone(), d.clone(), tv, t));
    r.need_fact(np_inst1(body, v, c(0), opened.clone()));
    r.need_fact(np_infer(&k, b, h_b, d, opened, ty));
    give_infer(r);
}

/// `InferAt.nat` (`kind = NAT`: the slot's address, declared type and `NatSlots` through
/// `NpLit(K, 0, slot)`, and `natBounded value`) and `InferAt.string` (`kind = STR`: the string
/// address, declared type and `StringSlots` through `NpLit(K, 1, slot)`); the type is
/// `.const slot []`.
fn infer_lit(r: &mut Rule<'_>, kind: u32) {
    let k = key(r);
    let [e, ty, slot, us] = ["e", "ty", "slot", "us"].map(|name| r.n(name));
    r.ex(e.clone(), kind, &[]);
    r.ex(ty, CONST, &[slot.clone(), us.clone()]);
    let [snoc, ..] = r.la(us);
    r.eq(snoc, c(0));
    let string = u32::from(kind == STR);
    r.need_fact(np_lit(&k, c(string), slot));
    if kind == NAT {
        r.need(Bus::NatBounded, [e]);
    }
    give_infer(r);
}

/// `SpineAt.nil`: `SpineAt d t []`, here `args.drop j = []`, that is `|args| ≤ j`.
fn spine_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, ty, args, j] = ["b", "h", "d", "ty", "args", "j"].map(|name| r.n(name));
    let [_, _, _, len, _, _] = r.ea(args.clone());
    r.le(len, j.clone());
    r.give_fact(np_spine(&k, b, h, d, ty, args, j));
}

/// `SpineAt.cons`: `InferAt d a ta`, `CompareAt d ta ty`, `SpineAt d (body.instantiate1 a) as`
/// give `SpineAt d (.forallE ty body) (a :: as)`, here `a = Get(args, j)` and `as = args.drop
/// (j + 1)`.
fn spine_cons(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, ty, args, j, dom, body, a, ta, opened] = [
        "b", "h", "d", "ty", "args", "j", "dom", "body", "a", "ta", "opened",
    ]
    .map(|name| r.n(name));
    let [h_a, h_r] = ["h_a", "h_r"].map(|name| below(r, name));
    r.ex(ty.clone(), PI, &[dom.clone(), body.clone()]);
    r.need(Bus::Get, [args.clone(), j.clone(), a.clone()]);
    r.need_fact(np_infer(
        &k,
        b.clone(),
        h_a,
        d.clone(),
        a.clone(),
        ta.clone(),
    ));
    r.need_fact(np_cmp_at(&k, b.clone(), d.clone(), ta, dom));
    r.need_fact(np_inst1(body, a, c(0), opened.clone()));
    let next = j.clone() + c(1);
    r.need_fact(np_spine(
        &k,
        b.clone(),
        h_r,
        d.clone(),
        opened,
        args.clone(),
        next,
    ));
    r.give_fact(np_spine(&k, b, h, d, ty, args, j));
}

/// `HeadReduction.refl`: `HeadReduction e e`.
fn hr_refl(r: &mut Rule<'_>) {
    let [h, e] = ["h", "e"].map(|name| r.n(name));
    r.give_fact(np_hr(h, e.clone(), e));
}

/// `HeadReduction.beta`: `HeadReduction (.app (.lam ty body) a) (body.instantiate1 a)`.
fn hr_beta(r: &mut Rule<'_>) {
    let [h, e, e2, l, t, body, a] = ["h", "e", "e2", "l", "t", "body", "a"].map(|name| r.n(name));
    r.ex(e.clone(), APP, &[l.clone(), a.clone()]);
    r.ex(l, LAM, &[t, body.clone()]);
    r.need_fact(np_inst1(body, a, c(0), e2.clone()));
    r.give_fact(np_hr(h, e, e2));
}

/// `HeadReduction.zeta`: `HeadReduction (.letE ty v body) (body.instantiate1 v)`.
fn hr_zeta(r: &mut Rule<'_>) {
    let [h, e, e2, t, v, body] = ["h", "e", "e2", "t", "v", "body"].map(|name| r.n(name));
    r.ex(e.clone(), LET, &[t, v.clone(), body.clone()]);
    r.need_fact(np_inst1(body, v, c(0), e2.clone()));
    r.give_fact(np_hr(h, e, e2));
}

/// `HeadReduction.app`: `HeadReduction f g → HeadReduction (.app f a) (.app g a)`.
fn hr_app(r: &mut Rule<'_>) {
    let [h, e, e2, f, g, a] = ["h", "e", "e2", "f", "g", "a"].map(|name| r.n(name));
    let h_f = below(r, "h_f");
    r.ex(e.clone(), APP, &[f.clone(), a.clone()]);
    r.ex(e2.clone(), APP, &[g.clone(), a]);
    r.need_fact(np_hr(h_f, f, g));
    r.give_fact(np_hr(h, e, e2));
}

/// `HeadReduction.trans`: `HeadReduction a b → HeadReduction b c → HeadReduction a c`.
fn hr_trans(r: &mut Rule<'_>) {
    let [h, e, m, e2] = ["h", "e", "m", "e2"].map(|name| r.n(name));
    let [h_1, h_2] = ["h_1", "h_2"].map(|name| below(r, name));
    r.need_fact(np_hr(h_1, e.clone(), m.clone()));
    r.need_fact(np_hr(h_2, m, e2.clone()));
    r.give_fact(np_hr(h, e, e2));
}

/// The `NpInert` (`rigid = false`) or `NpRigid` (`rigid = true`) conclusion of the row on `e`,
/// after its preimage guard; `EncodedRigid` also needs `e.looseBVarsBounded 0 = true`
/// (`NestedPublicNormalization.lean:40`), read as `NpLBB(e, 0)`.
fn give_head(r: &mut Rule<'_>, rigid: bool) {
    let k = key(r);
    let [s, ps, e] = ["s", "ps", "e"].map(|name| r.n(name));
    guard(r, e.clone(), ps.clone());
    if rigid {
        r.need_fact(np_lbb(e.clone(), c(0)));
        r.give_fact(np_rigid(&k, s, ps, e));
    } else {
        r.give_fact(np_inert(&k, s, ps, e));
    }
}

/// `Inert.sort`, `Inert.pi`, `Inert.lam`: the encoded term's node is a sort, a `∀` or a `λ`.
fn inert_shape(r: &mut Rule<'_>, kind: u32) {
    r.ex(r.n("e"), kind, &[]);
    give_head(r, false);
}

/// `RigidTerm.pi`: `EncodedRigid` of a `∀`.
fn rigid_pi(r: &mut Rule<'_>) {
    r.ex(r.n("e"), PI, &[]);
    give_head(r, true);
}

/// `Inert.fvar` and `RigidTerm.fvar`: `Spine e (.fvar i ty) args`.
fn inert_fvar(r: &mut Rule<'_>, rigid: bool) {
    let [e, head, args] = ["e", "head", "args"].map(|name| r.n(name));
    r.need(Bus::Spine, [e, head.clone(), args]);
    r.ex(head, FVAR, &[]);
    give_head(r, rigid);
}

/// `Inert.family`, `RigidTerm.family` (`fam = 1`: `constType` and `isInd` at the stage) and
/// `Inert.constant` (`fam = 0`: `constType`, an axiom or opaque kind, no eliminator, no `Nat`
/// operation): `Spine e (.const i us) args` and `NpStage(K, s, i, fam)`.
fn inert_const(r: &mut Rule<'_>, rigid: bool, fam: u32) {
    let k = key(r);
    let [s, e, head, args, slot, us] = ["s", "e", "head", "args", "c", "us"].map(|name| r.n(name));
    r.need(Bus::Spine, [e, head.clone(), args]);
    r.ex(head, CONST, &[slot.clone(), us]);
    r.need_fact(np_stage(&k, s, slot, c(fam)));
    give_head(r, rigid);
}

/// `HeadNormalAt stage ps e nf := HeadReduction e nf ∧ RawInert stage ps nf`.
fn head_normal(r: &mut Rule<'_>) {
    let k = key(r);
    let [s, ps, h, e, nf] = ["s", "ps", "h", "e", "nf"].map(|name| r.n(name));
    let h_r = below(r, "h_r");
    r.need_fact(np_hr(h_r, e.clone(), nf.clone()));
    r.need_fact(np_inert(&k, s.clone(), ps.clone(), nf.clone()));
    r.give_fact(np_hn(&k, s, ps, h, e, nf));
}

/// `DefinitionPath.stop`: `HeadReduction e nf → EncodedRigid stage ps nf →
/// DefinitionPath 0 e nf`.
fn def_stop(r: &mut Rule<'_>) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, h, e, nf] = ["b", "h", "e", "nf"].map(|name| r.n(name));
    let h_r = below(r, "h_r");
    r.need_fact(np_hr(h_r, e.clone(), nf.clone()));
    r.need_fact(np_rigid(&k, stage, ps, nf.clone()));
    r.give_fact(np_def(&k, b, h, c(0), e, nf));
}

/// `DefinitionPath.delta`: `HeadReduction e m`, `m = mkAppN (.const c us) args`,
/// `view.find? c = some (.defnInfo cv value hint)`, `us.length = cv.levelParams.length`,
/// `DefinitionPath n (mkAppN (value.instantiateLevelParams cv.levelParams us) args) nf` give
/// `DefinitionPath (n + 1) e nf`; the row's `n` is the conclusion's `n + 1`.
fn def_delta(r: &mut Rule<'_>) {
    let (view, _) = bundle(r);
    let k = key(r);
    let [b, h, n, e, nf, m, head, slot, us, args, lvl, arity, ty_c, value, unfolded, next] = [
        "b", "h", "n", "e", "nf", "m", "head", "c", "us", "args", "lvl", "arity", "type", "value",
        "unfolded", "next",
    ]
    .map(|name| r.n(name));
    let [h_r, h_n] = ["h_r", "h_n"].map(|name| below(r, name));
    r.lt(c(0), n.clone());
    r.need_fact(np_hr(h_r, e.clone(), m.clone()));
    r.ex(head.clone(), CONST, &[slot.clone(), us.clone()]);
    r.need(Bus::Apps, [head, args.clone(), m]);
    r.le(lvl.clone(), view);
    r.need_fact(np_view_defn(
        &k,
        lvl,
        slot,
        arity.clone(),
        ty_c,
        value.clone(),
    ));
    let [_, _, _, len, _] = r.la(us.clone());
    r.eq(len, arity);
    r.need_fact(np_linst(value, us, unfolded.clone()));
    r.need(Bus::Apps, [unfolded, args, next.clone()]);
    r.need_fact(np_def(
        &k,
        b.clone(),
        h_n,
        n.clone() - c(1),
        next,
        nf.clone(),
    ));
    r.give_fact(np_def(&k, b, h, n, e, nf));
}

/// `NormalAt`, first disjunct: `HeadNormalAt stage ps e nf`.
fn norm_hn(r: &mut Rule<'_>) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, h, e, nf] = ["b", "h", "e", "nf"].map(|name| r.n(name));
    let h_n = below(r, "h_n");
    r.need_fact(np_hn(&k, stage, ps, h_n, e.clone(), nf.clone()));
    r.give_fact(np_norm(&k, b, h, e, nf));
}

/// `NormalAt`, second disjunct: `n ≤ normalizationLimit` (4096) and `DefinitionPath n e nf`.
fn norm_def(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, e, nf, n] = ["b", "h", "e", "nf", "n"].map(|name| r.n(name));
    let h_d = below(r, "h_d");
    r.le(n.clone(), c(4096));
    r.need_fact(np_def(&k, b.clone(), h_d, n, e.clone(), nf.clone()));
    r.give_fact(np_norm(&k, b, h, e, nf));
}

/// The `NpNonProof` conclusion `nonProofHead view(b) e = res` of the row. The relation is
/// `nonProofHead` on terms whose head constant, if any, resolves in `view(b)`: the arm `.const c
/// us` with `view.find? c = none` (giving `false`) is not ported (`docs/nested-public/contract.md`
/// §1.8). A staged constant need not be in the view (the stage is the whole prior context, the view
/// only the certificate's chosen source entries), but no reader needs that arm:
/// * `apart`'s `pair` and `headsat`: the rule's own typing premises put the head constant in the
///   view;
/// * `scalar-head-left`/`-right`: both sides head-reduce to the same term, so their heads agree; if
///   that head is missing from the view, both sides are `false` in the Lean too, so neither arm
///   applies there or in the circuit;
/// * a term whose head constant is not in the view gets no `NpNonProof` fact from any rule, so the
///   omission costs completeness only, never soundness.
fn give_nph(r: &mut Rule<'_>, res: E) {
    let k = key(r);
    let [b, e] = ["b", "e"].map(|name| r.n(name));
    r.give_fact(np_non_proof(&k, b, e, res));
}

/// `| .sort _ | .forallE _ _ | .lit _ => true`, the `sort` and `forallE` patterns.
fn nph_shape(r: &mut Rule<'_>, kind: u32) {
    r.ex(r.n("e"), kind, &[]);
    give_nph(r, c(1));
}

/// `| .sort _ | .forallE _ _ | .lit _ => true`, the `lit` pattern: a natural or a string
/// literal.
fn nph_lit(r: &mut Rule<'_>) {
    let e = r.n("e");
    let node = expression(&mut r.s, &r.g, e);
    r.s.polynomial(
        Row::Every,
        r.g.clone(),
        node.kind.clone() - c(NAT),
        node.kind - c(STR),
        c(0),
    );
    give_nph(r, c(1));
}

/// `| .bvar _ | .proj _ _ _ => false` (`kind = BVAR` or `PROJ`).
fn nph_false(r: &mut Rule<'_>, kind: u32) {
    r.ex(r.n("e"), kind, &[]);
    give_nph(r, c(0));
}

/// `| .fvar _ type => endsInSort type`.
fn nph_fvar(r: &mut Rule<'_>) {
    let [e, i, t, res] = ["e", "i", "t", "res"].map(|name| r.n(name));
    r.ex(e, FVAR, &[i, t.clone()]);
    r.need_fact(np_ends_sort(t, res.clone()));
    give_nph(r, res);
}

/// `| .const c us => match view.find? c with | some ci => us.length ==
/// ci.toConstantVal.levelParams.length && endsInSort ci.toConstantVal.type`: the `some` arm, the
/// Bool computed arithmetically, `res = [|us| = arity] · ends` with `NpEndsSort(type, ends)`. The view
/// type is raw positional; `endsInSort` does not look at levels, so it is `endsInSort` of the
/// encoded type.
fn nph_const(r: &mut Rule<'_>) {
    let (view, _) = bundle(r);
    let k = key(r);
    let [e, slot, us, lvl, arity, ty_c, ends, res] =
        ["e", "c", "us", "lvl", "arity", "type", "ends", "res"].map(|name| r.n(name));
    r.ex(e, CONST, &[slot.clone(), us.clone()]);
    r.le(lvl.clone(), view);
    r.need_fact(np_view_any(&k, lvl, slot, arity.clone(), ty_c.clone()));
    let [_, _, _, len, _] = r.la(us);
    let same = r.s.is_zero(&r.g, len - arity);
    r.need_fact(np_ends_sort(ty_c, ends.clone()));
    let product = r.s.and(same, ends);
    r.eq(res.clone(), product);
    give_nph(r, res);
}

/// `| .app f _ => nonProofHead view f` (`kind = APP`, child `f`) and `| .lam _ body | .letE _ _
/// body => nonProofHead view body` (`kind = LAM`, `LET`, child `body`).
fn nph_child(r: &mut Rule<'_>, kind: u32) {
    let k = key(r);
    let [b, e, res] = ["b", "e", "res"].map(|name| r.n(name));
    let child = match kind {
        APP => {
            let [f, a] = ["f", "a"].map(|name| r.n(name));
            r.ex(e, APP, &[f.clone(), a]);
            f
        }
        LAM => {
            let [t, body] = ["t", "body"].map(|name| r.n(name));
            r.ex(e, LAM, &[t, body.clone()]);
            body
        }
        _ => {
            let [t, v, body] = ["t", "v", "body"].map(|name| r.n(name));
            r.ex(e, LET, &[t, v, body.clone()]);
            body
        }
    };
    r.need_fact(np_non_proof(&k, b, child, res.clone()));
    give_nph(r, res);
}

/// `endsInSort (.sort _) = true`.
fn ends_sort(r: &mut Rule<'_>) {
    let e = r.n("e");
    r.ex(e.clone(), SORT, &[]);
    r.give_fact(np_ends_sort(e, c(1)));
}

/// `endsInSort (.forallE _ body) = endsInSort body`.
fn ends_pi(r: &mut Rule<'_>) {
    let [e, t, body, res] = ["e", "t", "body", "res"].map(|name| r.n(name));
    r.ex(e.clone(), PI, &[t, body.clone()]);
    r.need_fact(np_ends_sort(body, res.clone()));
    r.give_fact(np_ends_sort(e, res));
}

/// `endsInSort _ = false`: a node that is neither a sort nor a `∀`.
fn ends_other(r: &mut Rule<'_>) {
    let e = r.n("e");
    let kind = expression(&mut r.s, &r.g, e.clone()).kind;
    for excluded in [SORT, PI] {
        let is = r.s.is_zero(&r.g, kind.clone() - c(excluded));
        r.eq(is, c(0));
    }
    r.give_fact(np_ends_sort(e, c(0)));
}
