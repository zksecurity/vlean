//! The `iota` rules of the nested public certificate (`docs/nested-public/iota.md`): the installed
//! stream recursors' firing data and the two readings of each rule's iota equation
//! (`NestedPublicRelaxedCertificate.lean:306–309`, `NestedPublicReadings.lean`), one rule per
//! case of the con-leche functions they read (N2 §1.16).

use super::contract::*;
use super::recursor::{hdr, key, rec_e, rule_e};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-iota-fire-plain" => fire_plain(r),
        "np-iota-fire-nested" => fire_nested(r),
        "np-iota-fire-fb-short" => fire_fb_short(r),
        "np-iota-fire-fb-nopi" => fire_fb_nopi(r),
        "np-iota-fire-fb-nohead" => fire_fb_nohead(r),
        "np-iota-frame" => frame(r),
        "np-iota-minors-nil" => minors_nil(r),
        "np-iota-minors-hit" | "np-iota-minors-miss" | "np-iota-minors-other" => {
            minors_step(r, rule)
        }
        "np-iota-partsof" => parts_of(r),
        "np-iota-partsat-plain" => parts_at(r, false),
        "np-iota-partsat-nested" => parts_at(r, true),
        "np-iota-lvleql-nil" | "np-iota-annl-nil" => list_nil(r, rule),
        "np-iota-lvleql-cons" => lvleql_cons(r),
        "np-iota-ann-levels" => ann_levels(r),
        "np-iota-ann-unary" => ann_wrapped(r, false),
        "np-iota-ann-binary" => ann_wrapped(r, true),
        "np-iota-annl-cons" => annl_cons(r),
        "np-iota-rule" => iota_rule(r),
        "np-iota-iotaall-nil" => iotaall_nil(r),
        "np-iota-iotaall-step" => iotaall_step(r),
        "np-iota-iotaall-next" => iotaall_next(r),
        _ => unreachable!("{rule} has no iota implementation"),
    }
}

/// `x ≠ 0` on a valid row.
fn nonzero(r: &mut Rule<'_>, x: E) {
    let zero = r.s.is_zero(&r.g, x);
    r.eq(zero, c(0));
}

/// A schema field constrained to be a bit.
fn bit(r: &mut Rule<'_>, name: &str) -> E {
    let x = r.n(name);
    r.s.boolean(r.g.clone(), x.clone());
    x
}

/// `m = len - n` in `Nat` (truncated): with `short = 0`, `m + n = len`; with `short = 1`,
/// `len < n` and `m = 0`.
fn truncated_sub(r: &mut Rule<'_>, m: E, len: E, n: E) {
    let short = bit(r, "short");
    let long = r.s.and(r.g.clone(), c(1) - short.clone());
    let short = r.s.and(r.g.clone(), short);
    r.s.eq(long, m.clone() + n.clone(), len.clone());
    r.s.eq(short.clone(), m, c(0));
    r.s.lt(&short, len, n);
}

/// The length of an expression array.
fn len(r: &mut Rule<'_>, xs: E) -> E {
    let [_, _, _, len, _, _] = r.ea(xs);
    len
}

/// `recFire p rc` (`Install.lean:39–50`), `| if rc.tgt < p.k then .plain`.
fn fire_plain(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    r.lt(e.tgt, h.k);
    r.give_fact(np_fire(&key, rr, c(0), c(0), c(0)));
}

/// `recFire`, `else match rc.cvR.type.stripPis rc.mI with | some (_, .forallE dom _) =>
/// match dom.getAppFn with | .const _ us => let nI := rc.mI - rc.rP; let args := dom.getAppArgs;
/// .nested us ((args.take (args.length - nI)).map (Expr.dropVars nI))`.
fn fire_nested(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    r.le(h.k, e.tgt);
    let [pre, body, dom, head, args, m, kept, pins] =
        ["pre", "body", "dom", "head", "args", "m", "kept", "pins"].map(|name| r.n(name));
    let rp = h.rec_prefix;
    let mi = rp.clone() + e.n_idx;
    r.need_fact(np_strip(e.ty, mi.clone(), pre, body.clone()));
    r.ex(body, PI, std::slice::from_ref(&dom));
    r.need(Bus::Spine, [dom, head.clone(), args.clone()]);
    let us = r.n("us");
    let [_, levels, _] = r.ex(head, CONST, &[]).fields;
    r.eq(levels, us.clone());
    let n_i = mi - rp;
    let length = len(r, args.clone());
    truncated_sub(r, m.clone(), length, n_i.clone());
    r.need_fact(np_take(args, m, kept.clone()));
    r.need_fact(np_map(
        c(4),
        n_i,
        c(0),
        c(0),
        r.n("ea"),
        r.n("la"),
        kept,
        pins.clone(),
    ));
    r.give_fact(np_fire(&key, rr, c(1), us, pins));
}

/// `recFire`, `| _ => .plain` of the outer match at `stripPis = none`, read as
/// `NpPiAll(type).n < mI` (N2 §0).
fn fire_fb_short(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    r.le(h.k, e.tgt);
    let [np, ds, res] = ["np", "ds", "res"].map(|name| r.n(name));
    r.need_fact(np_pi_all(e.ty, np.clone(), ds, res));
    r.lt(np, h.rec_prefix + e.n_idx);
    r.give_fact(np_fire(&key, rr, c(0), c(0), c(0)));
}

/// `recFire`, `| _ => .plain` of the outer match at `stripPis = some (_, body)` with `body` not
/// a `forallE`.
fn fire_fb_nopi(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    r.le(h.k, e.tgt);
    let [pre, body] = ["pre", "body"].map(|name| r.n(name));
    r.need_fact(np_strip(e.ty, h.rec_prefix + e.n_idx, pre, body.clone()));
    let node = expression(&mut r.s, &r.g, body);
    nonzero(r, node.kind - c(PI));
    r.give_fact(np_fire(&key, rr, c(0), c(0), c(0)));
}

/// `recFire`, `| _ => .plain` of the inner match: `dom.getAppFn` is not a constant.
fn fire_fb_nohead(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    r.le(h.k, e.tgt);
    let [pre, body, dom, head, args] = ["pre", "body", "dom", "head", "args"].map(|name| r.n(name));
    r.need_fact(np_strip(e.ty, h.rec_prefix + e.n_idx, pre, body.clone()));
    r.ex(body, PI, std::slice::from_ref(&dom));
    r.need(Bus::Spine, [dom, head.clone(), args]);
    let node = expression(&mut r.s, &r.g, head);
    nonzero(r, node.kind - c(CONST));
    r.give_fact(np_fire(&key, rr, c(0), c(0), c(0)));
}

/// `iotaFrame cv mI rP` (`IotaEq.lean:48–53`) with `motiveLevel?` (`:35–44`) at its `some`
/// cases: `(pre, rest) ← cv.type.stripPis rP`, `(doms, body) ← rest.stripPis (mI - rP + 1)`,
/// `body.getAppFn = .bvar k` with `nIdx + 1 ≤ k < nIdx + 1 + pre.length`, and
/// `(pre.getD (pre.length - 1 - (k - (nIdx + 1))) default).piResult = .sort u`.
fn frame(r: &mut Rule<'_>) {
    let key = key(r);
    let rr = r.n("r");
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let [pre, rest, doms, body, u, bh, bargs, k, d, dn, dds, dres] = [
        "pre", "rest", "doms", "body", "u", "bh", "bargs", "k", "d", "dn", "dds", "dres",
    ]
    .map(|name| r.n(name));
    let n_idx = e.n_idx;
    r.need_fact(np_strip(e.ty, h.rec_prefix, pre.clone(), rest.clone()));
    r.need_fact(np_strip(
        rest,
        n_idx.clone() + c(1),
        doms.clone(),
        body.clone(),
    ));
    r.need(Bus::Spine, [body.clone(), bh.clone(), bargs]);
    r.ex(bh, BVAR, std::slice::from_ref(&k));
    let length = len(r, pre.clone());
    r.le(n_idx.clone() + c(1), k.clone());
    r.lt(k.clone(), n_idx.clone() + c(1) + length.clone());
    r.need(
        Bus::Get,
        [pre.clone(), length - c(1) - (k - n_idx - c(1)), d.clone()],
    );
    r.need_fact(np_pi_all(d, dn, dds, dres.clone()));
    r.ex(dres, SORT, std::slice::from_ref(&u));
    r.give_fact(np_iota_frame(&key, rr, pre, doms, body, u));
}

/// `minorsOf pre mot` (`IotaEq.lean:90–95`) below position `0`: no position kept yet.
fn minors_nil(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, mot, acc] = ["r", "mot", "acc"].map(|name| r.n(name));
    let [snoc, ..] = r.ea(acc.clone());
    r.eq(snoc, c(0));
    r.give_fact(np_minors(&key, rr, mot, c(0), acc));
}

/// `minorsOf pre mot`, position `q` of `(List.range pre.length).filter fun q => match
/// ((pre.getD q default).piTele.2).getAppFn with | .bvar m => decide (mot < q) && m ==
/// (pre.getD q default).piTele.1 + (q - 1 - mot) | _ => false`: `hit` keeps `q` (the `bvar`
/// case, true), `miss` drops it (the `bvar` case, false), `other` drops it (`| _ => false`).
/// `piTele` is `piBinders` with the count (`NpPiAll`).
fn minors_step(r: &mut Rule<'_>, rule: &str) {
    let key = key(r);
    let [rr, mot, q, acc, pre, doms, body, u, d, n, ds, res, head, hargs] = [
        "r", "mot", "q", "acc", "pre", "doms", "body", "u", "d", "n", "ds", "res", "head", "hargs",
    ]
    .map(|name| r.n(name));
    r.need_fact(np_minors(
        &key,
        rr.clone(),
        mot.clone(),
        q.clone(),
        acc.clone(),
    ));
    r.need_fact(np_iota_frame(&key, rr.clone(), pre.clone(), doms, body, u));
    r.need(Bus::Get, [pre, q.clone(), d.clone()]);
    r.need_fact(np_pi_all(d, n.clone(), ds, res.clone()));
    r.need(Bus::Spine, [res, head.clone(), hargs]);
    let next = q.clone() + c(1);
    match rule {
        "np-iota-minors-hit" => {
            let [m, acc2, qv] = ["m", "acc2", "qv"].map(|name| r.n(name));
            r.ex(head, BVAR, std::slice::from_ref(&m));
            r.lt(mot.clone(), q.clone());
            r.eq(m, n + q.clone() - c(1) - mot.clone());
            r.ex(qv.clone(), BVAR, std::slice::from_ref(&q));
            r.array(false, acc2.clone(), acc, qv);
            r.give_fact(np_minors(&key, rr, mot, next, acc2));
        }
        "np-iota-minors-miss" => {
            let m = r.n("m");
            r.ex(head, BVAR, std::slice::from_ref(&m));
            // `decide (mot < q) && m == …` is false: `before` is `mot < q`.
            let before = bit(r, "before");
            let lt = r.s.and(r.g.clone(), before.clone());
            let ge = r.s.and(r.g.clone(), c(1) - before);
            r.s.lt(&lt, mot.clone(), q.clone());
            r.s.le(&ge, q.clone(), mot.clone());
            let same = r.s.is_zero(&r.g, m - (n + q - c(1) - mot.clone()));
            let both = r.s.and(lt, same);
            r.eq(both, c(0));
            r.give_fact(np_minors(&key, rr, mot, next, acc));
        }
        _ => {
            let node = expression(&mut r.s, &r.g, head);
            nonzero(r, node.kind - c(BVAR));
            r.give_fact(np_minors(&key, rr, mot, next, acc));
        }
    }
}

/// `iotaPartsOf cv mI rP i rl` (`IotaEq.lean:103–116`), its `some` case.
fn parts_of(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, i] = ["r", "i"].map(|name| r.n(name));
    let [_, nf, _, _] = rule_e(r, &key, rr.clone(), i.clone());
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let [pre, doms, body, u, bh, bargs, k, acc, qv, q, d, fd0, inner] = [
        "pre", "doms", "body", "u", "bh", "bargs", "k", "acc", "qv", "q", "d", "fd0", "inner",
    ]
    .map(|name| r.n(name));
    let [mdom, mh, margs, fd, n2, ds2, ib, ih, iargs, it, idx, m, pk, params] = [
        "mdom", "mh", "margs", "fd", "n2", "ds2", "ib", "ih", "iargs", "it", "idx", "m", "pk",
        "params",
    ]
    .map(|name| r.n(name));
    let rp = h.rec_prefix;
    let n_idx = e.n_idx;
    // `let (pre, doms, body, _) ← iotaFrame cv mI rP`.
    r.need_fact(np_iota_frame(
        &key,
        rr.clone(),
        pre.clone(),
        doms.clone(),
        body.clone(),
        u,
    ));
    // `let .bvar k := body.getAppFn | none`.
    r.need(Bus::Spine, [body, bh.clone(), bargs]);
    r.ex(bh, BVAR, std::slice::from_ref(&k));
    // `let q ← (minorsOf pre (rP + nIdx - k))[i]?`.
    let length = len(r, pre.clone());
    r.need_fact(np_minors(
        &key,
        rr.clone(),
        rp.clone() + n_idx.clone() - k,
        length,
        acc.clone(),
    ));
    r.need(Bus::Get, [acc, i.clone(), qv.clone()]);
    r.ex(qv, BVAR, std::slice::from_ref(&q));
    // `let (fd, inner) ← (pre.getD q default).stripPis nF`.
    r.need(Bus::Get, [pre, q.clone(), d.clone()]);
    r.need_fact(np_strip(d, nf.clone(), fd0.clone(), inner.clone()));
    // `let .const _ us := (doms.getD nIdx default).getAppFn | none`.
    r.need(Bus::Get, [doms, n_idx.clone(), mdom.clone()]);
    r.need(Bus::Spine, [mdom, mh.clone(), margs.clone()]);
    let us = r.n("us");
    let [_, levels, _] = r.ex(mh, CONST, &[]).fields;
    r.eq(levels, us.clone());
    // `fd.mapIdx (fun j d => d.liftLooseBVars (rP - q) j)`.
    let lift = rp - q;
    r.need_fact(np_map(
        c(3),
        lift.clone(),
        c(0),
        c(0),
        r.n("ea"),
        r.n("la"),
        fd0,
        fd.clone(),
    ));
    // `(inner.piTele.2.getAppArgs.take nIdx).map (fun a => (a.dropVars inner.piTele.1)
    // .liftLooseBVars (rP - q) nF)`.
    r.need_fact(np_pi_all(inner, n2.clone(), ds2, ib.clone()));
    r.need(Bus::Spine, [ib, ih, iargs.clone()]);
    r.need_fact(np_take(iargs, n_idx.clone(), it.clone()));
    r.need_fact(np_map(
        c(5),
        n2,
        lift,
        nf,
        r.n("ea"),
        r.n("la"),
        it,
        idx.clone(),
    ));
    // `(args.take (args.length - nIdx)).map (Expr.dropVars nIdx)`.
    let length = len(r, margs.clone());
    truncated_sub(r, m.clone(), length, n_idx.clone());
    r.need_fact(np_take(margs, m, pk.clone()));
    r.need_fact(np_map(
        c(4),
        n_idx,
        c(0),
        c(0),
        r.n("ea"),
        r.n("la"),
        pk,
        params.clone(),
    ));
    r.give_fact(np_parts_of(&key, rr, i, fd, idx, us, params));
}

/// `iotaPartsAt cvj cnP mI rP rl` (`IotaRead.lean:74–82`) at `rl.fire = recFire sh rc`, the
/// constructor `cvj` with `cnP` parameters read by `NpFCtor`. `ctorLevels` and `iotaParams`
/// (`:54–66`) split on the firing: `| .plain => ctorLps.map .param` with
/// `(List.range (min cnP rP)).map fun i => .bvar (rP - 1 - i)` (`nested = false`), and
/// `| .nested lvls pins` (`nested = true`). Under the guard `params.length = cnP`, the plain
/// parameters are `min cnP rP = cnP` variables, so `cnP ≤ rP`.
fn parts_at(r: &mut Rule<'_>, nested: bool) {
    let key = key(r);
    let [rr, i] = ["r", "i"].map(|name| r.n(name));
    let [ctor, nf, _, _] = rule_e(r, &key, rr.clone(), i.clone());
    let e = rec_e(r, &key, rr.clone());
    let h = hdr(r, &key);
    let [arity, ctype, cnp, cnf, ct, cpre, cbody, rev, inst, fd, concl, ch, cargs, idx] = [
        "arity", "ctype", "cnp", "cnf", "ct", "cpre", "cbody", "rev", "inst", "fd", "concl", "ch",
        "cargs", "idx",
    ]
    .map(|name| r.n(name));
    let rp = h.rec_prefix;
    let mi = rp.clone() + e.n_idx.clone();
    r.need_fact(np_fctor(
        &key,
        ctor,
        arity.clone(),
        ctype.clone(),
        cnp.clone(),
        cnf,
    ));
    let (lvls, params) = if nested {
        let [lvls, pins] = ["lvls", "pins"].map(|name| r.n(name));
        r.need_fact(np_fire(&key, rr.clone(), c(1), lvls.clone(), pins.clone()));
        (lvls, pins)
    } else {
        let [lv, ps] = ["lv", "ps"].map(|name| r.n(name));
        r.need_fact(np_fire(&key, rr.clone(), c(0), c(0), c(0)));
        // `cvj.levelParams.map .param`: `[param L, …]` of the constructor's arity.
        r.need(Bus::LevelParams, [lv.clone(), h.large]);
        let [_, _, _, count, _] = r.la(lv.clone());
        r.eq(count, arity);
        r.need_fact(np_bvar_seq(ps.clone(), rp.clone()));
        r.le(cnp.clone(), rp.clone());
        (lv, ps)
    };
    // `let (_, ctorBody) ← (cvj.type.instantiateLevelParams cvj.levelParams lvls).stripPis cnP`.
    r.need_fact(np_linst(ctype, lvls.clone(), ct.clone()));
    r.need_fact(np_strip(ct, cnp.clone(), cpre, cbody.clone()));
    // `let (fieldDoms, concl) ← (ctorBody.instantiateLift params.reverse).stripPis rl.nfields`.
    r.need(Bus::ArrayReverse, [params.clone(), rev.clone()]);
    r.need_fact(np_inst_lift(cbody, rev, c(0), inst.clone()));
    r.need_fact(np_strip(inst, nf, fd.clone(), concl.clone()));
    // `let indices := concl.getAppArgs.drop cnP`.
    r.need(Bus::Spine, [concl, ch, cargs.clone()]);
    r.need_fact(np_drop_l(cargs, cnp.clone(), idx.clone()));
    // `guard (params.length = cnP ∧ rP ≤ mI ∧ indices.length = mI - rP)`.
    let count = len(r, params.clone());
    r.eq(count, cnp);
    r.le(rp.clone(), mi.clone());
    let count = len(r, idx.clone());
    r.eq(count, mi - rp);
    r.give_fact(np_parts_at(&key, rr, i, fd, idx, lvls, params));
}

/// `listRel r` (`IotaRead.lean:161–164`) at `| [], [] => true`, over `as.drop j`, `bs.drop j`;
/// for `Expr.lvlEq` (`NpLvlEqL`) or `AnnotationEqAt` (`NpAnnL`, whose
/// `AnnotationListAt` (`NestedPublicReadings.lean:55–56`) asks for equal lengths and pointwise
/// `AnnotationEqAt`).
fn list_nil(r: &mut Rule<'_>, rule: &str) {
    let key = key(r);
    let [as_, bs, j] = ["as", "bs", "j"].map(|name| r.n(name));
    let count = len(r, as_.clone());
    r.eq(count, j.clone());
    let count = len(r, bs.clone());
    r.eq(count, j.clone());
    if rule == "np-iota-lvleql-nil" {
        r.give_fact(np_lvl_eq_l(&key, as_, bs, j));
    } else {
        r.give_fact(np_ann_l(&key, as_, bs, j));
    }
}

/// `listRel r`, `| a :: as, b :: bs => r a b && listRel r as bs`, at entry `j`, with
/// `r = Expr.lvlEq` (`NpLvlEq`).
fn lvleql_cons(r: &mut Rule<'_>) {
    let key = key(r);
    let [as_, bs, j, a, b] = ["as", "bs", "j", "a", "b"].map(|name| r.n(name));
    r.need_fact(np_lvl_eq_l(&key, as_.clone(), bs.clone(), j.clone() + c(1)));
    r.need(Bus::Get, [as_.clone(), j.clone(), a.clone()]);
    r.need(Bus::Get, [bs.clone(), j.clone(), b.clone()]);
    r.need_fact(np_lvl_eq(a, b));
    r.give_fact(np_lvl_eq_l(&key, as_, bs, j));
}

/// `AnnotationEqAt.levels` (`NestedPublicReadings.lean:44`): `s.lvlEq c = true`.
fn ann_levels(r: &mut Rule<'_>) {
    let key = key(r);
    let [h, s, cc] = ["h", "s", "c"].map(|name| r.n(name));
    r.need_fact(np_lvl_eq(s.clone(), cc.clone()));
    r.give_fact(np_ann_eq(&key, h, s, cc));
}

/// `AnnotationEqAt.unary` (`NestedPublicReadings.lean:45–47`): `c = .app (.const slot [u]) a`
/// with `annotations slot = some 1` and `AnnotationEqAt s a`; `.binary` (`:48–51`): `c = .app
/// (.app (.const slot [u]) a) x` with `annotations slot = some 2`. The role is `NpAnnRole`
/// (`rank(slot) < first` and the slot's pinned address, N2 §1.7).
fn ann_wrapped(r: &mut Rule<'_>, binary: bool) {
    let key = key(r);
    let [h, h2, s, cc, a, hd] = ["h", "h2", "s", "c", "a", "hd"].map(|name| r.n(name));
    let applied = if binary {
        let [x, f1] = ["x", "f1"].map(|name| r.n(name));
        r.ex(cc.clone(), APP, &[f1.clone(), x]);
        f1
    } else {
        cc.clone()
    };
    r.ex(applied, APP, &[hd.clone(), a.clone()]);
    let [slot, us, _] = r.ex(hd, CONST, &[]).fields;
    let [_, _, _, count, _] = r.la(us);
    r.eq(count, c(1));
    r.need_fact(np_ann_role(&key, slot, c(if binary { 2 } else { 1 })));
    r.need_fact(np_ann_eq(&key, h2.clone(), s.clone(), a));
    r.lt(h2, h.clone());
    r.give_fact(np_ann_eq(&key, h, s, cc));
}

/// `listRel`'s cons case for `AnnotationListAt`: entry `j` related by `AnnotationEqAt`.
fn annl_cons(r: &mut Rule<'_>) {
    let key = key(r);
    let [as_, bs, j, a, b, h] = ["as", "bs", "j", "a", "b", "h"].map(|name| r.n(name));
    r.need_fact(np_ann_l(&key, as_.clone(), bs.clone(), j.clone() + c(1)));
    r.need(Bus::Get, [as_.clone(), j.clone(), a.clone()]);
    r.need(Bus::Get, [bs.clone(), j.clone(), b.clone()]);
    r.need_fact(np_ann_eq(&key, h, a, b));
    r.give_fact(np_ann_l(&key, as_, bs, j));
}

/// `RulePartsAt annotations F rc.cvR rc.mI rc.rP i {rl with fire := recFire sh rc}`
/// (`NestedPublicReadings.lean:72–79`) with `IotaRelationAt` (`:64–69`): the two readings,
/// `find rl.ctor = some (.ctorInfo cvj np nf parent)` (`NpFCtor`), equal indices, levels and
/// parameters (ids), and `listRel lvlEq` of the field domains (`ann = 0`) or, at a plain
/// firing, `ParamsAnnotationAt` (`:58–62`) and `AnnotationListAt` of the field domains
/// (`ann = 1`).
fn iota_rule(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, i] = ["r", "i"].map(|name| r.n(name));
    let [ctor, _, _, _] = rule_e(r, &key, rr.clone(), i.clone());
    let [fd, idx, us, params, fd2, arity, ctype, cnp, cnf] = [
        "fd", "idx", "us", "params", "fd2", "arity", "ctype", "cnp", "cnf",
    ]
    .map(|name| r.n(name));
    r.need_fact(np_parts_of(
        &key,
        rr.clone(),
        i.clone(),
        fd.clone(),
        idx.clone(),
        us.clone(),
        params.clone(),
    ));
    r.need_fact(np_fctor(
        &key,
        ctor,
        arity.clone(),
        ctype.clone(),
        cnp.clone(),
        cnf,
    ));
    r.need_fact(np_parts_at(
        &key,
        rr.clone(),
        i.clone(),
        fd2.clone(),
        idx,
        us,
        params,
    ));
    let ann = bit(r, "ann");
    let ann = r.s.and(r.g.clone(), ann);
    let lvl = r.s.and(r.g.clone(), c(1) - ann.clone());
    // `listRel Expr.lvlEq minor.fieldDoms ctor.fieldDoms = true`.
    r.need_fact_when(np_lvl_eq_l(&key, fd.clone(), fd2.clone(), c(0)), lvl);
    // `rl.fire = .plain ∧ ParamsAnnotationAt … ∧ AnnotationListAt …`.
    let [slot, n_idx, tgt, n_rules, ty, cls, gty] =
        ["slot", "n_idx", "tgt", "n_rules", "ty", "cls", "gty"].map(|name| r.n(name));
    r.need_fact_when(
        np_rec_e(
            &key,
            rr.clone(),
            slot,
            n_idx,
            tgt,
            n_rules,
            ty.clone(),
            cls,
            gty,
        ),
        ann.clone(),
    );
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
    r.need_fact_when(
        np_hdr(
            &key,
            q,
            nu,
            n_p,
            large.clone(),
            k,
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
        ),
        ann.clone(),
    );
    r.need_fact_when(np_fire(&key, rr.clone(), c(0), c(0), c(0)), ann.clone());
    let [rd, rest, lv, ct, pd, pp] = ["rd", "rr", "lv", "ct", "pd", "pp"].map(|name| r.n(name));
    // `cv.type.stripPis cnP = some (rd, r)`.
    r.need_fact_when(np_strip(ty, cnp.clone(), rd.clone(), rest), ann.clone());
    // `(cvj.type.instantiateLevelParams cvj.levelParams (rl.ctorLevels cvj.levelParams))
    // .stripPis cnP = some (pd, p)`, with plain `ctorLevels` `[param L, …]` of the arity.
    r.s.lookup(Bus::LevelParams, [lv.clone(), large], ann.clone());
    let [_, _, _, count, _] = r.la(lv.clone());
    r.s.eq(ann.clone(), count, arity);
    r.need_fact_when(np_linst(ctype, lv, ct.clone()), ann.clone());
    r.need_fact_when(np_strip(ct, cnp, pd.clone(), pp), ann.clone());
    r.need_fact_when(np_ann_l(&key, rd, pd, c(0)), ann.clone());
    r.need_fact_when(np_ann_l(&key, fd, fd2, c(0)), ann);
    r.give_fact(np_iota(&key, rr, i));
}

/// The loop over the stream recursors' rules (C48): nothing done yet.
fn iotaall_nil(r: &mut Rule<'_>) {
    let key = key(r);
    r.give_fact(np_iota_all(&key, c(0), c(0)));
}

/// The loop: rule `i` of recursor `r` reads.
fn iotaall_step(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, i] = ["r", "i"].map(|name| r.n(name));
    r.need_fact(np_iota_all(&key, rr.clone(), i.clone()));
    r.need_fact(np_iota(&key, rr.clone(), i.clone()));
    r.give_fact(np_iota_all(&key, rr, i + c(1)));
}

/// The loop: every rule of recursor `r` reads; advance to the next recursor.
fn iotaall_next(r: &mut Rule<'_>) {
    let key = key(r);
    let [rr, i] = ["r", "i"].map(|name| r.n(name));
    let e = rec_e(r, &key, rr.clone());
    r.need_fact(np_iota_all(&key, rr.clone(), i.clone()));
    r.eq(i, e.n_rules);
    r.give_fact(np_iota_all(&key, rr + c(1), c(0)));
}
