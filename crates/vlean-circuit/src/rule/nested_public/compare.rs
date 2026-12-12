//! The `compare` rules of the nested public certificate (`docs/nested-public/compare.md`): the Lean
//! rule's positive comparisons (`docs/nested-public/contract.md` §1.9), one rule per constructor of
//! `CompareDerivation`, `TelescopeComparison`, `ScalarCompare`, `LevelShape` and `LambdaTeleAt`,
//! and per disjunct of `CompareAt` and `StreamCompareAt`. Every recursive premise is read at a
//! height below the row's.

use super::contract::*;
use super::infer::{below, bundle, key};
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-compare-cmp-scalar" => cmp_scalar(r),
        "np-compare-cmp-pi" => cmp_pi(r),
        "np-compare-tele-next" => tele_next(r),
        "np-compare-tele-last" => tele_last(r),
        "np-compare-scalar-levels" => scalar_levels(r),
        "np-compare-scalar-wrapper" => scalar_wrapper(r, false, false),
        "np-compare-scalar-wrapper-rev" => scalar_wrapper(r, true, false),
        "np-compare-scalar-wrapper-alias" => scalar_wrapper(r, false, true),
        "np-compare-scalar-wrapper-alias-rev" => scalar_wrapper(r, true, true),
        "np-compare-scalar-alias" => scalar_alias(r, false),
        "np-compare-scalar-alias-rev" => scalar_alias(r, true),
        "np-compare-scalar-head-left" => scalar_head(r, false),
        "np-compare-scalar-head-right" => scalar_head(r, true),
        "np-compare-ls-refl" => ls_refl(r),
        "np-compare-ls-sort" => ls_sort(r),
        "np-compare-ls-pi" => ls_pi(r),
        "np-compare-at" => at(r),
        "np-compare-stream-cmp" => stream_cmp(r),
        "np-compare-stream-lam" => stream_lam(r),
        "np-compare-lam-peel" => lam_peel(r),
        "np-compare-lam-stop" => lam_stop(r),
        _ => unreachable!("{rule} has no compare implementation"),
    }
}

/// The circuit's bound on a comparison derivation and on a `λ` telescope (`comparisonLimit`).
const COMPARISON_LIMIT: u32 = 4096;

/// `nil` is the empty expression array.
fn empty(r: &mut Rule<'_>, nil: E) {
    let [snoc, ..] = r.ea(nil);
    r.eq(snoc, c(0));
}

/// `.fvar depth (t.instantiateList fvs) :: fvs`: the domain `t` opened over `fvs` (field
/// `opened`), the fresh variable `fv = fvar(d, opened)`, `one = [fv]` and `out = one ++ fvs`
/// (`docs/nested-public/contract.md` §0 "Lists").
fn open_cons(r: &mut Rule<'_>, t: E, fvs: E) -> (E, E) {
    let [d, opened, fv, nil, one, out] =
        ["d", "opened", "fv", "nil", "one", "fvs_prime"].map(|name| r.n(name));
    r.need_fact(np_inst_l(t, fvs.clone(), c(0), opened.clone()));
    r.ex(fv.clone(), FVAR, &[d, opened.clone()]);
    empty(r, nil.clone());
    r.array(false, one.clone(), nil, fv);
    r.need(Bus::Concat, [one, fvs, out.clone()]);
    (opened, out)
}

/// `n`, at least 1, and `n − 1`.
fn pred(r: &mut Rule<'_>, name: &str) -> (E, E) {
    let n = r.n(name);
    r.lt(c(0), n.clone());
    (n.clone(), n - c(1))
}

/// `CompareDerivation.scalar`: `ScalarCompare a b → CompareDerivation fuel depth a b`.
fn cmp_scalar(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, fuel, d, x, y] = ["b", "h", "fuel", "d", "x", "y"].map(|name| r.n(name));
    let h_s = below(r, "h_s");
    r.need_fact(np_scalar(&k, b.clone(), h_s, x.clone(), y.clone()));
    r.give_fact(np_cmp(&k, b, h, fuel, d, x, y));
}

/// `CompareDerivation.pi`: `TelescopeComparison fuel depth [] a b a' b' →
/// CompareDerivation (fuel + 1) depth (.forallE a b) (.forallE a' b')`; the row's `fuel` is the
/// conclusion's `fuel + 1`.
fn cmp_pi(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, x, y, a, bx, a2, by, nil] =
        ["b", "h", "d", "x", "y", "a", "bx", "a2", "by", "nil"].map(|name| r.n(name));
    let (fuel, rest) = pred(r, "fuel");
    let h_t = below(r, "h_t");
    r.ex(x.clone(), PI, &[a.clone(), bx.clone()]);
    r.ex(y.clone(), PI, &[a2.clone(), by.clone()]);
    empty(r, nil.clone());
    r.need_fact(np_tele(
        &k,
        b.clone(),
        h_t,
        rest,
        d.clone(),
        nil,
        a,
        bx,
        a2,
        by,
    ));
    r.give_fact(np_cmp(&k, b, h, fuel, d, x, y));
}

/// The domain comparison of both telescope rules: `CompareDerivation fuel depth
/// (a.instantiateList fvs) (a'.instantiateList fvs)` at height `h_d`; returns `a'` opened.
fn tele_domain(r: &mut Rule<'_>, fuel: E) -> (E, E) {
    let k = key(r);
    let [b, d, fvs, a, a2, left] = ["b", "d", "fvs", "a", "a2", "left"].map(|name| r.n(name));
    let h_d = below(r, "h_d");
    r.need_fact(np_inst_l(a, fvs.clone(), c(0), left.clone()));
    let (opened, out) = open_cons(r, a2, fvs);
    r.need_fact(np_cmp(&k, b, h_d, fuel, d, left, opened.clone()));
    (opened, out)
}

/// `TelescopeComparison.next`: `CompareDerivation (fuel + 1) depth (a.instantiateList fvs)
/// (a'.instantiateList fvs)` and `TelescopeComparison fuel (depth + 1) (.fvar depth
/// (a'.instantiateList fvs) :: fvs) t b t' b'` give `TelescopeComparison (fuel + 1) depth fvs a
/// (.forallE t b) a' (.forallE t' b')`.
fn tele_next(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, fvs, a, x, a2, y, t, bx, t2, by] = [
        "b", "h", "d", "fvs", "a", "x", "a2", "y", "t", "bx", "t2", "by",
    ]
    .map(|name| r.n(name));
    let (fuel, rest) = pred(r, "fuel");
    let h_r = below(r, "h_r");
    r.ex(x.clone(), PI, &[t.clone(), bx.clone()]);
    r.ex(y.clone(), PI, &[t2.clone(), by.clone()]);
    let (_, out) = tele_domain(r, fuel.clone());
    let deeper = d.clone() + c(1);
    r.need_fact(np_tele(
        &k,
        b.clone(),
        h_r,
        rest,
        deeper,
        out,
        t,
        bx,
        t2,
        by,
    ));
    r.give_fact(np_tele(&k, b, h, fuel, d, fvs, a, x, a2, y));
}

/// `TelescopeComparison.last`: the domain at `fuel`, the terminal guard (`b` and `b'` are not
/// both `∀`s), and `CompareDerivation fuel (depth + 1)` of `b` and `b'` opened over `.fvar depth
/// (a'.instantiateList fvs) :: fvs`.
fn tele_last(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, fuel, d, fvs, a, x, a2, y, ox, oy] = [
        "b", "h", "fuel", "d", "fvs", "a", "x", "a2", "y", "ox", "oy",
    ]
    .map(|name| r.n(name));
    let h_b = below(r, "h_b");
    let (_, out) = tele_domain(r, fuel.clone());
    not_both(r, x.clone(), y.clone(), PI);
    r.need_fact(np_inst_l(x.clone(), out.clone(), c(0), ox.clone()));
    r.need_fact(np_inst_l(y.clone(), out, c(0), oy.clone()));
    r.need_fact(np_cmp(
        &k,
        b.clone(),
        h_b,
        fuel.clone(),
        d.clone() + c(1),
        ox,
        oy,
    ));
    r.give_fact(np_tele(&k, b, h, fuel, d, fvs, a, x, a2, y));
}

/// The terminal guard `match x, y with | kind _ _, kind _ _ => false | _, _ => true`: the two
/// nodes are not both of `kind`, read from their records.
fn not_both(r: &mut Rule<'_>, x: E, y: E, kind: u32) {
    let kx = expression(&mut r.s, &r.g, x).kind;
    let ky = expression(&mut r.s, &r.g, y).kind;
    let px = r.s.is_zero(&r.g, kx - c(kind));
    let py = r.s.is_zero(&r.g, ky - c(kind));
    let both = r.s.and(px, py);
    r.eq(both, c(0));
}

/// The `NpScalar` conclusion `(x, y)` of the row.
fn give_scalar(r: &mut Rule<'_>, x: E, y: E) {
    let k = key(r);
    let [b, h] = ["b", "h"].map(|name| r.n(name));
    r.give_fact(np_scalar(&k, b, h, x, y));
}

/// `ScalarCompare.levels`: `LevelShape a b → ScalarCompare a b`.
fn scalar_levels(r: &mut Rule<'_>) {
    let [x, y] = ["x", "y"].map(|name| r.n(name));
    r.need_fact(np_ls(x.clone(), y.clone()));
    give_scalar(r, x, y);
}

/// `ScalarCompare.wrapper` (`rev = false`: `type` against `wrapperApp c level type value`) and
/// `ScalarCompare.wrapperRev` (`rev = true`: the other way): `WrapperAt view c u second`, that is
/// `view.find? c = some (.defnInfo cv (.lam (.sort (.param u)) (.lam second (.bvar 1))) hint)`
/// with `cv.levelParams = [u]` (arity 1; `u` is the raw parameter 0) and `cv.type = .forallE a
/// (.forallE b (.sort v))`, and `EncodedRigid stage ps type`.
/// `wrapperAlias` and `wrapperAliasRev` instead require `type = .const alias []`,
/// `ValueAliasAt view alias body` and `EncodedRigid stage ps body`.
fn scalar_wrapper(r: &mut Rule<'_>, rev: bool, alias: bool) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [ty, value, slot, us, nil, level, head, partial, wrapped] = [
        "type", "value", "c", "us", "nil", "level", "head", "partial", "wrapped",
    ]
    .map(|name| r.n(name));
    let [lvl, cty, cvalue, a, pb, bb, sv, v, su, pu, inner, second, b1] = [
        "lvl", "ctype", "cvalue", "a", "pb", "bb", "sv", "v", "su", "pu", "inner", "second", "b1",
    ]
    .map(|name| r.n(name));
    r.ex(wrapped.clone(), APP, &[partial.clone(), value]);
    r.ex(partial, APP, &[head.clone(), ty.clone()]);
    r.ex(head, CONST, &[slot.clone(), us.clone()]);
    let [snoc, prefix, entry, _, _] = r.la(us);
    r.eq(snoc, c(1));
    r.eq(prefix, nil.clone());
    r.eq(entry, level);
    let [nil_snoc, ..] = r.la(nil.clone());
    r.eq(nil_snoc, c(0));
    r.le(lvl.clone(), stage.clone());
    r.need_fact(np_view_defn(
        &k,
        lvl,
        slot,
        c(1),
        cty.clone(),
        cvalue.clone(),
    ));
    r.ex(cvalue, LAM, &[su.clone(), inner.clone()]);
    r.ex(su, SORT, std::slice::from_ref(&pu));
    r.lev(pu, PARAM, &[c(0)]);
    r.ex(inner, LAM, &[second, b1.clone()]);
    r.ex(b1, BVAR, &[c(1)]);
    r.ex(cty, PI, &[a, pb.clone()]);
    r.ex(pb, PI, &[bb, sv.clone()]);
    r.ex(sv, SORT, &[v]);
    let target = if alias {
        let [slot, lvl, cty, u, body] =
            ["alias", "alias_lvl", "alias_type", "alias_sort", "body"].map(|name| r.n(name));
        r.ex(ty.clone(), CONST, &[slot.clone(), nil]);
        r.le(lvl.clone(), stage.clone());
        r.need_fact(np_view_defn(&k, lvl, slot, c(0), cty.clone(), body.clone()));
        r.ex(cty, SORT, &[u]);
        body
    } else {
        ty.clone()
    };
    r.need_fact(np_rigid(&k, stage, ps, target));
    if rev {
        give_scalar(r, wrapped, ty);
    } else {
        give_scalar(r, ty, wrapped);
    }
}

/// `ScalarCompare.alias` (`rev = false`: `.const c []` against `type`) and
/// `ScalarCompare.aliasRev` (`rev = true`): `ValueAliasAt view c type`, that is `view.find? c =
/// some (.defnInfo cv type hint)` with `cv.levelParams = []` (arity 0) and `cv.type = .sort u`,
/// and `EncodedRigid stage ps type`.
fn scalar_alias(r: &mut Rule<'_>, rev: bool) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [ty, slot, nil, cnst, lvl, cty, u] =
        ["type", "c", "nil", "cnst", "lvl", "ctype", "u"].map(|name| r.n(name));
    r.ex(cnst.clone(), CONST, &[slot.clone(), nil.clone()]);
    let [snoc, ..] = r.la(nil);
    r.eq(snoc, c(0));
    r.le(lvl.clone(), stage.clone());
    r.need_fact(np_view_defn(&k, lvl, slot, c(0), cty.clone(), ty.clone()));
    r.ex(cty, SORT, &[u]);
    r.need_fact(np_rigid(&k, stage, ps, ty.clone()));
    if rev {
        give_scalar(r, ty, cnst);
    } else {
        give_scalar(r, cnst, ty);
    }
}

/// `ScalarCompare.head`: `EncodedRigid stage ps type`, `HeadReduction a type`,
/// `HeadReduction b type` and `(nonProofHead view a || nonProofHead view b) = true`, one rule per
/// arm of `Bool.or`: `true || _ = true` (`right = false`: `nonProofHead view a = true`) and
/// `false || b = b` (`right = true`: `nonProofHead view a = false` and `nonProofHead view b =
/// true`).
fn scalar_head(r: &mut Rule<'_>, right: bool) {
    let (stage, ps) = bundle(r);
    let k = key(r);
    let [b, x, y, ty] = ["b", "x", "y", "type"].map(|name| r.n(name));
    let [h_x, h_y] = ["h_x", "h_y"].map(|name| below(r, name));
    r.need_fact(np_rigid(&k, stage, ps, ty.clone()));
    r.need_fact(np_hr(h_x, x.clone(), ty.clone()));
    r.need_fact(np_hr(h_y, y.clone(), ty));
    if right {
        r.need_fact(np_non_proof(&k, b.clone(), x.clone(), c(0)));
        r.need_fact(np_non_proof(&k, b, y.clone(), c(1)));
    } else {
        r.need_fact(np_non_proof(&k, b, x.clone(), c(1)));
    }
    give_scalar(r, x, y);
}

/// `LevelShape.refl`: `LevelShape e e`.
fn ls_refl(r: &mut Rule<'_>) {
    let e = r.n("e");
    r.give_fact(np_ls(e.clone(), e));
}

/// `LevelShape.sort`: `Level.isEquiv u v = some true → LevelShape (.sort u) (.sort v)`.
fn ls_sort(r: &mut Rule<'_>) {
    let [x, y, u, v] = ["x", "y", "u", "v"].map(|name| r.n(name));
    r.ex(x.clone(), SORT, std::slice::from_ref(&u));
    r.ex(y.clone(), SORT, std::slice::from_ref(&v));
    r.need_fact(cl_eq(u, v, c(2)));
    r.give_fact(np_ls(x, y));
}

/// `LevelShape.pi`: `LevelShape a a' → LevelShape b b' → LevelShape (.forallE a b)
/// (.forallE a' b')`.
fn ls_pi(r: &mut Rule<'_>) {
    let [x, y, a, bx, a2, by] = ["x", "y", "a", "bx", "a2", "by"].map(|name| r.n(name));
    r.ex(x.clone(), PI, &[a.clone(), bx.clone()]);
    r.ex(y.clone(), PI, &[a2.clone(), by.clone()]);
    r.need_fact(np_ls(a, a2));
    r.need_fact(np_ls(bx, by));
    r.give_fact(np_ls(x, y));
}

/// `CompareAt depth a b := ∃ fuel, fuel ≤ comparisonLimit ∧ CompareDerivation fuel depth a b`.
fn at(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h_c, fuel, d, x, y] = ["b", "h_c", "fuel", "d", "x", "y"].map(|name| r.n(name));
    r.le(fuel.clone(), c(COMPARISON_LIMIT));
    r.need_fact(np_cmp(
        &k,
        b.clone(),
        h_c,
        fuel,
        d.clone(),
        x.clone(),
        y.clone(),
    ));
    r.give_fact(np_cmp_at(&k, b, d, x, y));
}

/// `StreamCompareAt`, first disjunct: `CompareAt depth a b`.
fn stream_cmp(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, x, y] = ["b", "h", "d", "x", "y"].map(|name| r.n(name));
    r.need_fact(np_cmp_at(&k, b.clone(), d.clone(), x.clone(), y.clone()));
    r.give_fact(np_stream(&k, b, h, d, x, y));
}

/// `StreamCompareAt`, second disjunct: `n ≤ comparisonLimit`, `a = .lam t x`, `b = .lam t' x'`
/// and `LambdaTeleAt n depth [] t x t' x'`.
fn stream_lam(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, x, y, n, t, xb, t2, yb, nil] =
        ["b", "h", "d", "x", "y", "n", "t", "xb", "t2", "yb", "nil"].map(|name| r.n(name));
    let h_l = below(r, "h_l");
    r.le(n.clone(), c(COMPARISON_LIMIT));
    r.ex(x.clone(), LAM, &[t.clone(), xb.clone()]);
    r.ex(y.clone(), LAM, &[t2.clone(), yb.clone()]);
    empty(r, nil.clone());
    r.need_fact(np_lam_tele(
        &k,
        b.clone(),
        h_l,
        n,
        d.clone(),
        nil,
        t,
        xb,
        t2,
        yb,
    ));
    r.give_fact(np_stream(&k, b, h, d, x, y));
}

/// The domain comparison of both `λ` telescope rules: `CompareAt depth (t₁.instantiateList fvs)
/// (t₂.instantiateList fvs)`; returns `.fvar depth (t₂.instantiateList fvs) :: fvs`.
fn lam_domain(r: &mut Rule<'_>) -> E {
    let k = key(r);
    let [b, d, fvs, t1, t2, left] = ["b", "d", "fvs", "t1", "t2", "left"].map(|name| r.n(name));
    r.need_fact(np_inst_l(t1, fvs.clone(), c(0), left.clone()));
    let (opened, out) = open_cons(r, t2, fvs);
    r.need_fact(np_cmp_at(&k, b, d, left, opened));
    out
}

/// `LambdaTeleAt.peel`: the domains compared, and `LambdaTeleAt n (depth + 1) (.fvar depth
/// (t₂.instantiateList fvs) :: fvs) a c a' c'` give `LambdaTeleAt (n + 1) depth fvs t₁ (.lam a c)
/// t₂ (.lam a' c')`; the row's `n` is the conclusion's `n + 1`.
fn lam_peel(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, fvs, t1, x, t2, y, a, cx, a2, cy] = [
        "b", "h", "d", "fvs", "t1", "x", "t2", "y", "a", "cx", "a2", "cy",
    ]
    .map(|name| r.n(name));
    let (n, rest) = pred(r, "n");
    let h_r = below(r, "h_r");
    r.ex(x.clone(), LAM, &[a.clone(), cx.clone()]);
    r.ex(y.clone(), LAM, &[a2.clone(), cy.clone()]);
    let out = lam_domain(r);
    let deeper = d.clone() + c(1);
    r.need_fact(np_lam_tele(
        &k,
        b.clone(),
        h_r,
        rest,
        deeper,
        out,
        a,
        cx,
        a2,
        cy,
    ));
    r.give_fact(np_lam_tele(&k, b, h, n, d, fvs, t1, x, t2, y));
}

/// `LambdaTeleAt.stop`: the domains compared, the terminal guard (`b₁` and `b₂` are not both
/// `λ`s), the opened bodies equal (one id `body`), and `InferAt (depth + 1) body ty`.
fn lam_stop(r: &mut Rule<'_>) {
    let k = key(r);
    let [b, h, d, fvs, t1, x, t2, y, body, ty] =
        ["b", "h", "d", "fvs", "t1", "x", "t2", "y", "body", "ty"].map(|name| r.n(name));
    let h_i = below(r, "h_i");
    let out = lam_domain(r);
    not_both(r, x.clone(), y.clone(), LAM);
    r.need_fact(np_inst_l(x.clone(), out.clone(), c(0), body.clone()));
    r.need_fact(np_inst_l(y.clone(), out, c(0), body.clone()));
    r.need_fact(np_infer(&k, b.clone(), h_i, d.clone() + c(1), body, ty));
    r.give_fact(np_lam_tele(&k, b, h, c(0), d, fvs, t1, x, t2, y));
}
