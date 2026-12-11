//! The `apart` rules of the nested public certificate (`docs/nested-public/apart.md`): rigid
//! apartness of class keys at the ctorRow bundle (`docs/nested-public/contract.md` §1.12), one rule
//! per constructor of the judgments of `fv/Spec/Rules/Families/NestedPublicApartness.lean` and of
//! `KeyApartAt`, `ParamsApartAt` and `ParamApartAt` (`NestedPublicSelection.lean`).

use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

/// The ctorRow bundle (`docs/nested-public/contract.md` §0): `b = 2`, `stage(b) = 2`.
const CTOR_ROW: u32 = 2;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-apart-key-lv" => key_lv(r),
        "np-apart-key-params" => key_params(r),
        "np-apart-params-here" => params_here(r),
        "np-apart-params-skip" => params_skip(r),
        "np-apart-params-shortl" => params_short(r, true),
        "np-apart-params-shortr" => params_short(r, false),
        "np-apart-param-open-abvar" => param_open(r, 0),
        "np-apart-param-open-bbvar" => param_open(r, 1),
        "np-apart-param-open-afvar" => param_open(r, 2),
        "np-apart-param-open-bfvar" => param_open(r, 3),
        "np-apart-param-rigid" => param_rigid(r),
        "np-apart-at-direct" => at_direct(r),
        "np-apart-at-spine" => at_spine(r),
        "np-apart-at-heads" => at_heads(r),
        "np-apart-args-here" => args_here(r),
        "np-apart-args-skip" => args_skip(r),
        "np-apart-pair-left" => pair(r, false),
        "np-apart-pair-right" => pair(r, true),
        "np-apart-headsat-left" => heads_at(r, false),
        "np-apart-headsat-right" => heads_at(r, true),
        "np-apart-headdata" => head_data(r),
        "np-apart-direct-fvars" => direct_fvars(r),
        "np-apart-direct-consts" => direct_consts(r),
        "np-apart-direct-fvar-const" => direct_shape(r, FVAR, CONST),
        "np-apart-direct-const-fvar" => direct_shape(r, CONST, FVAR),
        "np-apart-direct-fvar-app" => direct_shape(r, FVAR, APP),
        "np-apart-direct-app-fvar" => direct_shape(r, APP, FVAR),
        "np-apart-direct-const-app" => direct_shape(r, CONST, APP),
        "np-apart-direct-app-const" => direct_shape(r, APP, CONST),
        "np-apart-direct-lengths" => direct_lengths(r),
        "np-apart-inert-fvar" => inert_fvar(r),
        "np-apart-inert-family" => inert_family(r),
        "np-apart-inert-app" => inert_app(r),
        _ => unreachable!("{rule} has no apart implementation"),
    }
}

/// The certificate key `(block, first)` of the row.
pub(super) fn key(r: &Rule<'_>) -> Key {
    [r.n("block"), r.n("first")]
}

/// The header arrays of the row's key (`NpHdrA`, fields named as the bus fields).
pub(super) struct HdrA {
    pub params: E,
    pub t_holes: E,
    pub sh_lv: E,
    pub names: E,
}

/// Read `NpHdrA(K, …)` from the row's fields.
pub(super) fn hdr_a(r: &mut Rule<'_>, k: &Key) -> HdrA {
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
    .map(|key| r.n(key));
    r.need_fact(np_hdr_a(
        k,
        params.clone(),
        holes,
        t_holes.clone(),
        phs,
        chs,
        id_lv,
        sh_lv.clone(),
        rec_lv,
        elim,
        names.clone(),
        recs,
        apps,
    ));
    HdrA {
        params,
        t_holes,
        sh_lv,
        names,
    }
}

/// A class row `NpCls(K, c, …)` (`M = Ms[c]`, `Ms = w.classes`).
pub(super) struct Cls {
    pub ind: E,
    pub lvls: E,
    pub ds: E,
    pub n_pc: E,
    pub n_ctors: E,
}

/// Read `NpCls(K, c, …)` for the class `c`, from the fields `{prefix}ind`, `{prefix}m_lvls`,
/// `{prefix}m_ds`, `{prefix}n_pc`, `{prefix}n_idx`, `{prefix}member`, `{prefix}n_ctors`,
/// `{prefix}former_ty`.
pub(super) fn cls_of(r: &mut Rule<'_>, k: &Key, c_: E, prefix: &str) -> Cls {
    let [ind, lvls, ds, n_pc, n_idx, member, n_ctors, former_ty] = [
        "ind",
        "m_lvls",
        "m_ds",
        "n_pc",
        "n_idx",
        "member",
        "n_ctors",
        "former_ty",
    ]
    .map(|key| r.n(&format!("{prefix}{key}")));
    r.need_fact(np_cls(
        k,
        c_,
        ind.clone(),
        lvls.clone(),
        ds.clone(),
        n_pc.clone(),
        n_idx,
        member,
        n_ctors.clone(),
        former_ty,
    ));
    Cls {
        ind,
        lvls,
        ds,
        n_pc,
        n_ctors,
    }
}

/// Read `NpCls(K, c, …)` for the row's class `c`; returns `(M.lvls, M.ds)`.
pub(super) fn cls(r: &mut Rule<'_>, k: &Key) -> (E, E) {
    let c_ = r.n("c");
    let m = cls_of(r, k, c_, "");
    (m.lvls, m.ds)
}

/// The length of the expression array `a` (store record).
pub(super) fn len(r: &mut Rule<'_>, a: E) -> E {
    r.ea(a)[3].clone()
}

/// `KeyApartAt … M us ds`, left disjunct: `Level.isEquivList M.lvls us = some false`
/// (`NestedPublicSelection.lean:46`).
fn key_lv(r: &mut Rule<'_>) {
    let k = key(r);
    let (us, ds) = (r.n("us"), r.n("ds"));
    let (lvls, _) = cls(r, &k);
    r.need_fact(cl_eq_l(lvls, us.clone(), c(0), c(1)));
    r.give_fact(np_key_apart(&k, r.n("c"), us, ds));
}

/// `KeyApartAt … M us ds`, right disjunct: `isEquivList M.lvls us = some true ∧ ParamsApartAt …
/// (targetAbs memberNames (lps.map param) (targetHoles formerTys |M.pfvs|)) M.pfvs
/// (|M.pfvs| + |formerTys|) M.ds ds` (`NestedPublicSelection.lean:47–50`), with
/// `M.pfvs = params` and `targetHoles formerTys |params| = tHoles`.
fn key_params(r: &mut Rule<'_>) {
    let k = key(r);
    let (us, ds, h) = (r.n("us"), r.n("ds"), r.n("h"));
    let (lvls, m_ds) = cls(r, &k);
    r.need_fact(cl_eq_l(lvls, us.clone(), c(0), c(2)));
    let hdr = hdr_a(r, &k);
    let depth = len(r, hdr.params) + len(r, hdr.t_holes);
    r.need_fact(np_params_apart(&k, h, depth, m_ds, ds.clone(), c(0)));
    r.give_fact(np_key_apart(&k, r.n("c"), us, ds));
}

/// The fields `as.drop j = a :: _`, `bs.drop j = b :: _` of a cons case.
fn heads_of(r: &mut Rule<'_>) -> [E; 5] {
    let [as_, bs, j, a, b] = ["as", "bs", "j", "a", "b"].map(|key| r.n(key));
    r.need(Bus::Get, [as_.clone(), j.clone(), a.clone()]);
    r.need(Bus::Get, [bs.clone(), j.clone(), b.clone()]);
    [as_, bs, j, a, b]
}

/// `ParamsApartAt.here (apart : ParamApartAt … a b) : ParamsApartAt … (a :: as) (b :: bs)`.
fn params_here(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, h2, d] = ["h", "h_prime", "d"].map(|key| r.n(key));
    let [as_, bs, j, a, b] = heads_of(r);
    r.lt(h2.clone(), h.clone());
    r.need_fact(np_param_apart(&k, h2, d.clone(), a, b));
    r.give_fact(np_params_apart(&k, h, d, as_, bs, j));
}

/// `ParamsApartAt.skip (same : ParamPairLit view absM pfvs a b) (rest : ParamsApartAt … as bs)`.
fn params_skip(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, h2, d] = ["h", "h_prime", "d"].map(|key| r.n(key));
    let [as_, bs, j, a, b] = heads_of(r);
    r.need_fact(np_pair_lit(&k, a, b));
    r.lt(h2.clone(), h.clone());
    r.need_fact(np_params_apart(
        &k,
        h2,
        d.clone(),
        as_.clone(),
        bs.clone(),
        j.clone() + c(1),
    ));
    r.give_fact(np_params_apart(&k, h, d, as_, bs, j));
}

/// `ParamsApartAt.shortL : … [] (b :: bs)` and `ParamsApartAt.shortR : … (a :: as) []`, over
/// `drop j`: the empty side has `|·| ≤ j` (`drop j = []`), the other has its head at `j`
/// (`Get`, the index form of `b :: bs`).
fn params_short(r: &mut Rule<'_>, left: bool) {
    let k = key(r);
    let [h, d, as_, bs, j] = ["h", "d", "as", "bs", "j"].map(|key| r.n(key));
    let (empty, other) = if left {
        (as_.clone(), bs.clone())
    } else {
        (bs.clone(), as_.clone())
    };
    let le = len(r, empty);
    r.le(le, j.clone());
    let x = r.n(if left { "b" } else { "a" });
    r.need(Bus::Get, [other, j.clone(), x]);
    r.give_fact(np_params_apart(&k, h, d, as_, bs, j));
}

/// `(a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ n) && decide (b.fvarB ≤ n)) = false`:
/// the field `w` names the conjunct that fails: 0 `a.bvarB ≠ 0`, 1 `b.bvarB ≠ 0`, 2 `a.fvarB >
/// n`, 3 `b.fvarB > n`.
pub(super) fn scope_fails(r: &mut Rule<'_>, a: E, b: E, n: E) {
    let w = r.n("w");
    let (ea, eb) = (expression(&mut r.s, &r.g, a), expression(&mut r.s, &r.g, b));
    let g = r.g.clone();
    let z = [0, 1, 2, 3].map(|i| r.s.is_zero(&g, w.clone() - c(i)));
    r.eq(z.iter().fold(c(0), |acc, zi| acc + zi.clone()), c(1));
    let lo = r.s.and(z[2].clone() + z[3].clone(), n);
    let hi = [ea.lbr, eb.lbr, ea.fvb, eb.fvb]
        .into_iter()
        .zip(z)
        .fold(c(0), |acc, (bound, zi)| acc + r.s.and(zi, bound));
    r.lt(lo, hi);
}

/// `a.bvarB = 0 ∧ b.bvarB = 0 ∧ a.fvarB ≤ n ∧ b.fvarB ≤ n`.
pub(super) fn scope_holds(r: &mut Rule<'_>, a: E, b: E, n: E) {
    for e in [a, b] {
        let node = expression(&mut r.s, &r.g, e);
        r.eq(node.lbr, c(0));
        r.le(node.fvb, n.clone());
    }
}

/// `targetCanonParams params e = canon` and `targetAbs names shLv tHoles canon = image`
/// (`absM (targetCanonParams pfvs e)` with `pfvs = params`).
pub(super) fn abs_canon(r: &mut Rule<'_>, hdr: &HdrA, e: E, canon: E, image: E) {
    r.need_fact(np_rep_f(e, hdr.params.clone(), canon.clone()));
    r.need_fact(np_rep_const(
        canon,
        hdr.names.clone(),
        hdr.sh_lv.clone(),
        hdr.t_holes.clone(),
        image,
    ));
}

/// `ParamApartAt.open_ (scope : (a.bvarB == 0 && b.bvarB == 0 && decide (a.fvarB ≤ pfvs.length)
/// && decide (b.fvarB ≤ pfvs.length)) = false)` (`NestedPublicSelection.lean:18–19`), one rule
/// per `&&` arm reaching `false`: `arm` 0 `a.bvarB ≠ 0`; 1 `a.bvarB = 0`, `b.bvarB ≠ 0`; 2 both
/// 0, `a.fvarB > |pfvs|`; 3 both 0, `a.fvarB ≤ |pfvs| < b.fvarB`.
fn param_open(r: &mut Rule<'_>, arm: u32) {
    let k = key(r);
    let [h, d, a, b] = ["h", "d", "a", "b"].map(|key| r.n(key));
    let (ea, eb) = (
        expression(&mut r.s, &r.g, a.clone()),
        expression(&mut r.s, &r.g, b.clone()),
    );
    if arm == 0 {
        differ(r, ea.lbr, c(0));
    } else {
        r.eq(ea.lbr, c(0));
        if arm == 1 {
            differ(r, eb.lbr, c(0));
        } else {
            r.eq(eb.lbr, c(0));
            let hdr = hdr_a(r, &k);
            let n = len(r, hdr.params);
            if arm == 2 {
                r.lt(n, ea.fvb);
            } else {
                r.le(ea.fvb, n.clone());
                r.lt(n, eb.fvb);
            }
        }
    }
    r.give_fact(np_param_apart(&k, h, d, a, b));
}

/// `ParamApartAt.rigid (leftBound : a.bvarB = 0) (rightBound : b.bvarB = 0) (leftFree : a.fvarB ≤
/// pfvs.length) (rightFree : b.fvarB ≤ pfvs.length) (apart : ApartAt … d (absM
/// (targetCanonParams pfvs a)) (absM (targetCanonParams pfvs b)))`, with `pfvs = params` and
/// `absM = targetAbs names shLv tHoles`.
fn param_rigid(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, h2, d, a, b, ca, cb, xa, xb] =
        ["h", "h_prime", "d", "a", "b", "ca", "cb", "xa", "xb"].map(|key| r.n(key));
    let hdr = hdr_a(r, &k);
    let n = len(r, hdr.params.clone());
    scope_holds(r, a.clone(), b.clone(), n);
    abs_canon(r, &hdr, a.clone(), ca, xa.clone());
    abs_canon(r, &hdr, b.clone(), cb, xb.clone());
    r.lt(h2.clone(), h.clone());
    r.need_fact(np_apart(&k, h2, d.clone(), xa, xb));
    r.give_fact(np_param_apart(&k, h, d, a, b));
}

/// `ApartAt.direct (pair : ApartPairAt … d x y) (shape : DirectApart x y)`.
fn at_direct(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, d, x, y] = ["h", "d", "x", "y"].map(|key| r.n(key));
    r.need_fact(np_apart_pair(&k, d.clone(), x.clone(), y.clone()));
    r.need_fact(np_direct(x.clone(), y.clone()));
    r.give_fact(np_apart(&k, h, d, x, y));
}

/// `ApartAt.spine (pair : ApartPairAt … d x y) (heads : x.getAppFn = y.getAppFn) (lengths :
/// x.getAppArgs.length = y.getAppArgs.length) (args : ApartArgsAt … d x.getAppArgs
/// y.getAppArgs)`. Equal heads are one head id `f` (decision 1).
fn at_spine(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, h2, d, x, y, f, xs, ys] =
        ["h", "h_prime", "d", "x", "y", "f", "xs", "ys"].map(|key| r.n(key));
    r.need_fact(np_apart_pair(&k, d.clone(), x.clone(), y.clone()));
    r.need(Bus::Spine, [x.clone(), f.clone(), xs.clone()]);
    r.need(Bus::Spine, [y.clone(), f, ys.clone()]);
    let (lx, ly) = (len(r, xs.clone()), len(r, ys.clone()));
    r.eq(lx, ly);
    r.lt(h2.clone(), h.clone());
    r.need_fact(np_apart_args(&k, h2, d.clone(), xs, ys, c(0)));
    r.give_fact(np_apart(&k, h, d, x, y));
}

/// `ApartAt.heads (pair : ApartPairAt … d (.app f a) (.app g b)) (lengths : (app f
/// a).getAppArgs.length = (app g b).getAppArgs.length) (atoms : ApartHeadsAt … d (app f
/// a).getAppFn (app g b).getAppFn)`. The fields `f`, `g` are the heads of the spines.
fn at_heads(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, d, x, y, f, g, xs, ys] = ["h", "d", "x", "y", "f", "g", "xs", "ys"].map(|key| r.n(key));
    r.ex(x.clone(), APP, &[]);
    r.ex(y.clone(), APP, &[]);
    r.need_fact(np_apart_pair(&k, d.clone(), x.clone(), y.clone()));
    r.need(Bus::Spine, [x.clone(), f.clone(), xs.clone()]);
    r.need(Bus::Spine, [y.clone(), g.clone(), ys.clone()]);
    let (lx, ly) = (len(r, xs), len(r, ys));
    r.eq(lx, ly);
    r.need_fact(np_apart_heads(&k, d.clone(), f, g));
    r.give_fact(np_apart(&k, h, d, x, y));
}

/// `ApartArgsAt.here (apart : ApartAt … d a b) : ApartArgsAt … d (a :: as) (b :: bs)`.
fn args_here(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, h2, d] = ["h", "h_prime", "d"].map(|key| r.n(key));
    let [as_, bs, j, a, b] = heads_of(r);
    r.lt(h2.clone(), h.clone());
    r.need_fact(np_apart(&k, h2, d.clone(), a, b));
    r.give_fact(np_apart_args(&k, h, d, as_, bs, j));
}

/// `ApartArgsAt.skip (same : LevelShape a b) (rest : ApartArgsAt … d as bs)`.
fn args_skip(r: &mut Rule<'_>) {
    let k = key(r);
    let [h, h2, d] = ["h", "h_prime", "d"].map(|key| r.n(key));
    let [as_, bs, j, a, b] = heads_of(r);
    r.need_fact(np_ls(a, b));
    r.lt(h2.clone(), h.clone());
    r.need_fact(np_apart_args(
        &k,
        h2,
        d.clone(),
        as_.clone(),
        bs.clone(),
        j.clone() + c(1),
    ));
    r.give_fact(np_apart_args(&k, h, d, as_, bs, j));
}

/// `(nonProofHead view x || nonProofHead view y) = true`, one rule per `||` arm reaching
/// `true`: left `nonProofHead view x = true`; right `nonProofHead view x = false` and
/// `nonProofHead view y = true`.
fn non_proof_arm(r: &mut Rule<'_>, k: &Key, x: E, y: E, right: bool) {
    if right {
        r.need_fact(np_non_proof(k, c(CTOR_ROW), x, c(0)));
        r.need_fact(np_non_proof(k, c(CTOR_ROW), y, c(1)));
    } else {
        r.need_fact(np_non_proof(k, c(CTOR_ROW), x, c(1)));
    }
}

/// `structure ApartPairAt … d x y` (`NestedPublicApartness.lean:48–54`): `left : ApartInert stage
/// x`, `right : ApartInert stage y`, `different : (x == y) = false`, `leftTyped : ∃ u, InferAt …
/// d x (.sort u)`, `rightTyped : ∃ v, InferAt … d y (.sort v)`, `nonProof`.
fn pair(r: &mut Rule<'_>, right: bool) {
    let k = key(r);
    let [d, x, y, hx, hy, tx, ty] = ["d", "x", "y", "hx", "hy", "tx", "ty"].map(|key| r.n(key));
    r.need_fact(np_apart_inert(&k, x.clone()));
    r.need_fact(np_apart_inert(&k, y.clone()));
    r.need_fact(np_neq(x.clone(), y.clone()));
    for (e, h, t) in [(x.clone(), hx, tx), (y.clone(), hy, ty)] {
        r.ex(t.clone(), SORT, &[]);
        r.need_fact(np_infer(&k, c(CTOR_ROW), h, d.clone(), e, t));
    }
    non_proof_arm(r, &k, x.clone(), y.clone(), right);
    r.give_fact(np_apart_pair(&k, d, x, y));
}

/// `structure ApartHeadsAt … d x y` (`NestedPublicApartness.lean:62–69`): `left`, `right`,
/// `different : (x == y) = false`, `direct : DirectApart x y`, `nonProof`, `leftData :
/// ApartHeadData … d x`, `rightData : ApartHeadData … d y`.
fn heads_at(r: &mut Rule<'_>, right: bool) {
    let k = key(r);
    let [d, x, y] = ["d", "x", "y"].map(|key| r.n(key));
    r.need_fact(np_apart_inert(&k, x.clone()));
    r.need_fact(np_apart_inert(&k, y.clone()));
    r.need_fact(np_neq(x.clone(), y.clone()));
    r.need_fact(np_direct(x.clone(), y.clone()));
    non_proof_arm(r, &k, x.clone(), y.clone(), right);
    r.need_fact(np_head_data(&k, d.clone(), x.clone()));
    r.need_fact(np_head_data(&k, d.clone(), y.clone()));
    r.give_fact(np_apart_heads(&k, d, x, y));
}

/// `def ApartHeadData … d head := ∃ type u, InferAt … d head type ∧ endsInSort type = true ∧
/// InferAt … d type (.sort u) ∧ ConLeche.Level.isEquiv u .zero = some false`.
fn head_data(r: &mut Rule<'_>) {
    let k = key(r);
    let [d, x, h1, t, h2, s, u, z] = ["d", "x", "h1", "t", "h2", "s", "u", "z"].map(|key| r.n(key));
    r.need_fact(np_infer(
        &k,
        c(CTOR_ROW),
        h1,
        d.clone(),
        x.clone(),
        t.clone(),
    ));
    r.need_fact(np_ends_sort(t.clone(), c(1)));
    r.ex(s.clone(), SORT, std::slice::from_ref(&u));
    r.need_fact(np_infer(&k, c(CTOR_ROW), h2, d.clone(), t, s));
    r.lev(z.clone(), ZERO, &[]);
    r.need_fact(cl_eq(u, z, c(1)));
    r.give_fact(np_head_data(&k, d, x));
}

/// Assert `l ≠ r` for two values compared by value (naturals, slot ids).
pub(super) fn differ(r: &mut Rule<'_>, l: E, rhs: E) {
    let g = r.g.clone();
    let same = r.s.is_zero(&g, l - rhs);
    r.eq(same, c(0));
}

/// `DirectApart.fvars (different : i ≠ j) : DirectApart (.fvar i t) (.fvar j u)`.
fn direct_fvars(r: &mut Rule<'_>) {
    let (x, y) = (r.n("x"), r.n("y"));
    let [i, ..] = r.ex(x.clone(), FVAR, &[]).fields;
    let [j, ..] = r.ex(y.clone(), FVAR, &[]).fields;
    differ(r, i, j);
    r.give_fact(np_direct(x, y));
}

/// `DirectApart.consts (different : c ≠ c') : DirectApart (.const c us) (.const c' vs)`. Names
/// are slots, compared by slot id.
fn direct_consts(r: &mut Rule<'_>) {
    let (x, y) = (r.n("x"), r.n("y"));
    let [cx, ..] = r.ex(x.clone(), CONST, &[]).fields;
    let [cy, ..] = r.ex(y.clone(), CONST, &[]).fields;
    differ(r, cx, cy);
    r.give_fact(np_direct(x, y));
}

/// The premise-free `DirectApart` constructors: `fvarConst`, `constFvar`, `fvarApp`, `appFvar`,
/// `constApp` and `appConst`, each by the two head kinds.
fn direct_shape(r: &mut Rule<'_>, left: u32, right: u32) {
    let (x, y) = (r.n("x"), r.n("y"));
    r.ex(x.clone(), left, &[]);
    r.ex(y.clone(), right, &[]);
    r.give_fact(np_direct(x, y));
}

/// `DirectApart.lengths (different : (app f a).getAppArgs.length ≠ (app g b).getAppArgs.length)
/// : DirectApart (.app f a) (.app g b)`.
fn direct_lengths(r: &mut Rule<'_>) {
    let [x, y, f, g, xs, ys] = ["x", "y", "f", "g", "xs", "ys"].map(|key| r.n(key));
    r.ex(x.clone(), APP, &[]);
    r.ex(y.clone(), APP, &[]);
    r.need(Bus::Spine, [x.clone(), f, xs.clone()]);
    r.need(Bus::Spine, [y.clone(), g, ys.clone()]);
    let (lx, ly) = (len(r, xs), len(r, ys));
    differ(r, lx, ly);
    r.give_fact(np_direct(x, y));
}

/// `ApartInert.fvar (i : Nat) (type : Expr) : ApartInert stage (.fvar i type)`.
fn inert_fvar(r: &mut Rule<'_>) {
    let k = key(r);
    let x = r.n("x");
    r.ex(x.clone(), FVAR, &[]);
    r.give_fact(np_apart_inert(&k, x));
}

/// `ApartInert.family (typed : stage.1.constType i arity template provider) (inductiveSlot :
/// stage.2.isInd i = true) : ApartInert stage (.const (indexNames.constant i) us)`, at stage 2.
fn inert_family(r: &mut Rule<'_>) {
    let k = key(r);
    let x = r.n("x");
    let [slot, ..] = r.ex(x.clone(), CONST, &[]).fields;
    r.need_fact(np_stage(&k, c(CTOR_ROW), slot, c(1)));
    r.give_fact(np_apart_inert(&k, x));
}

/// `ApartInert.app (a : Expr) (head : ApartInert stage f) : ApartInert stage (.app f a)`.
fn inert_app(r: &mut Rule<'_>) {
    let k = key(r);
    let x = r.n("x");
    let [f, ..] = r.ex(x.clone(), APP, &[]).fields;
    r.need_fact(np_apart_inert(&k, f));
    r.give_fact(np_apart_inert(&k, x));
}
