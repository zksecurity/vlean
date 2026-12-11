//! The `select` rules of the nested public certificate (`docs/nested-public/select.md`): class
//! row selection at the ctorRow bundle (N2 §1.11), one rule per constructor or case of
//! `RowSelectAt`, `RowRefAt` (`fv/Spec/Rules/Families/NestedPublicSelection.lean`) and of
//! `KeyMatch`, `PairsLit`, `ParamPairLit`, `AliasPair`, `teleRelB`, `fieldRelB`, `canonLeaf`,
//! `RowMatch` (`NestedPublicGenerator.lean`), with the negations the contract names.

use super::apart::{abs_canon, cls, cls_of, differ, hdr_a, key, len, scope_fails, scope_holds};
use super::contract::*;
use crate::air::{c, Bus, E};
use crate::rule::Rule;
use crate::store::*;

/// The view of the ctorRow bundle (N2 §0: `view(2) = C2`).
const VIEW_C2: u32 = 2;

pub(super) fn build(r: &mut Rule<'_>, rule: &str) {
    match rule {
        "np-select-row" => row(r),
        "np-select-rowcls-nil" => rowcls_nil(r),
        "np-select-rowcls-absent" => rowcls_absent(r),
        "np-select-rowcls-match" => rowcls_match(r),
        "np-select-rowcls-apart" => rowcls_apart(r),
        "np-select-rowclsctor-nil" => rowclsctor_nil(r),
        "np-select-rowclsctor-hit" => rowclsctor_hit(r),
        "np-select-rowclsctor-miss" => rowclsctor_miss(r),
        "np-select-keymatch" => keymatch(r),
        "np-select-keymatchno-levels" => keymatchno_levels(r),
        "np-select-keymatchno-pairs" => keymatchno_pairs(r),
        "np-select-pairs-nil" => pairs_nil(r),
        "np-select-pairs-cons" => pairs_cons(r),
        "np-select-pairsno-len" => pairsno_len(r),
        "np-select-pairsno-at" => pairsno_at(r),
        "np-select-pairlit-eq" => pairlit_eq(r),
        "np-select-pairlit-alias" => pairlit_alias(r),
        "np-select-pairno-scope" => pairno_scope(r),
        "np-select-pairno-neq-form-form" => pairno_neq(r, false, false),
        "np-select-pairno-neq-form-alias" => pairno_neq(r, false, true),
        "np-select-pairno-neq-alias-form" => pairno_neq(r, true, false),
        "np-select-pairno-neq-alias-alias" => pairno_neq(r, true, true),
        "np-select-alias" => alias(r),
        "np-select-aliasno-same" => aliasno_same(r),
        "np-select-aliasno-notdefn" => aliasno_not(r, "n", 3),
        "np-select-aliasno-badval" => aliasno_badval(r),
        "np-select-aliasno-notind" => aliasno_not(r, "c", 0),
        "np-select-aliasno-arity-n" => aliasno_arity(r, false),
        "np-select-aliasno-arity-c" => aliasno_arity(r, true),
        "np-select-aliasno-sort" => aliasno_sort(r),
        "np-select-rowref" => rowref(r),
        "np-select-rowrefleaf-nil" | "np-select-rowmatch-nil" => kinds_nil(r, rule),
        "np-select-rowrefleaf-ord" | "np-select-rowmatch-ord" => kinds_ord(r, rule),
        "np-select-rowrefleaf-rec" => rowrefleaf_rec(r),
        "np-select-telerel-nil" => telerel_nil(r),
        "np-select-telerel-none" => telerel_step(r, false),
        "np-select-telerel-some" => telerel_step(r, true),
        "np-select-fieldrel-leaf" => fieldrel_leaf(r),
        "np-select-fieldrel-pi" => fieldrel_pi(r),
        "np-select-canonleaf" => canonleaf(r),
        "np-select-rowmatch-rec" => rowmatch_rec(r),
        _ => unreachable!("{rule} has no select implementation"),
    }
}

/// The scalar header `NpHdr(K, …)`; returns `(nP, k, nCls)`.
fn hdr(r: &mut Rule<'_>, k: &Key) -> (E, E, E) {
    let [q, nu, n_p, large, kk, n_recs, n_aux, n_slots, n_cls, n_minors, n_rules, n_tbls, rec_prefix, sort, is_prop, recursive] =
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
        .map(|key| r.n(key));
    r.need_fact(np_hdr(
        k,
        q,
        nu,
        n_p.clone(),
        large,
        kk.clone(),
        n_recs,
        n_aux,
        n_slots,
        n_cls.clone(),
        n_minors,
        n_rules,
        n_tbls,
        rec_prefix,
        sort,
        is_prop,
        recursive,
    ));
    (n_p, kk, n_cls)
}

/// The generated constructor `x = g.ctors[c][j]` (`NpGenCtor(K, c, j, …)`); returns
/// `(slot, nF, tyN, s)`.
fn gen_ctor(r: &mut Rule<'_>, k: &Key, c_: E, j: E) -> (E, E, E, E) {
    let [slot, n_f, ty_d, ty_n, s] = ["slot", "n_f", "ty_d", "ty_n", "s"].map(|key| r.n(key));
    r.need_fact(np_gen_ctor(
        k,
        c_,
        j,
        slot.clone(),
        n_f.clone(),
        ty_d,
        ty_n.clone(),
        s.clone(),
    ));
    (slot, n_f, ty_n, s)
}

/// The row fields `(ctor, lvls, ds, ty)` of a `NestCtorNf`.
fn nf(r: &Rule<'_>) -> [E; 4] {
    ["ctor", "lvls", "ds", "ty"].map(|key| r.n(key))
}

/// `RelaxedRows e = RowSelectAt … w.classes e`: both clauses for every class `c < nCls`.
fn row(r: &mut Rule<'_>) {
    let k = key(r);
    let [ctor, lvls, ds, ty] = nf(r);
    let (_, _, n_cls) = hdr(r, &k);
    r.need_fact(np_row_cls(
        &k,
        ctor.clone(),
        lvls.clone(),
        ds.clone(),
        ty.clone(),
        n_cls,
    ));
    r.give_fact(np_row(&k, ctor, lvls, ds, ty));
}

/// `RowSelectAt` over no class.
fn rowcls_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let [ctor, lvls, ds, ty] = nf(r);
    r.give_fact(np_row_cls(&k, ctor, lvls, ds, ty, c(0)));
}

/// One class step: reads `NpRowCls(…, c)` and the scan of `Ms[c].ctors` for `e.ctor` with
/// outcome `(hit, at)`, and gives `NpRowCls(…, c + 1)`.
fn rowcls_step(r: &mut Rule<'_>, hit: u32, at: E) -> (Key, [E; 4], E) {
    let k = key(r);
    let [ctor, lvls, ds, ty] = nf(r);
    let c_ = r.n("c");
    r.need_fact(np_row_cls(
        &k,
        ctor.clone(),
        lvls.clone(),
        ds.clone(),
        ty.clone(),
        c_.clone(),
    ));
    r.need_fact(np_row_cls_ctor(
        &k,
        c_.clone(),
        ctor.clone(),
        c(0),
        c(hit),
        at,
    ));
    r.give_fact(np_row_cls(
        &k,
        ctor.clone(),
        lvls.clone(),
        ds.clone(),
        ty.clone(),
        c_.clone() + c(1),
    ));
    (k, [ctor, lvls, ds, ty], c_)
}

/// Class `c` has no constructor named `e.ctor` (`M.ctors.any (·.1.name == e.ctor) = false`): clause
/// (a) is vacuous for `M = Ms[c]`, and clause (b) for every `x ∈ g.ctors[c]`.
fn rowcls_absent(r: &mut Rule<'_>) {
    rowcls_step(r, 0, c(0));
}

/// Class `c` names `e.ctor` at `at` and the key matches: (a) by `KeyMatch`, (b) by `RowRefAt … x
/// x.tyN e ∧ RowMatch … x e` for `x = g.ctors[c][at]`.
fn rowcls_match(r: &mut Rule<'_>) {
    let at = r.n("at");
    let (k, [_, lvls, ds, ty], c_) = rowcls_step(r, 1, at.clone());
    r.need_fact(np_key_match(&k, c_.clone(), lvls, ds));
    r.need_fact(np_row_ref(&k, c_.clone(), at.clone(), ty.clone()));
    r.need_fact(np_row_match(&k, c_, at, ty, c(0)));
}

/// Class `c` names `e.ctor` and the key is apart: (a) by `KeyApartAt`, (b) vacuous by
/// `¬KeyMatch` (S1).
fn rowcls_apart(r: &mut Rule<'_>) {
    let at = r.n("at");
    let (k, [_, lvls, ds, _], c_) = rowcls_step(r, 1, at);
    r.need_fact(np_key_match_no(&k, c_.clone(), lvls.clone(), ds.clone()));
    r.need_fact(np_key_apart(&k, c_, lvls, ds));
}

/// `List.any [] p = false` over `M.ctors.drop j` (`M = Ms[c]`, `|M.ctors| ≤ j`).
fn rowclsctor_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let [c_, ctor, j] = ["c", "ctor", "j"].map(|key| r.n(key));
    let m = cls_of(r, &k, c_.clone(), "");
    r.le(m.n_ctors, j.clone());
    r.give_fact(np_row_cls_ctor(&k, c_, ctor, j, c(0), c(0)));
}

/// `List.any (a :: as) p = p a || as.any p`, `true` arm: `M.ctors[j].1.name == e.ctor` (slot
/// ids); `at = j` is the first hit.
fn rowclsctor_hit(r: &mut Rule<'_>) {
    let k = key(r);
    let [c_, ctor, j, n_f] = ["c", "ctor", "j", "n_f"].map(|key| r.n(key));
    r.need_fact(np_cls_ctor(&k, c_.clone(), j.clone(), ctor.clone(), n_f));
    r.give_fact(np_row_cls_ctor(&k, c_, ctor, j.clone(), c(1), j));
}

/// `List.any (a :: as) p = p a || as.any p`, `false` arm: `M.ctors[j].1.name ≠ e.ctor` (slot
/// ids), and the outcome of `as`.
fn rowclsctor_miss(r: &mut Rule<'_>) {
    let k = key(r);
    let [c_, ctor, j, hit, at, slot, n_f] =
        ["c", "ctor", "j", "hit", "at", "slot", "n_f"].map(|key| r.n(key));
    r.need_fact(np_cls_ctor(&k, c_.clone(), j.clone(), slot.clone(), n_f));
    differ(r, slot, ctor.clone());
    r.need_fact(np_row_cls_ctor(
        &k,
        c_.clone(),
        ctor.clone(),
        j.clone() + c(1),
        hit.clone(),
        at.clone(),
    ));
    r.give_fact(np_row_cls_ctor(&k, c_, ctor, j, hit, at));
}

/// `KeyMatch view p formerTys M us ds := isEquivList M.lvls us = some true ∧ PairsLit view absM
/// M.pfvs M.ds ds` (`NestedPublicGenerator.lean:131–135`).
fn keymatch(r: &mut Rule<'_>) {
    let k = key(r);
    let (c_, us, ds) = (r.n("c"), r.n("us"), r.n("ds"));
    let (lvls, m_ds) = cls(r, &k);
    r.need_fact(cl_eq_l(lvls, us.clone(), c(0), c(2)));
    r.need_fact(np_pairs(&k, m_ds, ds.clone(), c(0)));
    r.give_fact(np_key_match(&k, c_, us, ds));
}

/// `¬KeyMatch`: `isEquivList M.lvls us ≠ some true` (`none` or `some false`).
fn keymatchno_levels(r: &mut Rule<'_>) {
    let k = key(r);
    let (c_, us, ds, res) = (r.n("c"), r.n("us"), r.n("ds"), r.n("res"));
    let (lvls, _) = cls(r, &k);
    r.s.boolean(r.g.clone(), res.clone());
    r.need_fact(cl_eq_l(lvls, us.clone(), c(0), res));
    r.give_fact(np_key_match_no(&k, c_, us, ds));
}

/// `¬KeyMatch`: `¬PairsLit view absM M.pfvs M.ds ds`.
fn keymatchno_pairs(r: &mut Rule<'_>) {
    let k = key(r);
    let (c_, us, ds) = (r.n("c"), r.n("us"), r.n("ds"));
    let (_, m_ds) = cls(r, &k);
    r.need_fact(np_pairs_no(&k, m_ds, ds.clone(), c(0)));
    r.give_fact(np_key_match_no(&k, c_, us, ds));
}

/// `PairsLit` over `as.drop j = []`, `bs.drop j = []`.
fn pairs_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let [as_, bs, j] = ["as", "bs", "j"].map(|key| r.n(key));
    let (la, lb) = (len(r, as_.clone()), len(r, bs.clone()));
    r.le(la, j.clone());
    r.le(lb, j.clone());
    r.give_fact(np_pairs(&k, as_, bs, j));
}

/// `PairsLit` over `a :: as.drop (j + 1)`, `b :: bs.drop (j + 1)`: `ParamPairLit … a b` and the
/// rest.
fn pairs_cons(r: &mut Rule<'_>) {
    let k = key(r);
    let [as_, bs, j, a, b] = ["as", "bs", "j", "a", "b"].map(|key| r.n(key));
    r.need(Bus::Get, [as_.clone(), j.clone(), a.clone()]);
    r.need(Bus::Get, [bs.clone(), j.clone(), b.clone()]);
    r.need_fact(np_pair_lit(&k, a, b));
    r.need_fact(np_pairs(&k, as_.clone(), bs.clone(), j.clone() + c(1)));
    r.give_fact(np_pairs(&k, as_, bs, j));
}

/// `¬PairsLit` over `drop j`: `(as.drop j).length ≠ (bs.drop j).length`, with `(xs.drop
/// j).length = max(|xs|, j) − j`, so the lengths differ iff `max(|as|, j) ≠ max(|bs|, j)`.
fn pairsno_len(r: &mut Rule<'_>) {
    let k = key(r);
    let [as_, bs, j] = ["as", "bs", "j"].map(|key| r.n(key));
    let (la, lb) = (len(r, as_.clone()), len(r, bs.clone()));
    let g = r.g.clone();
    let da = r.s.maximum(&g, la, j.clone());
    let db = r.s.maximum(&g, lb, j.clone());
    differ(r, da, db);
    r.give_fact(np_pairs_no(&k, as_, bs, j));
}

/// `¬PairsLit` over `drop j`: some `i ≥ j` with `¬ParamPairLit … as[i] bs[i]`.
fn pairsno_at(r: &mut Rule<'_>) {
    let k = key(r);
    let [as_, bs, j, i, a, b] = ["as", "bs", "j", "i", "a", "b"].map(|key| r.n(key));
    r.le(j.clone(), i.clone());
    r.need(Bus::Get, [as_.clone(), i.clone(), a.clone()]);
    r.need(Bus::Get, [bs.clone(), i, b.clone()]);
    r.need_fact(np_pair_no(&k, a, b));
    r.give_fact(np_pairs_no(&k, as_, bs, j));
}

/// `ParamPairLit env absM pfvs a b` (`NestedPublicGenerator.lean:116–124`), first disjunct: the
/// scope conjuncts and `absM (targetCanonParams pfvs a) = absM (targetCanonParams pfvs b)` (one
/// image id `x`).
fn pairlit_eq(r: &mut Rule<'_>) {
    let k = key(r);
    let [a, b, ca, cb, x] = ["a", "b", "ca", "cb", "x"].map(|key| r.n(key));
    let hdr = hdr_a(r, &k);
    let n = len(r, hdr.params.clone());
    scope_holds(r, a.clone(), b.clone(), n);
    abs_canon(r, &hdr, a.clone(), ca, x.clone());
    abs_canon(r, &hdr, b.clone(), cb, x);
    r.give_fact(np_pair_lit(&k, a, b));
}

/// The record of `e` is `const s []`.
fn const_nil(r: &mut Rule<'_>, e: E, s: E) {
    let [_, lv, _] = r.ex(e, CONST, std::slice::from_ref(&s)).fields;
    let [snoc, ..] = r.la(lv);
    r.eq(snoc, c(0));
}

/// `ParamPairLit`, second disjunct: the scope conjuncts, `AliasPair env N C`, and the images are
/// `const N []`, `const C []` (`swap = 0`) or `const C []`, `const N []` (`swap = 1`).
fn pairlit_alias(r: &mut Rule<'_>) {
    let k = key(r);
    let [a, b, ca, cb, xa, xb, n_, c_, swap] =
        ["a", "b", "ca", "cb", "xa", "xb", "n", "c", "swap"].map(|key| r.n(key));
    let hdr = hdr_a(r, &k);
    let n = len(r, hdr.params.clone());
    scope_holds(r, a.clone(), b.clone(), n);
    abs_canon(r, &hdr, a.clone(), ca, xa.clone());
    abs_canon(r, &hdr, b.clone(), cb, xb.clone());
    r.s.boolean(r.g.clone(), swap.clone());
    let delta = r.s.and(swap, c_.clone() - n_.clone());
    const_nil(r, xa, n_.clone() + delta.clone());
    const_nil(r, xb, c_.clone() - delta);
    r.need_fact(np_alias(&k, n_, c_));
    r.give_fact(np_pair_lit(&k, a, b));
}

/// `¬ParamPairLit`: one scope conjunct fails.
fn pairno_scope(r: &mut Rule<'_>) {
    let k = key(r);
    let (a, b) = (r.n("a"), r.n("b"));
    let hdr = hdr_a(r, &k);
    let n = len(r, hdr.params);
    scope_fails(r, a.clone(), b.clone(), n);
    r.give_fact(np_pair_no(&k, a, b));
}

/// Whether the record of `e` is `const _ []` (a boolean that is 1 exactly then).
fn is_const_nil(r: &mut Rule<'_>, e: E) -> E {
    let g = r.g.clone();
    let node = expression(&mut r.s, &g, e);
    let [_, lv, _] = node.fields;
    let is_const = r.s.is_zero(&g, node.kind - c(CONST));
    let read = r.s.and(g.clone(), is_const.clone());
    let [_, _, _, length, _] = r.s.record::<5>(Bus::LevelArray, lv, &read);
    let empty = r.s.is_zero(&read, length);
    r.s.and(is_const, empty)
}

/// `¬ParamPairLit`: the scope conjuncts hold, the images differ structurally (`NpNeq`), and each
/// orientation of the alias disjunct fails, either by form (the images are not both `const _
/// []`: record tests) or by `¬AliasPair` of the names they carry (`NpAliasNo`). The first
/// orientation is `(const N [], const C [])`, the second `(const C [], const N [])`.
fn pairno_neq(r: &mut Rule<'_>, first_alias: bool, second_alias: bool) {
    let k = key(r);
    let [a, b, ca, cb, xa, xb] = ["a", "b", "ca", "cb", "xa", "xb"].map(|key| r.n(key));
    let hdr = hdr_a(r, &k);
    let n = len(r, hdr.params.clone());
    scope_holds(r, a.clone(), b.clone(), n);
    abs_canon(r, &hdr, a.clone(), ca, xa.clone());
    abs_canon(r, &hdr, b.clone(), cb, xb.clone());
    r.need_fact(np_neq(xa.clone(), xb.clone()));
    if !(first_alias && second_alias) {
        let na = is_const_nil(r, xa.clone());
        let nb = is_const_nil(r, xb.clone());
        let both = r.s.and(na, nb);
        r.eq(both, c(0));
    }
    if first_alias || second_alias {
        let (sa, sb) = (r.n("sa"), r.n("sb"));
        const_nil(r, xa, sa.clone());
        const_nil(r, xb, sb.clone());
        if first_alias {
            r.need_fact(np_alias_no(&k, sa.clone(), sb.clone()));
        }
        if second_alias {
            r.need_fact(np_alias_no(&k, sb, sa));
        }
    }
    r.give_fact(np_pair_no(&k, a, b));
}

/// `NpViewDefn(K, lvl, n, arity, ty, value)` at a level `lvl ≤ C2` (`view.find? n` is that
/// `defnInfo`), from the fields `{prefix}lvl`, `{prefix}arity`, `{prefix}ty`, `value`.
fn view_defn(r: &mut Rule<'_>, k: &Key, n_: E, prefix: &str) -> (E, E, E) {
    let [lvl, arity, ty] = ["lvl", "arity", "ty"].map(|f| r.n(&format!("{prefix}{f}")));
    let value = r.n("value");
    r.le(lvl.clone(), c(VIEW_C2));
    r.need_fact(np_view_defn(
        k,
        lvl,
        n_,
        arity.clone(),
        ty.clone(),
        value.clone(),
    ));
    (arity, ty, value)
}

/// `NpViewInd(K, lvl, c, arity, ty, …)` at a level `lvl ≤ C2`, from the fields `{prefix}lvl`,
/// `{prefix}arity`, `{prefix}ty`, `nparams`, `n_idx`, `all`, `ctors`.
fn view_ind(r: &mut Rule<'_>, k: &Key, c_: E, prefix: &str) -> (E, E) {
    let [lvl, arity, ty] = ["lvl", "arity", "ty"].map(|f| r.n(&format!("{prefix}{f}")));
    let [nparams, n_idx, all, ctors] = ["nparams", "n_idx", "all", "ctors"].map(|f| r.n(f));
    r.le(lvl.clone(), c(VIEW_C2));
    r.need_fact(np_view_ind(
        k,
        lvl,
        c_,
        arity.clone(),
        ty.clone(),
        nparams,
        n_idx,
        all,
        ctors,
    ));
    (arity, ty)
}

/// `structure AliasPair env N C` (`NestedPublicGenerator.lean:104–114`): `ne : N ≠ C`; `alias`:
/// `find? N = defnInfo cvN (const C []) _`, no level parameters, type `sort s`; `family`: `find?
/// C = indInfo cvC _`, no level parameters, type `sort t`; `sameSort : s = t` (one level `s`).
/// `notZero` is vacuous (S2).
fn alias(r: &mut Rule<'_>) {
    let k = key(r);
    let (n_, c_, s) = (r.n("n"), r.n("c"), r.n("s"));
    differ(r, n_.clone(), c_.clone());
    let (arity, ty, value) = view_defn(r, &k, n_.clone(), "n_");
    r.eq(arity, c(0));
    r.ex(ty, SORT, std::slice::from_ref(&s));
    const_nil(r, value, c_.clone());
    let (arity, ty) = view_ind(r, &k, c_.clone(), "c_");
    r.eq(arity, c(0));
    r.ex(ty, SORT, std::slice::from_ref(&s));
    r.give_fact(np_alias(&k, n_, c_));
}

/// `¬AliasPair N N` (`ne` fails).
fn aliasno_same(r: &mut Rule<'_>) {
    let k = key(r);
    let n_ = r.n("n");
    r.give_fact(np_alias_no(&k, n_.clone(), n_));
}

/// `¬AliasPair N C` because `find? N` is no `defnInfo` (`tag = 3`, `alias` fails) or `find? C` is
/// no `indInfo` (`tag = 0`, `family` fails).
/// `notind` relies on no admitted source definition having a block member as its value, so a
/// source `indInfo` absence (`NpViewNot`) is an absence at view C2.
fn aliasno_not(r: &mut Rule<'_>, side: &str, tag: u32) {
    let k = key(r);
    let (n_, c_) = (r.n("n"), r.n("c"));
    let subject = r.n(side);
    r.need_fact(np_view_not(&k, subject, c(tag)));
    r.give_fact(np_alias_no(&k, n_, c_));
}

/// `¬AliasPair N C` because the value of `N`'s definition is not `const C []`: `w = 0` its kind
/// is not `CONST`, `w = 1` its constant is not `C`, `w = 2` its level list is not empty.
fn aliasno_badval(r: &mut Rule<'_>) {
    let k = key(r);
    let (n_, c_, w) = (r.n("n"), r.n("c"), r.n("w"));
    let (_, _, value) = view_defn(r, &k, n_.clone(), "");
    let g = r.g.clone();
    let z = [0, 1, 2].map(|i| r.s.is_zero(&g, w.clone() - c(i)));
    r.eq(z.iter().fold(c(0), |acc, zi| acc + zi.clone()), c(1));
    let gates = z.map(|zi| r.s.and(g.clone(), zi));
    let node = expression(&mut r.s, &g, value);
    let [slot, lv, _] = node.fields;
    let kind_differs = r.s.is_zero(&gates[0], node.kind.clone() - c(CONST));
    r.s.eq(gates[0].clone(), kind_differs, c(0));
    let is_const = gates[1].clone() + gates[2].clone();
    r.s.eq(is_const, node.kind, c(CONST));
    let slot_same = r.s.is_zero(&gates[1], slot - c_.clone());
    r.s.eq(gates[1].clone(), slot_same, c(0));
    let [_, _, _, length, _] = r.s.record::<5>(Bus::LevelArray, lv, &gates[2]);
    let empty = r.s.is_zero(&gates[2], length);
    r.s.eq(gates[2].clone(), empty, c(0));
    r.give_fact(np_alias_no(&k, n_, c_));
}

/// `¬AliasPair N C` because the `alias` conjunct fails at `N`'s definition (`arity-n`) or the
/// `family` conjunct at `C`'s inductive (`arity-c`): it has level parameters (`w = 0`) or a type
/// that is not a sort (`w = 1`), column tests on the record read.
fn aliasno_arity(r: &mut Rule<'_>, on_c: bool) {
    let k = key(r);
    let [n_, c_, w] = ["n", "c", "w"].map(|key| r.n(key));
    let (arity, ty) = if on_c {
        view_ind(r, &k, c_.clone(), "")
    } else {
        let (arity, ty, _) = view_defn(r, &k, n_.clone(), "");
        (arity, ty)
    };
    let g = r.g.clone();
    r.s.boolean(g.clone(), w.clone());
    let on_type = r.s.and(g.clone(), w);
    let on_arity = g.clone() - on_type.clone();
    let arity_zero = r.s.is_zero(&on_arity, arity);
    r.s.eq(on_arity, arity_zero, c(0));
    let node = expression(&mut r.s, &g, ty);
    let is_sort = r.s.is_zero(&on_type, node.kind - c(SORT));
    r.s.eq(on_type, is_sort, c(0));
    r.give_fact(np_alias_no(&k, n_, c_));
}

/// `¬AliasPair N C` because `sameSort` fails: `N`'s type is `sort s`, `C`'s is `sort t`, and
/// `s ≠ t` structurally (`ClNeq`).
fn aliasno_sort(r: &mut Rule<'_>) {
    let k = key(r);
    let (n_, c_, s, t) = (r.n("n"), r.n("c"), r.n("s"), r.n("t"));
    let (_, ty, _) = view_defn(r, &k, n_.clone(), "n_");
    r.ex(ty, SORT, std::slice::from_ref(&s));
    let (_, ty) = view_ind(r, &k, c_.clone(), "c_");
    r.ex(ty, SORT, std::slice::from_ref(&t));
    r.need_fact(cl_neq(s, t));
    r.give_fact(np_alias_no(&k, n_, c_));
}

/// `structure RowRefAt p g rd c x T e` with `T = x.tyN` (`NestedPublicSelection.lean:53–64`):
/// `ctor : e.ctor = x.cv.name` (`x`'s slot is `Ms[c].ctors[j]`'s, which the selection scan
/// matched); `tele : teleRelB (specsOf g x) T.eraseFVarTys e.ty.eraseFVarTys = true`; `kinds`:
/// `openPisAtFvars x.nF e.ty (nP + k) = some (fvs, r)` and `classFieldsOf … ihs 0 fvs = .ok
/// x.kinds` at `x`'s minor slot; `leaf`. `e.ty` and `x.tyN` are related only by `teleRelB`.
/// `NpRowRef` omits the `ctor` clause: it is discharged by `rowcls-match`, whose scan hit is
/// `Ms[c].ctors[at] = e.ctor`, with this row's `NpGenCtor`/`NpClsCtor` slot shared.
fn rowref(r: &mut Rule<'_>) {
    let k = key(r);
    let [c_, j, ty, a, b, fvs, body] =
        ["c", "j", "ty", "a", "b", "fvs", "body"].map(|key| r.n(key));
    let (slot, n_f, ty_n, s) = gen_ctor(r, &k, c_.clone(), j.clone());
    r.need_fact(np_cls_ctor(&k, c_.clone(), j.clone(), slot, n_f.clone()));
    r.need_fact(np_erase(ty_n, a.clone()));
    r.need_fact(np_erase(ty.clone(), b.clone()));
    r.need_fact(np_tele_rel(&k, c_.clone(), j.clone(), c(0), a, b));
    let (n_p, kk, _) = hdr(r, &k);
    r.need_fact(np_open(ty.clone(), n_f, n_p + kk, fvs.clone(), body));
    r.need_fact(np_fields_of(&k, c_.clone(), j.clone(), s, fvs, c(0)));
    r.need_fact(np_row_ref_leaf(&k, c_.clone(), j.clone(), ty.clone(), c(0)));
    r.give_fact(np_row_ref(&k, c_, j, ty));
}

/// The `leaf` clause of `RowRefAt` / `RowMatch` over the fields `≥ i`, for `i ≥ x.nF`: no field
/// is left.
fn kinds_nil(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [c_, j, ty, i] = ["c", "j", "ty", "i"].map(|key| r.n(key));
    let (_, n_f, _, _) = gen_ctor(r, &k, c_.clone(), j.clone());
    r.le(n_f, i.clone());
    r.give_fact(if rule == "np-select-rowmatch-nil" {
        np_row_match(&k, c_, j, ty, i)
    } else {
        np_row_ref_leaf(&k, c_, j, ty, i)
    });
}

/// Field `i` is ordinary (`x.kinds.getD i .ordinary = .ordinary`): the clause holds for it.
fn kinds_ord(r: &mut Rule<'_>, rule: &str) {
    let k = key(r);
    let [c_, j, ty, i, t, tele] = ["c", "j", "ty", "i", "t", "tele"].map(|key| r.n(key));
    r.need_fact(np_kind(&k, c_.clone(), j.clone(), i.clone(), c(0), t, tele));
    let (next, here) = if rule == "np-select-rowmatch-ord" {
        (
            np_row_match(&k, c_.clone(), j.clone(), ty.clone(), i.clone() + c(1)),
            np_row_match(&k, c_, j, ty, i),
        )
    } else {
        (
            np_row_ref_leaf(&k, c_.clone(), j.clone(), ty.clone(), i.clone() + c(1)),
            np_row_ref_leaf(&k, c_, j, ty, i),
        )
    };
    r.need_fact(next);
    r.give_fact(here);
}

/// Field `i` is `recursive t tele`: `canonLeaf (nP + k) x.nF e.ty i tele = some (bs, l)` and
/// `l.getAppFn = .const (g.cls[t]).ind us`. Returns `(key, c, j, ty, i, t, us, the first
/// (g.cls[t]).nPc arguments of l, head)`.
fn kinds_rec(r: &mut Rule<'_>) -> (Key, [E; 6], E, E) {
    let k = key(r);
    let [c_, j, ty, i, t, tele, bs, l, head, us, largs, pre] = [
        "c", "j", "ty", "i", "t", "tele", "bs", "l", "head", "us", "largs", "pre",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_kind(
        &k,
        c_.clone(),
        j.clone(),
        i.clone(),
        c(1),
        t.clone(),
        tele.clone(),
    ));
    let (_, n_f, _, _) = gen_ctor(r, &k, c_.clone(), j.clone());
    let (n_p, kk, _) = hdr(r, &k);
    r.need_fact(np_canon_leaf(
        n_p + kk,
        n_f,
        ty.clone(),
        i.clone(),
        tele,
        bs,
        l.clone(),
    ));
    r.need(Bus::Spine, [l, head.clone(), largs.clone()]);
    let m = cls_of(r, &k, t.clone(), "t_");
    r.ex(head.clone(), CONST, &[m.ind, us.clone()]);
    r.need_fact(np_take(largs, m.n_pc, pre.clone()));
    (k, [c_, j, ty, i, t, us], pre, head)
}

/// `RowRefAt.leaf` at a recursive field: `(mkAppN (const ind us) (l.getAppArgs.take
/// nPc)).nestOcc memberNames 0 0 = true`.
fn rowrefleaf_rec(r: &mut Rule<'_>) {
    let (k, [c_, j, ty, i, _, _], pre, head) = kinds_rec(r);
    let app = r.n("app");
    r.need(Bus::Apps, [head, pre, app.clone()]);
    let hdr = hdr_a(r, &k);
    r.need_fact(np_occ(app, hdr.names, c(0), c(0), c(1)));
    r.need_fact(np_row_ref_leaf(
        &k,
        c_.clone(),
        j.clone(),
        ty.clone(),
        i.clone() + c(1),
    ));
    r.give_fact(np_row_ref_leaf(&k, c_, j, ty, i));
}

/// `RowMatch` at a recursive field: `KeyMatch env p formerTys (g.cls[t]) us (l.getAppArgs.take
/// nPc)`.
fn rowmatch_rec(r: &mut Rule<'_>) {
    let (k, [c_, j, ty, i, t, us], pre, _) = kinds_rec(r);
    r.need_fact(np_key_match(&k, t, us, pre));
    r.need_fact(np_row_match(
        &k,
        c_.clone(),
        j.clone(),
        ty.clone(),
        i.clone() + c(1),
    ));
    r.give_fact(np_row_match(&k, c_, j, ty, i));
}

/// `teleRelB [] _ _ = true`, over `specs.drop i` with `|specs| = x.nF ≤ i`.
fn telerel_nil(r: &mut Rule<'_>) {
    let k = key(r);
    let [c_, j, i, a, b] = ["c", "j", "i", "a", "b"].map(|key| r.n(key));
    let (_, n_f, _, _) = gen_ctor(r, &k, c_.clone(), j.clone());
    r.le(n_f, i.clone());
    r.give_fact(np_tele_rel(&k, c_, j, i, a, b));
}

/// `teleRelB (s :: ss) (.forallE A B) (.forallE A' B') = (match s with | none => true | some (n,
/// k) => fieldRelB n k A A') && teleRelB ss B B'`, with `s = specsOf g x [i]`: `none` for an
/// ordinary field, `some ((g.cls[t]).nPc, tele)` for `recursive t tele`.
fn telerel_step(r: &mut Rule<'_>, some: bool) {
    let k = key(r);
    let [c_, j, i, a, b, a1, a2, b1, b2, t, tele] =
        ["c", "j", "i", "a", "b", "a1", "a2", "b1", "b2", "t", "tele"].map(|key| r.n(key));
    r.need_fact(np_kind(
        &k,
        c_.clone(),
        j.clone(),
        i.clone(),
        c(u32::from(some)),
        t.clone(),
        tele.clone(),
    ));
    r.ex(a.clone(), PI, &[a1.clone(), a2.clone()]);
    r.ex(b.clone(), PI, &[b1.clone(), b2.clone()]);
    if some {
        let m = cls_of(r, &k, t, "t_");
        r.need_fact(np_field_rel(m.n_pc, tele, a1, b1));
    }
    r.need_fact(np_tele_rel(
        &k,
        c_.clone(),
        j.clone(),
        i.clone() + c(1),
        a2,
        b2,
    ));
    r.give_fact(np_tele_rel(&k, c_, j, i, a, b));
}

/// `fieldRelB n 0 a b = a.getAppFn == b.getAppFn && a.getAppArgs.length == b.getAppArgs.length
/// && a.getAppArgs.drop n == b.getAppArgs.drop n` (one head `h`, one dropped array `ds`).
fn fieldrel_leaf(r: &mut Rule<'_>) {
    let [n, a, b, h, xs, ys, ds] = ["n", "a", "b", "h", "xs", "ys", "ds"].map(|key| r.n(key));
    r.need(Bus::Spine, [a.clone(), h.clone(), xs.clone()]);
    r.need(Bus::Spine, [b.clone(), h, ys.clone()]);
    let (lx, ly) = (len(r, xs.clone()), len(r, ys.clone()));
    r.eq(lx, ly);
    r.need_fact(np_drop_l(xs, n.clone(), ds.clone()));
    r.need_fact(np_drop_l(ys, n.clone(), ds));
    r.give_fact(np_field_rel(n, c(0), a, b));
}

/// `fieldRelB n (k + 1) (.forallE A B) (.forallE A' B') = A == A' && fieldRelB n k B B'` (one
/// domain `a1`).
fn fieldrel_pi(r: &mut Rule<'_>) {
    let [n, kk, a, b, a1, a2, b2] = ["n", "k", "a", "b", "a1", "a2", "b2"].map(|key| r.n(key));
    r.lt(c(0), kk.clone());
    r.ex(a.clone(), PI, &[a1.clone(), a2.clone()]);
    r.ex(b.clone(), PI, &[a1, b2.clone()]);
    r.need_fact(np_field_rel(n.clone(), kk.clone() - c(1), a2, b2));
    r.give_fact(np_field_rel(n, kk, a, b));
}

/// `canonLeaf d nF T i tele := do let ws ← targetPiDomsWith (cfvs d nF) T.eraseFVarTys;
/// (ws.getD i default).stripPis tele` (`NestedPublicGenerator.lean:164–167`).
fn canonleaf(r: &mut Rule<'_>) {
    let [d, n_f, ty, i, tele, bs, l, te, cf, ws, rest, w] = [
        "d", "n_f", "ty", "i", "tele", "bs", "l", "te", "cf", "ws", "rest", "w",
    ]
    .map(|key| r.n(key));
    r.need_fact(np_erase(ty.clone(), te.clone()));
    r.need_fact(np_fvar_seq(cf.clone(), d.clone()));
    let lc = len(r, cf.clone());
    r.eq(lc, n_f.clone());
    r.need_fact(np_pi_doms_with(cf, te, ws.clone(), rest));
    r.need(Bus::Get, [ws, i.clone(), w.clone()]);
    r.need_fact(np_strip(w, tele.clone(), bs.clone(), l.clone()));
    r.give_fact(np_canon_leaf(d, n_f, ty, i, tele, bs, l));
}
