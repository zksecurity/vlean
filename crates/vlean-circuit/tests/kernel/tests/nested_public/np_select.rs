//! Controls of the `select` rules (`docs/nested-public/select.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`. Facts of other families (header tables,
//! views, `NpRepF`, `NpRepConst`, `NpNeq`, `ClEqL`, `ClNeq`, the telescope and occurrence
//! relations) are stated by hand.
use vlean_circuit::air::Bus;

use super::harness::air_of;
use super::np_apart::{missing, Apart};
use super::*;

/// The rules of `docs/nested-public/select.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-select-row",
    "np-select-rowcls-nil",
    "np-select-rowcls-absent",
    "np-select-rowcls-match",
    "np-select-rowcls-apart",
    "np-select-rowclsctor-nil",
    "np-select-rowclsctor-hit",
    "np-select-rowclsctor-miss",
    "np-select-keymatch",
    "np-select-keymatchno-levels",
    "np-select-keymatchno-pairs",
    "np-select-pairs-nil",
    "np-select-pairs-cons",
    "np-select-pairsno-len",
    "np-select-pairsno-at",
    "np-select-pairlit-eq",
    "np-select-pairlit-alias",
    "np-select-pairno-scope",
    "np-select-pairno-neq-form",
    "np-select-pairno-neq-alias",
    "np-select-alias",
    "np-select-aliasno-same",
    "np-select-aliasno-notdefn",
    "np-select-aliasno-badval",
    "np-select-aliasno-notind",
    "np-select-aliasno-arity-n",
    "np-select-aliasno-arity-c",
    "np-select-aliasno-sort",
    "np-select-rowref",
    "np-select-rowrefleaf-nil",
    "np-select-rowrefleaf-ord",
    "np-select-rowrefleaf-rec",
    "np-select-telerel-nil",
    "np-select-telerel-none",
    "np-select-telerel-some",
    "np-select-fieldrel-leaf",
    "np-select-fieldrel-pi",
    "np-select-canonleaf",
    "np-select-rowmatch-nil",
    "np-select-rowmatch-ord",
    "np-select-rowmatch-rec",
];

type Fields = Vec<(&'static str, u64)>;

fn with(base: &[(&'static str, u64)], more: &[(&'static str, u64)]) -> Fields {
    [base, more].concat()
}

/// The values of a keyed fact: `(block, first)` and `fields`.
fn keyed(t: &Apart, fields: &[(&str, u64)]) -> Vec<u64> {
    [t.block, t.first]
        .into_iter()
        .chain(fields.iter().map(|(_, v)| *v))
        .collect()
}

/// State `NpCls(K, c, …)` and return its row fields, named with `prefix`.
fn cls(t: &mut Apart, prefix: &str, c: u64, lvls: u64, ds: u64, n_pc: u64, n_ctors: u64) -> Fields {
    let s0 = t.rows.sort_zero();
    let values = [
        ("ind", t.nat),
        ("m_lvls", lvls),
        ("m_ds", ds),
        ("n_pc", n_pc),
        ("n_idx", 0),
        ("member", 0),
        ("n_ctors", n_ctors),
        ("former_ty", s0),
    ];
    let mut all = vec![c];
    all.extend(values.iter().map(|(_, v)| *v));
    let full = keyed(t, &[]).into_iter().chain(all).collect::<Vec<_>>();
    t.assume(Bus::NpCls, &full);
    let name = |n: &str| -> &'static str { format!("{prefix}{n}").leak() };
    values.iter().map(|&(n, v)| (name(n), v)).collect()
}

/// State `NpHdr(K, …)` with `nP = 1`, `k = 0` and `nCls = n_cls`; return its row fields.
fn hdr(t: &mut Apart, n_cls: u64) -> Fields {
    hdr_k(t, n_cls, 0)
}

/// `hdr` with `k` original members.
fn hdr_k(t: &mut Apart, n_cls: u64, k: u64) -> Fields {
    let z = t.rows.zero();
    let fields = vec![
        ("q", 1),
        ("nu", 0),
        ("n_p", 1),
        ("large", 0),
        ("k", k),
        ("n_recs", 1),
        ("n_aux", 1),
        ("n_slots", 0),
        ("n_cls", n_cls),
        ("n_minors", 0),
        ("n_rules_tot", 0),
        ("n_tbls", 0),
        ("rec_prefix", 2),
        ("sort", z),
        ("is_prop", 0),
        ("recursive", 0),
    ];
    let values = keyed(t, &fields);
    t.assume(Bus::NpHdr, &values);
    fields
}

/// State the generated constructor `NpGenCtor(K, c, j, …)`; return its row fields.
fn gen(t: &mut Apart, c: u64, j: u64, n_f: u64, ty_n: u64) -> Fields {
    let s0 = t.rows.sort_zero();
    let fields = vec![
        ("slot", t.nat_succ),
        ("n_f", n_f),
        ("ty_d", s0),
        ("ty_n", ty_n),
        ("s", 0),
    ];
    let values = keyed(t, &with(&[("c", c), ("j", j)], &fields));
    t.assume(Bus::NpGenCtor, &values);
    fields
}

/// The identity images `targetCanonParams [p0] e = e`, `targetAbs [] [] [] e = e` of a term
/// that is closed or only mentions `fvar 0 = p0`.
fn canon(t: &mut Apart, hdr: &Fields, e: u64) {
    let (params, t_holes) = (hdr[0].1, hdr[2].1);
    let lnil = t.rows.levels(&[]);
    let b = t.block;
    t.assume(Bus::NpRepF, &[e, params, e]);
    t.assume(Bus::NpRepConst, &[e, b, lnil, t_holes, e]);
}

/// The common terms: `p0 = fvar 0 : Sort 0`, `const Nat []`, `const Nat.zero []`, `const
/// Nat.succ []`, `Sort 0`, `[]`.
struct Terms {
    p0: u64,
    nat: u64,
    zero: u64,
    succ: u64,
    s0: u64,
    nil: u64,
    lnil: u64,
}

fn terms(t: &mut Apart) -> Terms {
    let s0 = t.rows.sort_zero();
    let p0 = t.rows.fvar(0, s0);
    let lnil = t.rows.levels(&[]);
    let nil = t.rows.exprs(&[]);
    let (nat, zero, succ) = (t.nat, t.nat_zero, t.nat_succ);
    Terms {
        p0,
        nat: t.rows.cnst(nat, lnil),
        zero: t.rows.cnst(zero, lnil),
        succ: t.rows.cnst(succ, lnil),
        s0,
        nil,
        lnil,
    }
}

/// `PairsLit` rows over `as`, `bs` (both lists of identity images) from `j`; the pairs are
/// stated by `NpPairLit`.
fn pairs(t: &mut Apart, las: &[u64], lbs: &[u64]) -> (u64, u64) {
    let (xs, ys) = (t.rows.exprs(las), t.rows.exprs(lbs));
    for j in 0..las.len() {
        let (a, b) = (t.get(las, j), t.get(lbs, j));
        let fields = [("as", xs), ("bs", ys), ("j", j as u64), ("a", a), ("b", b)];
        t.krow("np-select-pairs-cons", &fields);
    }
    let j = las.len() as u64;
    t.krow("np-select-pairs-nil", &[("as", xs), ("bs", ys), ("j", j)]);
    (xs, ys)
}

fn pair_lit_eq(t: &mut Apart, hdr: &Fields, a: u64) {
    canon(t, hdr, a);
    let fields = [("a", a), ("b", a), ("ca", a), ("cb", a), ("x", a)];
    t.krow("np-select-pairlit-eq", &with(&fields, hdr));
}

fn pair_lit_alias(t: &mut Apart, hdr: &Fields, a: u64, b: u64, swap: u64) {
    canon(t, hdr, a);
    canon(t, hdr, b);
    let (n, c) = (t.nat_zero, t.nat);
    let bl = t.block;
    let f = t.first;
    t.assume(Bus::NpAlias, &[bl, f, n, c]);
    let fields = [
        ("a", a),
        ("b", b),
        ("ca", a),
        ("cb", b),
        ("xa", a),
        ("xb", b),
        ("n", n),
        ("c", c),
        ("swap", swap),
    ];
    t.krow("np-select-pairlit-alias", &with(&fields, hdr));
}

/// A `pairno-neq-<arms>` row on identity images; `names` are the slots `(sa, sb)` of the
/// images for the alias arms.
fn pair_no(t: &mut Apart, hdr: &Fields, arms: &str, a: u64, b: u64, names: Option<(u64, u64)>) {
    canon(t, hdr, a);
    canon(t, hdr, b);
    t.assume(Bus::NpNeq, &[a, b]);
    let mut fields = vec![
        ("a", a),
        ("b", b),
        ("ca", a),
        ("cb", b),
        ("xa", a),
        ("xb", b),
    ];
    if let Some((sa, sb)) = names {
        fields.extend([("sa", sa), ("sb", sb)]);
    }
    t.krow(&format!("np-select-pairno-neq-{arms}"), &with(&fields, hdr));
}

/// `¬ParamPairLit` of two images: by form when one is not `const _ []`, else by `NpAliasNo`
/// in both orientations.
fn pair_no_neq(t: &mut Apart, hdr: &Fields, a: u64, b: u64) {
    let slot = |t: &Apart, e: u64| match t.rows.expr(e).node {
        ExprNode::Const { slot, .. } => Some(slot),
        _ => None,
    };
    match (slot(t, a), slot(t, b)) {
        (Some(sa), Some(sb)) => pair_no(t, hdr, "alias", a, b, Some((sa, sb))),
        _ => pair_no(t, hdr, "form", a, b, None),
    }
}

#[test]
fn keys_and_pairs() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let x = terms(&mut t);
    let hdr = t.hdr_a();
    // `ParamPairLit`: `p0 ~ p0` literally; `Nat.zero ~ Nat` and `Nat ~ Nat.zero` by an alias.
    pair_lit_eq(&mut t, &hdr, x.p0);
    pair_lit_alias(&mut t, &hdr, x.zero, x.nat, 0);
    pair_lit_alias(&mut t, &hdr, x.nat, x.zero, 1);
    // `¬ParamPairLit`: `bvar 0` out of scope; `p0` against `Nat`; `Nat` against `Nat.succ`.
    let bv = t.rows.bvar(0);
    let fields = [("a", bv), ("b", x.p0), ("w", 0)];
    t.krow("np-select-pairno-scope", &with(&fields, &hdr));
    pair_no_neq(&mut t, &hdr, x.p0, x.nat);
    let (b, f) = (t.block, t.first);
    for (n, c) in [(t.nat, t.nat_succ), (t.nat_succ, t.nat)] {
        t.assume(Bus::NpViewNot, &[b, f, n, 3]);
        t.krow("np-select-aliasno-notdefn", &[("n", n), ("c", c)]);
    }
    pair_no_neq(&mut t, &hdr, x.nat, x.succ);
    // `PairsLit [p0, Nat.zero] [p0, Nat]`, and `KeyMatch` of class 0 on it.
    let (xs, ys) = pairs(&mut t, &[x.p0, x.zero], &[x.p0, x.nat]);
    let c0 = cls(&mut t, "", 0, x.lnil, xs, 2, 0);
    t.assume(Bus::ClEqL, &[x.lnil, x.lnil, 0, 2]);
    let key = [("c", 0), ("us", x.lnil), ("ds", ys)];
    t.krow("np-select-keymatch", &with(&key, &c0));
    // `¬PairsLit`: lengths `[p0]` against `[]`; at 0, `[p0]` against `[Nat]`.
    let one = t.rows.exprs(&[x.p0]);
    t.krow(
        "np-select-pairsno-len",
        &[("as", one), ("bs", x.nil), ("j", 0)],
    );
    // and `[p0]` against `[p0, Nat.zero]` from 1, past the end of the first.
    t.krow(
        "np-select-pairsno-len",
        &[("as", one), ("bs", xs), ("j", 1)],
    );
    let other = t.rows.exprs(&[x.nat]);
    let (a, b) = (t.get(&[x.p0], 0), t.get(&[x.nat], 0));
    let fields = [
        ("as", one),
        ("bs", other),
        ("j", 0),
        ("i", 0),
        ("a", a),
        ("b", b),
    ];
    t.krow("np-select-pairsno-at", &fields);
    // `¬KeyMatch`: levels `[zero]` against `[]`; parameters `[Nat]` against two.
    let z = t.rows.zero();
    let zs = t.rows.levels(&[z]);
    t.assume(Bus::ClEqL, &[x.lnil, zs, 0, 1]);
    let key = [("c", 0), ("us", zs), ("ds", ys), ("res", 1)];
    t.krow("np-select-keymatchno-levels", &with(&key, &c0));
    t.krow(
        "np-select-pairsno-len",
        &[("as", xs), ("bs", other), ("j", 0)],
    );
    let key = [("c", 0), ("us", x.lnil), ("ds", other)];
    t.krow("np-select-keymatchno-pairs", &with(&key, &c0));
    t.rows.accept(&m);

    // Rejected controls.
    let fresh = || {
        let mut t = Apart::new();
        let x = terms(&mut t);
        let hdr = t.hdr_a();
        (t, x, hdr)
    };
    // `pairlit-eq` on a side out of scope.
    let (mut t, _, hdr) = fresh();
    let bv = t.rows.bvar(0);
    pair_lit_eq(&mut t, &hdr, bv);
    let air = air_of(&m, "np-select-pairlit-eq");
    t.rows.reject(
        &m,
        "out of the parameter scope",
        Expect::Air(air),
        "eq out of scope",
    );
    // `pairlit-alias` without the alias.
    let (mut t, x, hdr) = fresh();
    t.skip.push(Bus::NpAlias);
    pair_lit_alias(&mut t, &hdr, x.zero, x.nat, 0);
    t.rows.reject(
        &m,
        &missing("NpAlias"),
        Expect::Bus(Bus::NpAlias),
        "alias unstated",
    );
    // `pairlit-alias` with the images in the other order than `swap` says.
    let (mut t, x, hdr) = fresh();
    pair_lit_alias(&mut t, &hdr, x.zero, x.nat, 1);
    let air = air_of(&m, "np-select-pairlit-alias");
    t.rows
        .reject(&m, "shape mismatch", Expect::Air(air), "alias swapped");
    // `pairno-scope` naming a conjunct that holds.
    let (mut t, x, hdr) = fresh();
    let fields = [("a", x.p0), ("b", x.p0), ("w", 2)];
    t.krow("np-select-pairno-scope", &with(&fields, &hdr));
    t.rows.reject(
        &m,
        "scope conjunct holds",
        Expect::Bus(Bus::Range12),
        "scope holds",
    );
    // `pairno-neq` on two nullary constants with only one orientation refuted.
    let (mut t, x, hdr) = fresh();
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpAliasNo, &[b, f, t.nat, t.nat_succ]);
    pair_no_neq(&mut t, &hdr, x.nat, x.succ);
    t.rows.reject(
        &m,
        &missing("NpAliasNo"),
        Expect::Bus(Bus::NpAliasNo),
        "one orientation",
    );
    // `pairno-neq` without the structural disequality.
    let (mut t, x, hdr) = fresh();
    t.skip.push(Bus::NpNeq);
    pair_no_neq(&mut t, &hdr, x.p0, x.nat);
    t.rows.reject(
        &m,
        &missing("NpNeq"),
        Expect::Bus(Bus::NpNeq),
        "neq unstated",
    );
    // `pairno-neq-alias` naming other slots than the images carry.
    let (mut t, x, hdr) = fresh();
    let (b, f, nat, succ) = (t.block, t.first, t.nat, t.nat_succ);
    t.assume(Bus::NpAliasNo, &[b, f, nat, succ]);
    t.assume(Bus::NpAliasNo, &[b, f, succ, nat]);
    pair_no(&mut t, &hdr, "alias", x.nat, x.succ, Some((succ, nat)));
    let air = air_of(&m, "np-select-pairno-neq-alias");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "alias names swapped",
    );
    // `pairno-neq-form` on two nullary constants (the alias form holds).
    let (mut t, x, hdr) = fresh();
    pair_no(&mut t, &hdr, "form", x.nat, x.succ, None);
    let air = air_of(&m, "np-select-pairno-neq-form");
    t.rows
        .reject(&m, "alias form", Expect::Air(air), "form on constants");
    // `pairsno-len` past both ends, where both drops are empty.
    let (mut t, x, _) = fresh();
    let two = t.rows.exprs(&[x.p0, x.nat]);
    let one = t.rows.exprs(&[x.p0]);
    t.krow(
        "np-select-pairsno-len",
        &[("as", two), ("bs", one), ("j", 2)],
    );
    let air = air_of(&m, "np-select-pairsno-len");
    t.rows
        .reject(&m, "equal lengths", Expect::Air(air), "len past the ends");
    // `pairs-cons` without the pair, `pairs-nil` before the end.
    let (mut t, x, _) = fresh();
    pairs(&mut t, &[x.p0], &[x.nat]);
    t.rows.reject(
        &m,
        &missing("NpPairLit"),
        Expect::Bus(Bus::NpPairLit),
        "cons unpaired",
    );
    let (mut t, x, _) = fresh();
    let one = t.rows.exprs(&[x.p0]);
    t.krow("np-select-pairs-nil", &[("as", one), ("bs", one), ("j", 0)]);
    t.rows
        .reject(&m, "shape mismatch", Expect::Bus(Bus::Range12), "nil early");
    // `pairsno-len` on equal lengths; `pairsno-at` before `j`.
    let (mut t, x, _) = fresh();
    let one = t.rows.exprs(&[x.p0]);
    t.krow(
        "np-select-pairsno-len",
        &[("as", one), ("bs", one), ("j", 0)],
    );
    let air = air_of(&m, "np-select-pairsno-len");
    t.rows
        .reject(&m, "equal lengths", Expect::Air(air), "len equal");
    let (mut t, x, _) = fresh();
    let (one, other) = (t.rows.exprs(&[x.p0]), t.rows.exprs(&[x.nat]));
    let (a, b) = (t.get(&[x.p0], 0), t.get(&[x.nat], 0));
    let (bl, f) = (t.block, t.first);
    t.assume(Bus::NpPairNo, &[bl, f, a, b]);
    let fields = [
        ("as", one),
        ("bs", other),
        ("j", 1),
        ("i", 0),
        ("a", a),
        ("b", b),
    ];
    t.krow("np-select-pairsno-at", &fields);
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "at before j",
    );
    // `keymatch` on levels that are not equivalent.
    let (mut t, x, _) = fresh();
    let c0 = cls(&mut t, "", 0, x.lnil, x.nil, 0, 0);
    t.assume(Bus::ClEqL, &[x.lnil, x.lnil, 0, 1]);
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpPairs, &[b, f, x.nil, x.nil, 0]);
    let key = [("c", 0), ("us", x.lnil), ("ds", x.nil)];
    t.krow("np-select-keymatch", &with(&key, &c0));
    t.rows.reject(
        &m,
        &missing("ClEqL"),
        Expect::Bus(Bus::ClEqL),
        "keymatch levels",
    );
    // `keymatchno-levels` on equivalent levels.
    let (mut t, x, _) = fresh();
    let c0 = cls(&mut t, "", 0, x.lnil, x.nil, 0, 0);
    t.assume(Bus::ClEqL, &[x.lnil, x.lnil, 0, 2]);
    let key = [("c", 0), ("us", x.lnil), ("ds", x.nil), ("res", 2)];
    t.krow("np-select-keymatchno-levels", &with(&key, &c0));
    let air = air_of(&m, "np-select-keymatchno-levels");
    t.rows.reject(
        &m,
        "levels are equivalent",
        Expect::Air(air),
        "levels equal",
    );
    // `keymatchno-pairs` without the failing pairs.
    let (mut t, x, _) = fresh();
    let c0 = cls(&mut t, "", 0, x.lnil, x.nil, 0, 0);
    let key = [("c", 0), ("us", x.lnil), ("ds", x.nil)];
    t.krow("np-select-keymatchno-pairs", &with(&key, &c0));
    t.rows.reject(
        &m,
        &missing("NpPairsNo"),
        Expect::Bus(Bus::NpPairsNo),
        "pairs match",
    );
}

/// The view facts of an alias `Nat.zero := Nat` of sort `Sort 0` (`n_` / `c_` fields), stated.
fn alias_views(t: &mut Apart, x: &Terms, value: u64, c_ty: u64) -> Fields {
    let (b, f, nz, nat) = (t.block, t.first, t.nat_zero, t.nat);
    t.assume(Bus::NpViewDefn, &[b, f, 2, nz, 0, x.s0, value]);
    t.assume(Bus::NpViewInd, &[b, f, 1, nat, 0, c_ty, 0, 0, x.nil, x.nil]);
    vec![
        ("n", nz),
        ("c", nat),
        ("n_lvl", 2),
        ("n_arity", 0),
        ("n_ty", x.s0),
        ("value", value),
        ("c_lvl", 1),
        ("c_arity", 0),
        ("c_ty", c_ty),
        ("nparams", 0),
        ("n_idx", 0),
        ("all", x.nil),
        ("ctors", x.nil),
    ]
}

#[test]
fn aliases() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let x = terms(&mut t);
    let z = t.rows.zero();
    let one = t.rows.succ(z);
    let s1 = t.rows.sort(one);
    let (b, f, nz, nat, succ) = (t.block, t.first, t.nat_zero, t.nat, t.nat_succ);
    let views = alias_views(&mut t, &x, x.nat, x.s0);
    t.krow("np-select-alias", &with(&views, &[("s", z)]));
    t.krow("np-select-aliasno-same", &[("n", nat)]);
    t.assume(Bus::NpViewNot, &[b, f, nat, 3]);
    t.krow("np-select-aliasno-notdefn", &[("n", nat), ("c", succ)]);
    t.assume(Bus::NpViewNot, &[b, f, succ, 0]);
    t.krow("np-select-aliasno-notind", &[("n", nz), ("c", succ)]);
    let zs = t.rows.levels(&[z]);
    let nat_z = t.rows.cnst(nat, zs);
    for (w, value) in [(0, x.p0), (1, x.succ), (2, nat_z)] {
        t.assume(Bus::NpViewDefn, &[b, f, 2, nz, 0, x.s0, value]);
        let fields = [
            ("n", nz),
            ("c", nat),
            ("w", w),
            ("lvl", 2),
            ("arity", 0),
            ("ty", x.s0),
            ("value", value),
        ];
        t.krow("np-select-aliasno-badval", &fields);
    }
    t.assume(Bus::NpViewDefn, &[b, f, 2, nz, 1, x.s0, x.nat]);
    t.assume(Bus::NpViewInd, &[b, f, 1, nat, 0, x.p0, 0, 0, x.nil, x.nil]);
    let fields = [
        ("n", nz),
        ("c", nat),
        ("w", 0),
        ("lvl", 2),
        ("arity", 1),
        ("ty", x.s0),
        ("value", x.nat),
    ];
    t.krow("np-select-aliasno-arity-n", &fields);
    let fields = [
        ("n", nz),
        ("c", nat),
        ("w", 1),
        ("lvl", 1),
        ("arity", 0),
        ("ty", x.p0),
        ("nparams", 0),
        ("n_idx", 0),
        ("all", x.nil),
        ("ctors", x.nil),
    ];
    t.krow("np-select-aliasno-arity-c", &fields);
    let views = alias_views(&mut t, &x, x.nat, s1);
    t.assume(Bus::ClNeq, &[z, one]);
    t.krow(
        "np-select-aliasno-sort",
        &with(&views, &[("s", z), ("t", one)]),
    );
    t.rows.accept(&m);

    // `alias` whose value is another constant.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let z = t.rows.zero();
    let views = alias_views(&mut t, &x, x.zero, x.s0);
    t.krow("np-select-alias", &with(&views, &[("s", z)]));
    let air = air_of(&m, "np-select-alias");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "alias of another value",
    );
    // `aliasno-same` refutes only a pair of one name.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let hdr = t.hdr_a();
    let nat = t.nat;
    t.krow("np-select-aliasno-same", &[("n", nat)]);
    pair_no_neq(&mut t, &hdr, x.nat, x.succ);
    t.rows.reject(
        &m,
        &missing("NpAliasNo"),
        Expect::Bus(Bus::NpAliasNo),
        "same, not a pair",
    );
    // `notdefn` / `notind` without the view fact.
    for (rule, bus) in [
        ("np-select-aliasno-notdefn", Bus::NpViewNot),
        ("np-select-aliasno-notind", Bus::NpViewNot),
    ] {
        let mut t = Apart::new();
        let (nz, nat) = (t.nat_zero, t.nat);
        t.krow(rule, &[("n", nz), ("c", nat)]);
        t.rows
            .reject(&m, &missing("NpViewNot"), Expect::Bus(bus), rule);
    }
    // `badval` naming the constant when it is `C`.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let (b, f, nz, nat) = (t.block, t.first, t.nat_zero, t.nat);
    t.assume(Bus::NpViewDefn, &[b, f, 2, nz, 0, x.s0, x.nat]);
    let fields = [
        ("n", nz),
        ("c", nat),
        ("w", 1),
        ("lvl", 2),
        ("arity", 0),
        ("ty", x.s0),
        ("value", x.nat),
    ];
    t.krow("np-select-aliasno-badval", &fields);
    let air = air_of(&m, "np-select-aliasno-badval");
    t.rows
        .reject(&m, "value check holds", Expect::Air(air), "badval holds");
    // `arity` naming a zero arity.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let (b, f, nz, nat) = (t.block, t.first, t.nat_zero, t.nat);
    t.assume(Bus::NpViewDefn, &[b, f, 2, nz, 0, x.s0, x.nat]);
    let fields = [
        ("n", nz),
        ("c", nat),
        ("w", 0),
        ("lvl", 2),
        ("arity", 0),
        ("ty", x.s0),
        ("value", x.nat),
    ];
    t.krow("np-select-aliasno-arity-n", &fields);
    let air = air_of(&m, "np-select-aliasno-arity-n");
    t.rows
        .reject(&m, "named check holds", Expect::Air(air), "arity zero");
    // `arity` on the type branch, whose type is a sort.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let (b, f, nz, nat) = (t.block, t.first, t.nat_zero, t.nat);
    t.assume(Bus::NpViewInd, &[b, f, 1, nat, 0, x.s0, 0, 0, x.nil, x.nil]);
    let fields = [
        ("n", nz),
        ("c", nat),
        ("w", 1),
        ("lvl", 1),
        ("arity", 0),
        ("ty", x.s0),
        ("nparams", 0),
        ("n_idx", 0),
        ("all", x.nil),
        ("ctors", x.nil),
    ];
    t.krow("np-select-aliasno-arity-c", &fields);
    let air = air_of(&m, "np-select-aliasno-arity-c");
    t.rows.reject(
        &m,
        "named check holds",
        Expect::Air(air),
        "arity type is a sort",
    );
    // `alias` with `N = C`, a non-zero arity, a different sort, no inductive view, a view at
    // level 3.
    let alias_case = |edit: &dyn Fn(&mut Apart, &Terms, &mut Fields)| {
        let mut t = Apart::new();
        let x = terms(&mut t);
        let z = t.rows.zero();
        let mut views = alias_views(&mut t, &x, x.nat, x.s0);
        views.push(("s", z));
        edit(&mut t, &x, &mut views);
        t.krow("np-select-alias", &views);
        t
    };
    let set = |views: &mut Fields, name: &str, value: u64| {
        views.iter_mut().find(|(n, _)| *n == name).unwrap().1 = value;
    };
    let air = air_of(&m, "np-select-alias");
    let t = alias_case(&|t, x, views| {
        let (b, f, nat) = (t.block, t.first, t.nat);
        t.assume(Bus::NpViewDefn, &[b, f, 2, nat, 0, x.s0, x.nat]);
        set(views, "n", nat);
    });
    t.rows
        .reject(&m, "names are equal", Expect::Air(air), "alias N = C");
    let t = alias_case(&|t, x, views| {
        let (b, f, nz) = (t.block, t.first, t.nat_zero);
        t.assume(Bus::NpViewDefn, &[b, f, 2, nz, 1, x.s0, x.nat]);
        set(views, "n_arity", 1);
    });
    t.rows
        .reject(&m, "shape mismatch", Expect::Air(air), "alias arity 1");
    let t = alias_case(&|t, x, views| {
        let (b, f, nat) = (t.block, t.first, t.nat);
        let one = t.rows.zero();
        let one = t.rows.succ(one);
        let s1 = t.rows.sort(one);
        t.assume(Bus::NpViewInd, &[b, f, 1, nat, 0, s1, 0, 0, x.nil, x.nil]);
        set(views, "c_ty", s1);
    });
    t.rows
        .reject(&m, "shape mismatch", Expect::Air(air), "alias sorts differ");
    let mut t = Apart::new();
    t.skip.push(Bus::NpViewInd);
    let x = terms(&mut t);
    let z = t.rows.zero();
    let views = alias_views(&mut t, &x, x.nat, x.s0);
    t.krow("np-select-alias", &with(&views, &[("s", z)]));
    t.rows.reject(
        &m,
        &missing("NpViewInd"),
        Expect::Bus(Bus::NpViewInd),
        "alias no ind",
    );
    let t = alias_case(&|t, x, views| {
        let (b, f, nz) = (t.block, t.first, t.nat_zero);
        t.assume(Bus::NpViewDefn, &[b, f, 3, nz, 0, x.s0, x.nat]);
        set(views, "n_lvl", 3);
    });
    t.rows.reject(
        &m,
        "view above C2",
        Expect::Bus(Bus::Range12),
        "alias view 3",
    );
    // `sort` without the structural disequality.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let z = t.rows.zero();
    let views = alias_views(&mut t, &x, x.nat, x.s0);
    t.krow(
        "np-select-aliasno-sort",
        &with(&views, &[("s", z), ("t", z)]),
    );
    t.rows
        .reject(&m, &missing("ClNeq"), Expect::Bus(Bus::ClNeq), "sort equal");
}

/// The row `e = (Nat.succ, [], [], Sort 0)` against three classes: class 0 has constructors
/// `[Nat.zero, Nat.succ]` with an apart key, class 1 `[Nat.zero]`, class 2 `[Nat.succ]` with a
/// matching key. `skip` names a stated fact to leave out; `scan` adds the constructor scans.
fn selection(t: &mut Apart, x: &Terms, n_cls: u64) -> Fields {
    let (b, f, zero, succ) = (t.block, t.first, t.nat_zero, t.nat_succ);
    let nf = vec![
        ("ctor", succ),
        ("lvls", x.lnil),
        ("ds", x.nil),
        ("ty", x.s0),
    ];
    let ctors: [&[u64]; 3] = [&[zero, succ], &[zero], &[succ]];
    for (c, list) in ctors.iter().enumerate() {
        let c = c as u64;
        for (j, &slot) in list.iter().enumerate() {
            t.assume(Bus::NpClsCtor, &[b, f, c, j as u64, slot, 0]);
        }
        let m = cls(t, "", c, x.lnil, x.nil, 0, list.len() as u64);
        let end = [("c", c), ("ctor", succ), ("j", list.len() as u64)];
        t.krow("np-select-rowclsctor-nil", &with(&end, &m));
        let (mut hit, mut at) = (0, 0);
        for (j, &slot) in list.iter().enumerate().rev() {
            let j = j as u64;
            if slot == succ {
                t.krow(
                    "np-select-rowclsctor-hit",
                    &[("c", c), ("ctor", succ), ("j", j), ("n_f", 0)],
                );
                (hit, at) = (1, j);
            } else {
                let fields = [
                    ("c", c),
                    ("ctor", succ),
                    ("j", j),
                    ("hit", hit),
                    ("at", at),
                    ("slot", slot),
                    ("n_f", 0),
                ];
                t.krow("np-select-rowclsctor-miss", &fields);
            }
        }
    }
    t.assume(Bus::NpKeyMatchNo, &[b, f, 0, x.lnil, x.nil]);
    t.assume(Bus::NpKeyApart, &[b, f, 0, x.lnil, x.nil]);
    t.assume(Bus::NpKeyMatch, &[b, f, 2, x.lnil, x.nil]);
    t.assume(Bus::NpRowRef, &[b, f, 2, 0, x.s0]);
    t.assume(Bus::NpRowMatch, &[b, f, 2, 0, x.s0, 0]);
    t.krow("np-select-rowcls-nil", &nf);
    let step = |t: &mut Apart, rule: &str, c: u64, at: Option<u64>| {
        let mut fields = with(&nf, &[("c", c)]);
        fields.extend(at.map(|at| ("at", at)));
        t.krow(rule, &fields);
    };
    step(t, "np-select-rowcls-apart", 0, Some(1));
    step(t, "np-select-rowcls-absent", 1, None);
    step(t, "np-select-rowcls-match", 2, Some(0));
    let h = hdr(t, n_cls);
    t.krow("np-select-row", &with(&nf, &h));
    nf
}

#[test]
fn rows() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let x = terms(&mut t);
    selection(&mut t, &x, 3);
    t.rows.accept(&m);
    // `row` over a fourth class that no step reaches.
    let mut t = Apart::new();
    let x = terms(&mut t);
    selection(&mut t, &x, 4);
    t.rows.reject(
        &m,
        &missing("NpRowCls"),
        Expect::Bus(Bus::NpRowCls),
        "row past the classes",
    );
    // `rowcls-match` without the key match, row reference or row match; `rowcls-apart` without
    // the key mismatch or the apartness.
    for (bus, name) in [
        (Bus::NpKeyMatch, "NpKeyMatch"),
        (Bus::NpRowRef, "NpRowRef"),
        (Bus::NpRowMatch, "NpRowMatch"),
        (Bus::NpKeyMatchNo, "NpKeyMatchNo"),
        (Bus::NpKeyApart, "NpKeyApart"),
    ] {
        let mut t = Apart::new();
        t.skip.push(bus);
        let x = terms(&mut t);
        selection(&mut t, &x, 3);
        t.rows.reject(&m, &missing(name), Expect::Bus(bus), name);
    }
    // `rowcls-absent` on class 0, whose scan hits.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let nf = selection(&mut t, &x, 3);
    t.krow("np-select-rowcls-absent", &with(&nf, &[("c", 0)]));
    t.rows.reject(
        &m,
        &missing("NpRowClsCtor"),
        Expect::Bus(Bus::NpRowClsCtor),
        "absent on a hit",
    );
    // `rowclsctor-hit` where the constructor is another; `-miss` where it is the same;
    // `-nil` stands for no later index.
    let mut t = Apart::new();
    let x = terms(&mut t);
    selection(&mut t, &x, 3);
    let succ = t.nat_succ;
    t.krow(
        "np-select-rowclsctor-hit",
        &[("c", 1), ("ctor", succ), ("j", 0), ("n_f", 0)],
    );
    t.rows.reject(
        &m,
        &missing("NpClsCtor"),
        Expect::Bus(Bus::NpClsCtor),
        "hit elsewhere",
    );
    let mut t = Apart::new();
    let x = terms(&mut t);
    selection(&mut t, &x, 3);
    let succ = t.nat_succ;
    let fields = [
        ("c", 2),
        ("ctor", succ),
        ("j", 0),
        ("hit", 0),
        ("at", 0),
        ("slot", succ),
        ("n_f", 0),
    ];
    t.krow("np-select-rowclsctor-miss", &fields);
    let air = air_of(&m, "np-select-rowclsctor-miss");
    t.rows
        .reject(&m, "constructor matches", Expect::Air(air), "miss on a hit");
    let mut t = Apart::new();
    let x = terms(&mut t);
    selection(&mut t, &x, 3);
    let succ = t.nat_succ;
    let c0 = cls(&mut t, "", 0, x.lnil, x.nil, 0, 2);
    let end = [("c", 0), ("ctor", succ), ("j", 1)];
    t.krow("np-select-rowclsctor-nil", &with(&end, &c0));
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "nil before the last constructor",
    );
}

/// `fieldRelB 1 1 (Π Sort 0, f1 f2 f0) (Π Sort 0, f1 f3 f0)` and `teleRelB [none, some (1, 1)]`
/// on `Π Sort 0, Π (that), Sort 0` against `Π p0, Π (that), Sort 0`, for constructor `(0, 0)`.
fn tele_rows(t: &mut Apart, field: bool) -> [u64; 4] {
    let s0 = t.rows.sort_zero();
    let [f0, f1, f2, f3] = [0, 1, 2, 3].map(|i| t.rows.fvar(i, s0));
    let (la, lb) = (t.rows.apps(f1, &[f2, f0]), t.rows.apps(f1, &[f3, f0]));
    let ((h, xs), (_, ys)) = (t.spine(la), t.spine(lb));
    let (xs, ys, ds) = (t.rows.exprs(&xs), t.rows.exprs(&ys), t.rows.exprs(&[f0]));
    t.assume(Bus::NpDropL, &[xs, 1, ds]);
    t.assume(Bus::NpDropL, &[ys, 1, ds]);
    let (pa, pb) = (t.rows.pi(s0, la), t.rows.pi(s0, lb));
    if field {
        let fields = [
            ("n", 1),
            ("a", la),
            ("b", lb),
            ("h", h),
            ("xs", xs),
            ("ys", ys),
            ("ds", ds),
        ];
        t.row("np-select-fieldrel-leaf", &fields);
        let fields = [
            ("n", 1),
            ("k", 1),
            ("a", pa),
            ("b", pb),
            ("a1", s0),
            ("a2", la),
            ("b2", lb),
        ];
        t.row("np-select-fieldrel-pi", &fields);
    }
    let (ra, rb) = (t.rows.pi(pa, s0), t.rows.pi(pb, s0));
    let (ta, tb) = (t.rows.pi(s0, ra), t.rows.pi(f0, rb));
    let nil = t.rows.exprs(&[]);
    let g = gen(t, 0, 0, 2, s0);
    t.krow(
        "np-select-telerel-nil",
        &with(&[("c", 0), ("j", 0), ("i", 2), ("a", s0), ("b", s0)], &g),
    );
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpKind, &[b, f, 0, 0, 1, 1, 0, 1]);
    let lnil = t.rows.levels(&[]);
    let c0 = cls(t, "t_", 0, lnil, nil, 1, 1);
    let some = [
        ("c", 0),
        ("j", 0),
        ("i", 1),
        ("a", ra),
        ("b", rb),
        ("a1", pa),
        ("a2", s0),
        ("b1", pb),
        ("b2", s0),
        ("t", 0),
        ("tele", 1),
    ];
    t.krow("np-select-telerel-some", &with(&some, &c0));
    t.assume(Bus::NpKind, &[b, f, 0, 0, 0, 0, 0, 0]);
    let none = [
        ("c", 0),
        ("j", 0),
        ("i", 0),
        ("a", ta),
        ("b", tb),
        ("a1", s0),
        ("a2", ra),
        ("b1", f0),
        ("b2", rb),
        ("t", 0),
        ("tele", 0),
    ];
    t.krow("np-select-telerel-none", &none);
    [la, lb, pa, pb]
}

#[test]
fn telescopes() {
    let m = Mutations::new();
    let mut t = Apart::new();
    tele_rows(&mut t, true);
    t.rows.accept(&m);
    // `fieldrel-leaf` with another head on the right.
    let mut t = Apart::new();
    let [la, _, _, _] = tele_rows(&mut t, true);
    let s0 = t.rows.sort_zero();
    let [f0, f1, f2, f3] = [0, 1, 2, 3].map(|i| t.rows.fvar(i, s0));
    let lc = t.rows.apps(f2, &[f3, f0]);
    t.spine(lc);
    let (xs, ys, ds) = (
        t.rows.exprs(&[f2, f0]),
        t.rows.exprs(&[f3, f0]),
        t.rows.exprs(&[f0]),
    );
    let fields = [
        ("n", 1),
        ("a", la),
        ("b", lc),
        ("h", f1),
        ("xs", xs),
        ("ys", ys),
        ("ds", ds),
    ];
    t.row("np-select-fieldrel-leaf", &fields);
    t.rows.reject(
        &m,
        "missing structural premise Spine(",
        Expect::Bus(Bus::Spine),
        "leaf heads differ",
    );
    // `fieldrel-pi` with different domains.
    let mut t = Apart::new();
    let [la, lb, _, _] = tele_rows(&mut t, true);
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    let (pa, pb) = (t.rows.pi(s0, la), t.rows.pi(f0, lb));
    let fields = [
        ("n", 1),
        ("k", 1),
        ("a", pa),
        ("b", pb),
        ("a1", s0),
        ("a2", la),
        ("b2", lb),
    ];
    t.row("np-select-fieldrel-pi", &fields);
    let air = air_of(&m, "np-select-fieldrel-pi");
    t.rows
        .reject(&m, "shape mismatch", Expect::Air(air), "pi domains differ");
    // `telerel-some` without the field relation.
    let mut t = Apart::new();
    tele_rows(&mut t, false);
    t.rows.reject(
        &m,
        &missing("NpFieldRel"),
        Expect::Bus(Bus::NpFieldRel),
        "some unrelated",
    );
    // `telerel-none` at the recursive field 1.
    let mut t = Apart::new();
    tele_rows(&mut t, true);
    let s0 = t.rows.sort_zero();
    let (a, b) = (t.rows.pi(s0, s0), t.rows.pi(s0, s0));
    let none = [
        ("c", 0),
        ("j", 0),
        ("i", 1),
        ("a", a),
        ("b", b),
        ("a1", s0),
        ("a2", s0),
        ("b1", s0),
        ("b2", s0),
        ("t", 0),
        ("tele", 1),
    ];
    t.krow("np-select-telerel-none", &none);
    t.rows.reject(
        &m,
        &missing("NpKind"),
        Expect::Bus(Bus::NpKind),
        "none on recursive",
    );
    // `telerel-nil` before the last field.
    let mut t = Apart::new();
    tele_rows(&mut t, true);
    let s0 = t.rows.sort_zero();
    let g = gen(&mut t, 0, 0, 2, s0);
    t.krow(
        "np-select-telerel-nil",
        &with(&[("c", 0), ("j", 0), ("i", 1), ("a", s0), ("b", s0)], &g),
    );
    t.rows
        .reject(&m, "shape mismatch", Expect::Bus(Bus::Range12), "nil early");
}

/// Constructor `(0, 0)` with one recursive field (`t = 0`, `tele = 0`) whose leaf is `Nat f0`,
/// and constructor `(1, 0)` with one ordinary field; the leaf, match and reference rows over the
/// row type `ty`. `skip` leaves a stated fact out.
fn leaf_rows(t: &mut Apart) {
    let x = terms(t);
    let (b, f) = (t.block, t.first);
    let s0 = x.s0;
    let f1 = t.rows.fvar(1, s0);
    let f0 = t.rows.fvar(0, s0);
    let ty = t.rows.pi(s0, s0);
    let te = t.rows.pi(x.nat, s0);
    let l = t.rows.app(x.nat, f0);
    let w = t.rows.pi(s0, l);
    let (cf, ws, args) = (t.rows.exprs(&[f1]), t.rows.exprs(&[w]), t.rows.exprs(&[f0]));
    // `canonLeaf 1 1 ty 0 0 = some ([], Nat f0)`.
    t.assume(Bus::NpErase, &[ty, te]);
    t.assume(Bus::NpFvarSeq, &[cf, 1]);
    t.assume(Bus::NpPiDomsWith, &[cf, te, ws, s0]);
    t.get(&[w], 0);
    t.assume(Bus::NpStrip, &[w, 0, x.nil, l]);
    let fields = [
        ("d", 1),
        ("n_f", 1),
        ("ty", ty),
        ("i", 0),
        ("tele", 0),
        ("bs", x.nil),
        ("l", l),
        ("te", te),
        ("cf", cf),
        ("ws", ws),
        ("rest", s0),
        ("w", w),
    ];
    t.row("np-select-canonleaf", &fields);
    // The recursive field of `(0, 0)`.
    let g = gen(t, 0, 0, 1, s0);
    let h = hdr(t, 2);
    t.assume(Bus::NpKind, &[b, f, 0, 0, 0, 1, 0, 0]);
    t.spine(l);
    let c0 = cls(t, "t_", 0, x.lnil, x.nil, 1, 1);
    t.assume(Bus::NpTake, &[args, 1, args]);
    let rec = [
        ("c", 0),
        ("j", 0),
        ("ty", ty),
        ("i", 0),
        ("t", 0),
        ("tele", 0),
        ("bs", x.nil),
        ("l", l),
        ("head", x.nat),
        ("us", x.lnil),
        ("largs", args),
        ("pre", args),
    ];
    let rec = with(&with(&with(&rec, &g), &h), &c0);
    let nat = x.nat;
    t.row("apps-nil", &[("f", nat), ("xs", x.nil)]);
    let fields = [
        ("f", nat),
        ("xs", args),
        ("p", x.nil),
        ("x", f0),
        ("g", nat),
        ("out", l),
    ];
    t.row("apps-snoc", &fields);
    t.assume(Bus::NpOcc, &[l, b, 0, 0, 1]);
    let hdr_a = t.hdr_a();
    let leaf = with(&with(&rec, &[("app", l)]), &hdr_a);
    t.krow("np-select-rowrefleaf-rec", &leaf);
    t.assume(Bus::NpKeyMatch, &[b, f, 0, x.lnil, args]);
    t.krow("np-select-rowmatch-rec", &rec);
    for rule in ["np-select-rowrefleaf-nil", "np-select-rowmatch-nil"] {
        let fields = [("c", 0), ("j", 0), ("ty", ty), ("i", 1)];
        t.krow(rule, &with(&fields, &g));
    }
    // The ordinary field of `(1, 0)`.
    let g1 = gen(t, 1, 0, 1, s0);
    t.assume(Bus::NpKind, &[b, f, 1, 0, 0, 0, 0, 0]);
    for (nil, ord) in [
        ("np-select-rowrefleaf-nil", "np-select-rowrefleaf-ord"),
        ("np-select-rowmatch-nil", "np-select-rowmatch-ord"),
    ] {
        let fields = [("c", 1), ("j", 0), ("ty", ty), ("i", 1)];
        t.krow(nil, &with(&fields, &g1));
        let fields = [
            ("c", 1),
            ("j", 0),
            ("ty", ty),
            ("i", 0),
            ("t", 0),
            ("tele", 0),
        ];
        t.krow(ord, &fields);
    }
    // `RowRefAt` of constructor `(0, 0)` at `ty`.
    let (fvs, body) = (t.rows.exprs(&[f1]), s0);
    t.assume(Bus::NpClsCtor, &[b, f, 0, 0, t.nat_succ, 1]);
    t.assume(Bus::NpErase, &[s0, s0]);
    t.assume(Bus::NpTeleRel, &[b, f, 0, 0, 0, s0, te]);
    t.assume(Bus::NpOpen, &[ty, 1, 1, fvs, body]);
    t.assume(Bus::NpFieldsOf, &[b, f, 0, 0, 0, fvs, 0]);
    let fields = [
        ("c", 0),
        ("j", 0),
        ("ty", ty),
        ("a", s0),
        ("b", te),
        ("fvs", fvs),
        ("body", body),
    ];
    t.krow("np-select-rowref", &with(&with(&fields, &g), &h));
}

#[test]
fn leaves_and_references() {
    let m = Mutations::new();
    let mut t = Apart::new();
    leaf_rows(&mut t);
    t.rows.accept(&m);
    for (bus, name) in [
        (Bus::NpFieldsOf, "NpFieldsOf"),
        (Bus::NpOcc, "NpOcc"),
        (Bus::NpKeyMatch, "NpKeyMatch"),
        (Bus::NpStrip, "NpStrip"),
        (Bus::NpTeleRel, "NpTeleRel"),
        (Bus::NpOpen, "NpOpen"),
        (Bus::NpErase, "NpErase"),
    ] {
        let mut t = Apart::new();
        t.skip.push(bus);
        leaf_rows(&mut t);
        t.rows.reject(&m, &missing(name), Expect::Bus(bus), name);
    }
    // `-ord` on the recursive field, `-nil` before the last field.
    for (rule, fields) in [
        ("np-select-rowrefleaf-ord", true),
        ("np-select-rowmatch-ord", true),
        ("np-select-rowrefleaf-nil", false),
        ("np-select-rowmatch-nil", false),
    ] {
        let mut t = Apart::new();
        leaf_rows(&mut t);
        let s0 = t.rows.sort_zero();
        let ty = t.rows.pi(s0, s0);
        if fields {
            let row = [
                ("c", 0),
                ("j", 0),
                ("ty", ty),
                ("i", 0),
                ("t", 0),
                ("tele", 0),
            ];
            t.krow(rule, &row);
            t.rows
                .reject(&m, &missing("NpKind"), Expect::Bus(Bus::NpKind), rule);
        } else {
            let g = gen(&mut t, 0, 0, 1, s0);
            t.krow(rule, &with(&[("c", 0), ("j", 0), ("ty", ty), ("i", 0)], &g));
            t.rows
                .reject(&m, "shape mismatch", Expect::Bus(Bus::Range12), rule);
        }
    }
    // `canonleaf` with a variable list of another length than `nF`.
    let mut t = Apart::new();
    let x = terms(&mut t);
    let s0 = x.s0;
    let f1 = t.rows.fvar(1, s0);
    let ty = t.rows.pi(s0, s0);
    let te = t.rows.pi(x.nat, s0);
    let (cf, ws) = (t.rows.exprs(&[f1]), t.rows.exprs(&[s0]));
    t.assume(Bus::NpErase, &[ty, te]);
    t.assume(Bus::NpFvarSeq, &[cf, 1]);
    t.assume(Bus::NpPiDomsWith, &[cf, te, ws, s0]);
    t.get(&[s0], 0);
    t.assume(Bus::NpStrip, &[s0, 0, x.nil, s0]);
    let fields = [
        ("d", 1),
        ("n_f", 2),
        ("ty", ty),
        ("i", 0),
        ("tele", 0),
        ("bs", x.nil),
        ("l", s0),
        ("te", te),
        ("cf", cf),
        ("ws", ws),
        ("rest", s0),
        ("w", s0),
    ];
    t.row("np-select-canonleaf", &fields);
    let air = air_of(&m, "np-select-canonleaf");
    t.rows
        .reject(&m, "shape mismatch", Expect::Air(air), "canonleaf length");
}

/// `pairno-scope` at each conjunct `w` (`|pfvs| = 1`): accepted where the named conjunct fails,
/// refused where it holds, and refused at `w = 4`, which names no conjunct.
#[test]
fn pair_no_scope_selectors() {
    let m = Mutations::new();
    let build = |w: u64, side: &dyn Fn(&mut Apart, &Terms) -> (u64, u64)| {
        let mut t = Apart::new();
        let x = terms(&mut t);
        let hdr = t.hdr_a();
        let (a, b) = side(&mut t, &x);
        let fields = [("a", a), ("b", b), ("w", w)];
        t.krow("np-select-pairno-scope", &with(&fields, &hdr));
        t
    };
    let bv = |t: &mut Apart| t.rows.bvar(0);
    let f3 = |t: &mut Apart| {
        let s0 = t.rows.sort_zero();
        t.rows.fvar(3, s0)
    };
    // Accepted: `b` a loose bound variable (`w = 1`), `a` or `b` past the parameters (`w = 2`,
    // `w = 3`).
    build(1, &|t, x| (x.p0, bv(t))).rows.accept(&m);
    build(2, &|t, x| (f3(t), x.p0)).rows.accept(&m);
    build(3, &|t, x| (x.p0, f3(t))).rows.accept(&m);
    // Refused: the named conjunct holds.
    for w in [1, 3] {
        build(w, &|_, x| (x.p0, x.p0)).rows.reject(
            &m,
            "scope conjunct holds",
            Expect::Bus(Bus::Range12),
            &format!("pairno-scope w = {w} holds"),
        );
    }
    // Refused at `w = 4`: no selector is set, so the AIR's one-hot equation fails and the bound
    // `lo < hi` reads `0 < 0`.
    let t = build(4, &|t, x| (bv(t), x.p0));
    let error = t.rows.replay().expect_err("pairno-scope w = 4").to_string();
    assert!(error.contains("scope conjunct holds"), "{error}");
    let traces = t.rows.traces(&m);
    let air = air_of(&m, "np-select-pairno-scope");
    assert_eq!(m.failing_airs(&traces), [air.to_string()].into());
    assert_eq!(
        m.unbalanced_buses(&traces),
        [Bus::NpHdrA.index(), Bus::Range12.index()].into()
    );
}

/// `pairno-neq-form` on `const Nat [zero]` against `const Nat []`: a constant with levels is not
/// of the alias form `const _ []`.
#[test]
fn pair_no_form_with_levels() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let x = terms(&mut t);
    let hdr = t.hdr_a();
    let z = t.rows.zero();
    let zs = t.rows.levels(&[z]);
    let nat_z = t.rows.cnst(t.nat, zs);
    pair_no(&mut t, &hdr, "form", nat_z, x.nat, None);
    t.rows.accept(&m);
}

/// The `aliasno-*` selectors at the values the aliases test leaves out: `arity-n` on the type
/// (`w = 1`), `arity-c` on the arity (`w = 0`), both at `w = 2`; `badval` refused at `w = 0`, `2`
/// and `3` where the value is `const C []`; every view read at level 3, above C2.
#[test]
fn alias_no_selectors() {
    let m = Mutations::new();
    // `arity-n` and `arity-c` rows; `defn`/`ind` say what the view states.
    let arity = |rule: &str, w: u64, lvl: u64, arity: u64, sort: bool| {
        let mut t = Apart::new();
        let x = terms(&mut t);
        let (b, f, nz, nat) = (t.block, t.first, t.nat_zero, t.nat);
        let ty = if sort { x.s0 } else { x.p0 };
        let fields = if rule == "np-select-aliasno-arity-n" {
            t.assume(Bus::NpViewDefn, &[b, f, lvl, nz, arity, ty, x.nat]);
            vec![
                ("n", nz),
                ("c", nat),
                ("w", w),
                ("lvl", lvl),
                ("arity", arity),
                ("ty", ty),
                ("value", x.nat),
            ]
        } else {
            t.assume(
                Bus::NpViewInd,
                &[b, f, lvl, nat, arity, ty, 0, 0, x.nil, x.nil],
            );
            vec![
                ("n", nz),
                ("c", nat),
                ("w", w),
                ("lvl", lvl),
                ("arity", arity),
                ("ty", ty),
                ("nparams", 0),
                ("n_idx", 0),
                ("all", x.nil),
                ("ctors", x.nil),
            ]
        };
        t.krow(rule, &fields);
        t
    };
    // Accepted: `arity-n` on a type that is not a sort, `arity-c` on a non-zero arity.
    arity("np-select-aliasno-arity-n", 1, 2, 0, false)
        .rows
        .accept(&m);
    arity("np-select-aliasno-arity-c", 0, 1, 1, true)
        .rows
        .accept(&m);
    for rule in ["np-select-aliasno-arity-n", "np-select-aliasno-arity-c"] {
        let air = air_of(&m, rule);
        // Refused: the type branch on a sort, the arity branch on zero, `w = 2`.
        for (w, arity_, sort) in [(1, 0, true), (0, 0, true), (2, 1, false)] {
            arity(rule, w, 1, arity_, sort).rows.reject(
                &m,
                "named check holds",
                Expect::Air(air.clone()),
                &format!("{rule} w = {w}"),
            );
        }
        // Refused: a view above C2.
        arity(rule, 0, 3, 1, false).rows.reject(
            &m,
            "a view above C2",
            Expect::Bus(Bus::Range12),
            &format!("{rule} at level 3"),
        );
    }
    // `badval` on the value `const Nat []` (`= C`), and on another value at level 3.
    let badval = |w: u64, lvl: u64, value: &dyn Fn(&mut Apart, &Terms) -> u64| {
        let mut t = Apart::new();
        let x = terms(&mut t);
        let (b, f, nz, nat) = (t.block, t.first, t.nat_zero, t.nat);
        let value = value(&mut t, &x);
        t.assume(Bus::NpViewDefn, &[b, f, lvl, nz, 0, x.s0, value]);
        let fields = [
            ("n", nz),
            ("c", nat),
            ("w", w),
            ("lvl", lvl),
            ("arity", 0),
            ("ty", x.s0),
            ("value", value),
        ];
        t.krow("np-select-aliasno-badval", &fields);
        t
    };
    let air = air_of(&m, "np-select-aliasno-badval");
    for w in [0, 2, 3] {
        badval(w, 2, &|_, x| x.nat).rows.reject(
            &m,
            "value check holds",
            Expect::Air(air.clone()),
            &format!("badval w = {w} on const C []"),
        );
    }
    badval(0, 3, &|_, x| x.p0).rows.reject(
        &m,
        "a view above C2",
        Expect::Bus(Bus::Range12),
        "badval at level 3",
    );
}

/// `rowref` with `k = 1` original member, so the fields open at `nP + k = 2`; refused when the
/// opening is stated at `nP` alone, and without `NpClsCtor` or the leaf fact.
#[test]
fn row_ref_premises() {
    let m = Mutations::new();
    let build = |depth: u64, skip: Option<Bus>| {
        let mut t = Apart::new();
        t.skip.extend(skip);
        let x = terms(&mut t);
        let (b, f) = (t.block, t.first);
        let s0 = x.s0;
        let f2 = t.rows.fvar(2, s0);
        let ty = t.rows.pi(s0, s0);
        let te = t.rows.pi(x.nat, s0);
        let g = gen(&mut t, 0, 0, 1, s0);
        let h = hdr_k(&mut t, 2, 1);
        let (fvs, body) = (t.rows.exprs(&[f2]), s0);
        t.assume(Bus::NpClsCtor, &[b, f, 0, 0, t.nat_succ, 1]);
        t.assume(Bus::NpErase, &[s0, s0]);
        t.assume(Bus::NpErase, &[ty, te]);
        t.assume(Bus::NpTeleRel, &[b, f, 0, 0, 0, s0, te]);
        t.assume(Bus::NpOpen, &[ty, 1, depth, fvs, body]);
        t.assume(Bus::NpFieldsOf, &[b, f, 0, 0, 0, fvs, 0]);
        t.assume(Bus::NpRowRefLeaf, &[b, f, 0, 0, ty, 0]);
        let fields = [
            ("c", 0),
            ("j", 0),
            ("ty", ty),
            ("a", s0),
            ("b", te),
            ("fvs", fvs),
            ("body", body),
        ];
        t.krow("np-select-rowref", &with(&with(&fields, &g), &h));
        t
    };
    build(2, None).rows.accept(&m);
    build(1, None).rows.reject(
        &m,
        &missing("NpOpen"),
        Expect::Bus(Bus::NpOpen),
        "rowref opened at nP alone",
    );
    for (bus, name) in [
        (Bus::NpClsCtor, "NpClsCtor"),
        (Bus::NpRowRefLeaf, "NpRowRefLeaf"),
    ] {
        build(2, Some(bus)).rows.reject(
            &m,
            &missing(name),
            Expect::Bus(bus),
            &format!("rowref without {name}"),
        );
    }
}

/// `fieldrel-leaf` with argument counts that differ, and with the right side dropped to another
/// array; `fieldrel-pi` at `k = 0`.
#[test]
fn field_rel_premises() {
    let m = Mutations::new();
    let leaf = |b_args: &[u64], drop_b: &[u64]| {
        let mut t = Apart::new();
        let s0 = t.rows.sort_zero();
        let [f0, f1, f2, f3] = [0, 1, 2, 3].map(|i| t.rows.fvar(i, s0));
        let b_args: Vec<u64> = b_args
            .iter()
            .map(|&i| [f0, f1, f2, f3][i as usize])
            .collect();
        let drop_b: Vec<u64> = drop_b
            .iter()
            .map(|&i| [f0, f1, f2, f3][i as usize])
            .collect();
        let (la, lb) = (t.rows.apps(f1, &[f2, f0]), t.rows.apps(f1, &b_args));
        t.spine(la);
        t.spine(lb);
        let (xs, ys, ds) = (
            t.rows.exprs(&[f2, f0]),
            t.rows.exprs(&b_args),
            t.rows.exprs(&[f0]),
        );
        let other = t.rows.exprs(&drop_b);
        t.assume(Bus::NpDropL, &[xs, 1, ds]);
        t.assume(Bus::NpDropL, &[ys, 1, other]);
        let fields = [
            ("n", 1),
            ("a", la),
            ("b", lb),
            ("h", f1),
            ("xs", xs),
            ("ys", ys),
            ("ds", ds),
        ];
        t.row("np-select-fieldrel-leaf", &fields);
        t
    };
    // One argument on the right, whose drop is stated as the left's.
    let air = air_of(&m, "np-select-fieldrel-leaf");
    leaf(&[0], &[0]).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "fieldrel-leaf argument counts differ",
    );
    // Two arguments on each side, the right one dropped to `[fvar 3]`.
    leaf(&[3, 3], &[3]).rows.reject(
        &m,
        &missing("NpDropL"),
        Expect::Bus(Bus::NpDropL),
        "fieldrel-leaf drops differ",
    );
    // `fieldrel-pi` at `k = 0`, its premise stated at `k - 1` (the field's `p - 1`).
    let mut t = Apart::new();
    let [la, lb, _, _] = tele_rows(&mut t, true);
    let s0 = t.rows.sort_zero();
    let (pa, pb) = (t.rows.pi(s0, la), t.rows.pi(s0, lb));
    const MINUS_ONE: u64 = 2_013_265_920;
    t.assume(Bus::NpFieldRel, &[1, MINUS_ONE, la, lb]);
    let fields = [
        ("n", 1),
        ("k", 0),
        ("a", pa),
        ("b", pb),
        ("a1", s0),
        ("a2", la),
        ("b2", lb),
    ];
    t.row("np-select-fieldrel-pi", &fields);
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "fieldrel-pi at k = 0",
    );
}
