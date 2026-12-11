//! The `select` rows (`docs/nested-public/select.json`): the class row selection `RowSelectAt` of
//! every constructor row the walk selects (`NestedPublicSelection.lean`), with `KeyMatch`,
//! `PairsLit`, `ParamPairLit`, `AliasPair`, `RowRefAt`, `teleRelB`, `fieldRelB`, `canonLeaf` and
//! `RowMatch` (`NestedPublicGenerator.lean`), and the negations the contract names. The checker
//! decides `KeyMatch` by computing it; the rows derive both outcomes, the negative one by the
//! first failing conjunct in the order of the source's definition.

use vlean_conleche::classes::{self, TargetMajor};
use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::select::{self as js, RowSelectAt};
use vlean_conleche::layout::shape;
use vlean_conleche::level::Level;
use vlean_conleche::positivity::NestCtorNf;
use vlean_conleche::{len, Name};

use super::cx::{Cx, B};
use super::roots::Root;
use super::select_reads::{self as rd, HdrA};
use super::sink::Id;
use super::{apart, apps, borrowed, level, main, tele, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The ctorRow bundle, where rows are selected.
const ROW: B = 2;

/// The observed `RowSelectAt` checks: `NpRow` of each selected constructor row.
pub fn roots(cx: &mut Cx) {
    let roots = cx.roots.clone();
    for r in roots.iter() {
        if let Root::RowSelect { b, e, t } = r {
            assert!(b.contains(&ROW), "a row selection off the ctorRow bundle");
            row(cx, e, t);
        }
    }
}

/// A row's named fields.
type Fields = Vec<(String, Id)>;

/// The rows' named fields of `e` (`ctor`, `lvls`, `ds`, `ty`).
fn nf(cx: &mut Cx, e: &NestCtorNf) -> [(&'static str, Id); 4] {
    let ctor = cx.slot(e.ctor);
    let (lvls, ds, ty) = (cx.ls(&e.lvls), cx.es(&e.ds), cx.e(&e.ty));
    [("ctor", ctor), ("lvls", lvls), ("ds", ds), ("ty", ty)]
}

fn with<B: AsRef<str>, S: AsRef<str>>(base: &[(B, Id)], more: &[(S, Id)]) -> Vec<(String, Id)> {
    base.iter()
        .map(|(n, i)| (n.as_ref().to_string(), *i))
        .chain(more.iter().map(|(n, i)| (n.as_ref().to_string(), *i)))
        .collect()
}

fn keyed(cx: &mut Cx, rule: &str, fields: &[(String, Id)]) {
    let f: Vec<(&str, Id)> = fields.iter().map(|(n, i)| (n.as_str(), *i)).collect();
    cx.keyed(rule, &f);
}

/// `NpRow(K, ctor, lvls, ds, ty)`: `RelaxedRows e = RowSelectAt … w.classes e`.
pub fn row(cx: &mut Cx, e: &NestCtorNf, t: &RowSelectAt) {
    let f = nf(cx, e);
    if !cx.first("NpRow", &f.map(|x| x.1)) {
        return;
    }
    let hdr = rd::hdr_fields(cx);
    let n_cls = hdr.iter().find(|x| x.0 == "n_cls").unwrap().1;
    row_cls(cx, e, t, &f, n_cls);
    keyed(cx, "np-select-row", &with(&f, &hdr));
}

/// `NpRowCls(K, ctor, lvls, ds, ty, c)`: both clauses of `RowSelectAt` for the classes `< c`.
fn row_cls(cx: &mut Cx, e: &NestCtorNf, t: &RowSelectAt, f: &[(&str, Id); 4], c: u64) {
    if c == 0 {
        keyed(cx, "np-select-rowcls-nil", &with::<_, &str>(f, &[]));
        return;
    }
    let c = c - 1;
    row_cls(cx, e, t, f, c);
    let (hit, at) = row_cls_ctor(cx, c, e.ctor, 0);
    if !hit {
        keyed(cx, "np-select-rowcls-absent", &with(f, &[("c", c)]));
        return;
    }
    let m = cx.x.w.classes[c as usize].clone();
    if key_match(cx, c, &m, &e.lvls, &e.ds) {
        row_ref(cx, c, at, &e.ty);
        row_match(cx, c, at, &e.ty, 0);
        keyed(
            cx,
            "np-select-rowcls-match",
            &with(f, &[("c", c), ("at", at)]),
        );
    } else {
        key_match_no(cx, c, &m, &e.lvls, &e.ds);
        let a = t.apart[c as usize]
            .as_ref()
            .expect("the selection has the apartness of a class whose key does not match");
        apart::key_apart(cx, c, &e.lvls, &e.ds, a);
        keyed(
            cx,
            "np-select-rowcls-apart",
            &with(f, &[("c", c), ("at", at)]),
        );
    }
}

/// `NpRowClsCtor(K, c, ctor, j, hit, at)`: `(M.ctors.drop j).any (·.1.name == ctor)`, `at` the
/// first hit; returns `(hit, at)`.
fn row_cls_ctor(cx: &mut Cx, c: u64, ctor: Name, j: u64) -> (bool, u64) {
    let n_ctors = len(cx.x.w.classes[c as usize].ctors.len());
    let ctor_i = cx.slot(ctor);
    if j >= n_ctors {
        let (_, m) = rd::cls(cx, c, "");
        let fields = with(&[("c", c), ("j", j), ("ctor", ctor_i)], &m);
        keyed(cx, "np-select-rowclsctor-nil", &fields);
        return (false, 0);
    }
    let (slot, n_f) = rd::cls_ctor(cx, c, j);
    if cx.x.w.classes[c as usize].ctors[j as usize].0.name == ctor {
        keyed(
            cx,
            "np-select-rowclsctor-hit",
            &with::<_, &str>(&[("c", c), ("j", j), ("n_f", n_f), ("ctor", ctor_i)], &[]),
        );
        return (true, j);
    }
    let (hit, at) = row_cls_ctor(cx, c, ctor, j + 1);
    keyed(
        cx,
        "np-select-rowclsctor-miss",
        &with::<_, &str>(
            &[
                ("c", c),
                ("j", j),
                ("hit", u64::from(hit)),
                ("at", at),
                ("n_f", n_f),
                ("ctor", ctor_i),
                ("slot", slot),
            ],
            &[],
        ),
    );
    (hit, at)
}

/// `formerTys` of the block shape, which `absM` reads.
fn former_tys(cx: &Cx) -> Vec<Expr> {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    sh.formers().iter().map(|f| f.ty.clone()).collect()
}

/// `KeyMatch view p formerTys M us ds` decided as the checker decides it.
pub fn decides_key_match(cx: &Cx, m: &TargetMajor, us: &[Level], ds: &[Expr]) -> bool {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    js::key_match(
        &cx.bundles[ROW as usize].view,
        &sh,
        &former_tys(cx),
        m,
        us,
        ds,
    )
}

/// `NpKeyMatch(K, c, us, ds)` when `KeyMatch … (w.classes[c]) us ds` holds (returns `true`),
/// else nothing is emitted (returns `false`).
pub fn key_match(cx: &mut Cx, c: u64, m: &TargetMajor, us: &[Level], ds: &[Expr]) -> bool {
    if !decides_key_match(cx, m, us, ds) {
        return false;
    }
    let (usi, dsi) = (cx.ls(us), cx.es(ds));
    if cx.first("NpKeyMatch", &[c, usi, dsi]) {
        assert_eq!(level::cl_eq_l(cx, &m.lvls, us), Some(true));
        pairs(cx, &m.ds, ds, 0);
        let (_, mf) = rd::cls(cx, c, "");
        keyed(
            cx,
            "np-select-keymatch",
            &with(&[("c", c), ("us", usi), ("ds", dsi)], &mf),
        );
    }
    true
}

/// `NpKeyMatchNo(K, c, us, ds)`: `¬KeyMatch`, by the levels (`isEquivList M.lvls us ≠ some
/// true`) or else by the parameters (`¬PairsLit`).
pub fn key_match_no(cx: &mut Cx, c: u64, m: &TargetMajor, us: &[Level], ds: &[Expr]) {
    assert!(!decides_key_match(cx, m, us, ds));
    let (usi, dsi) = (cx.ls(us), cx.es(ds));
    if !cx.first("NpKeyMatchNo", &[c, usi, dsi]) {
        return;
    }
    let (_, mf) = rd::cls(cx, c, "");
    let res = level::cl_eq_l(cx, &m.lvls, us);
    if res != Some(true) {
        keyed(
            cx,
            "np-select-keymatchno-levels",
            &with(
                &[
                    ("c", c),
                    ("res", level::code(res)),
                    ("us", usi),
                    ("ds", dsi),
                ],
                &mf,
            ),
        );
    } else {
        pairs_no(cx, &m.ds, ds, 0);
        keyed(
            cx,
            "np-select-keymatchno-pairs",
            &with(&[("c", c), ("us", usi), ("ds", dsi)], &mf),
        );
    }
}

/// `ParamPairLit view absM pfvs a b` decided as the checker decides it.
fn decides_pair(cx: &Cx, a: &Expr, b: &Expr) -> bool {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let pfvs = &cx.x.w.params;
    let abs = js::abs_of(&sh, &former_tys(cx), len(pfvs.len()));
    js::param_pair_lit(&cx.bundles[ROW as usize].view, &abs, pfvs, a, b)
}

/// `NpPairs(K, as, bs, j)`: `PairsLit … (as.drop j) (bs.drop j)`.
fn pairs(cx: &mut Cx, as_: &[Expr], bs: &[Expr], j: usize) {
    let (asi, bsi) = (cx.es(as_), cx.es(bs));
    if !cx.first("NpPairs", &[asi, bsi, len(j)]) {
        return;
    }
    if j >= as_.len() && j >= bs.len() {
        keyed(
            cx,
            "np-select-pairs-nil",
            &with::<_, &str>(&[("as", asi), ("bs", bsi), ("j", len(j))], &[]),
        );
        return;
    }
    let (a, b) = (&as_[j], &bs[j]);
    let ids_a: Vec<Id> = as_.iter().map(|x| cx.e(x)).collect();
    let ids_b: Vec<Id> = bs.iter().map(|x| cx.e(x)).collect();
    let (ai, bi) = (main::get(cx, &ids_a, j), main::get(cx, &ids_b, j));
    pair_lit(cx, a, b);
    pairs(cx, as_, bs, j + 1);
    keyed(
        cx,
        "np-select-pairs-cons",
        &with::<_, &str>(
            &[
                ("as", asi),
                ("bs", bsi),
                ("j", len(j)),
                ("a", ai),
                ("b", bi),
            ],
            &[],
        ),
    );
}

/// `NpPairsNo(K, as, bs, j)`: `¬PairsLit` over `drop j`, by the lengths when they differ, else at
/// the first pair that is not `ParamPairLit`.
fn pairs_no(cx: &mut Cx, as_: &[Expr], bs: &[Expr], j: usize) {
    let (asi, bsi) = (cx.es(as_), cx.es(bs));
    if !cx.first("NpPairsNo", &[asi, bsi, len(j)]) {
        return;
    }
    if as_.len().max(j) != bs.len().max(j) {
        keyed(
            cx,
            "np-select-pairsno-len",
            &with::<_, &str>(&[("as", asi), ("bs", bsi), ("j", len(j))], &[]),
        );
        return;
    }
    let i = (j..as_.len())
        .find(|&i| !decides_pair(cx, &as_[i], &bs[i]))
        .expect("¬PairsLit with equal lengths has a pair that is not ParamPairLit");
    let ids_a: Vec<Id> = as_.iter().map(|x| cx.e(x)).collect();
    let ids_b: Vec<Id> = bs.iter().map(|x| cx.e(x)).collect();
    let (ai, bi) = (main::get(cx, &ids_a, i), main::get(cx, &ids_b, i));
    pair_no(cx, &as_[i], &bs[i]);
    keyed(
        cx,
        "np-select-pairsno-at",
        &with::<_, &str>(
            &[
                ("as", asi),
                ("bs", bsi),
                ("j", len(j)),
                ("i", len(i)),
                ("a", ai),
                ("b", bi),
            ],
            &[],
        ),
    );
}

/// `targetCanonParams params e` and its image under `absM`, with their rows (`NpRepF`,
/// `NpRepConst`).
pub fn abs_canon(cx: &mut Cx, h: &HdrA, e: &Expr) -> (Expr, Expr) {
    let canon = apps::rep_f(cx, e, &h.params);
    let image = apps::rep_const(cx, &canon, &h.names, &h.lps, &h.t_holes);
    debug_assert_eq!(canon, classes::target_canon_params(&h.params, e));
    (canon, image)
}

/// The scope conjuncts of `ParamPairLit`/`ParamApartAt`: `[a.bvarB == 0, b.bvarB == 0, a.fvarB ≤
/// n, b.fvarB ≤ n]`.
pub fn scope(n: usize, a: &Expr, b: &Expr) -> [bool; 4] {
    let n = len(n);
    [
        expr::bvar_b(a) == 0,
        expr::bvar_b(b) == 0,
        expr::fvar_b(a) <= n,
        expr::fvar_b(b) <= n,
    ]
}

/// `const s []`'s slot, if `e` is one.
fn const_nil(e: &Expr) -> Option<Name> {
    match e {
        Expr::Const(s, us) if us.is_empty() => Some(*s),
        _ => None,
    }
}

/// `NpPairLit(K, a, b)`: `ParamPairLit view absM params a b`.
pub fn pair_lit(cx: &mut Cx, a: &Expr, b: &Expr) {
    assert!(decides_pair(cx, a, b), "ParamPairLit is false");
    let (ai, bi) = (cx.e(a), cx.e(b));
    if !cx.first("NpPairLit", &[ai, bi]) {
        return;
    }
    let h = rd::hdr_a(cx);
    let (ca, xa) = abs_canon(cx, &h, a);
    let (cb, xb) = abs_canon(cx, &h, b);
    let ids = [&ca, &cb, &xa, &xb].map(|x| cx.e(x));
    let base = [("a", ai), ("b", bi), ("ca", ids[0]), ("cb", ids[1])];
    if xa == xb {
        let fields = with::<_, &str>(&base, &[("x", ids[2])]);
        keyed(
            cx,
            "np-select-pairlit-eq",
            &[fields, own(&h.fields)].concat(),
        );
        return;
    }
    let (sa, sb) = (const_nil(&xa).unwrap(), const_nil(&xb).unwrap());
    let view = &cx.bundles[ROW as usize].view;
    let (n, c, swap) = if js::alias_pair(view, sa, sb) {
        (sa, sb, 0)
    } else {
        assert!(js::alias_pair(view, sb, sa));
        (sb, sa, 1)
    };
    alias(cx, n, c);
    let (ni, ci) = (cx.slot(n), cx.slot(c));
    let fields = with(
        &base,
        &[
            ("xa", ids[2]),
            ("xb", ids[3]),
            ("n", ni),
            ("c", ci),
            ("swap", swap),
        ],
    );
    keyed(
        cx,
        "np-select-pairlit-alias",
        &[fields, own(&h.fields)].concat(),
    );
}

fn own(fields: &[(&'static str, Id)]) -> Vec<(String, Id)> {
    fields.iter().map(|(n, i)| (n.to_string(), *i)).collect()
}

/// `NpPairNo(K, a, b)`: `¬ParamPairLit`, by the first failing scope conjunct, else by the
/// images' disequality (`NpNeq`) with the alias pair refuted in both orientations where both
/// images are `const _ []`.
pub fn pair_no(cx: &mut Cx, a: &Expr, b: &Expr) {
    assert!(!decides_pair(cx, a, b), "ParamPairLit is true");
    let (ai, bi) = (cx.e(a), cx.e(b));
    if !cx.first("NpPairNo", &[ai, bi]) {
        return;
    }
    let h = rd::hdr_a(cx);
    let sc = scope(h.params.len(), a, b);
    if let Some(w) = sc.iter().position(|ok| !ok) {
        let fields = with::<_, &str>(&[("a", ai), ("b", bi), ("w", len(w))], &[]);
        keyed(
            cx,
            "np-select-pairno-scope",
            &[fields, own(&h.fields)].concat(),
        );
        return;
    }
    let (ca, xa) = abs_canon(cx, &h, a);
    let (cb, xb) = abs_canon(cx, &h, b);
    borrowed::neq(cx, &xa, &xb);
    let ids = [&ca, &cb, &xa, &xb].map(|x| cx.e(x));
    let base = [
        ("a", ai),
        ("b", bi),
        ("ca", ids[0]),
        ("cb", ids[1]),
        ("xa", ids[2]),
        ("xb", ids[3]),
    ];
    match (const_nil(&xa), const_nil(&xb)) {
        (Some(sa), Some(sb)) => {
            alias_no(cx, sa, sb);
            alias_no(cx, sb, sa);
            let (sai, sbi) = (cx.slot(sa), cx.slot(sb));
            let fields = with(&base, &[("sa", sai), ("sb", sbi)]);
            keyed(
                cx,
                "np-select-pairno-neq-alias",
                &[fields, own(&h.fields)].concat(),
            );
        }
        _ => {
            let fields = with::<_, &str>(&base, &[]);
            keyed(
                cx,
                "np-select-pairno-neq-form",
                &[fields, own(&h.fields)].concat(),
            );
        }
    }
}

/// The definition `n` in the view: `(lvl, arity, type, value)` (raw), with `NpViewDefn` stated.
fn view_defn(cx: &mut Cx, n: Name) -> Option<(u64, u64, Expr, Expr)> {
    match cx.bundles[ROW as usize].view.find(n) {
        Some(ConstantInfo::DefnInfo(..)) => {
            let (lvl, cv, value) = view::defn(cx, n);
            Some((lvl, len(cv.level_params.len()), cv.ty, value))
        }
        _ => None,
    }
}

fn is_ind(cx: &Cx, c: Name) -> bool {
    matches!(
        cx.bundles[ROW as usize].view.find(c),
        Some(ConstantInfo::IndInfo(..))
    )
}

/// A view entry's raw term, as the view facts carry it.
fn raw_of(cx: &mut Cx, n: Name, e: &Expr) -> Id {
    let (_, ci) = cx.entry(n);
    let ps = ci.to_constant_val().level_params.clone();
    cx.e_in(e, &ps)
}

/// `NpAlias(K, n, c)`: `AliasPair view n c`.
pub fn alias(cx: &mut Cx, n: Name, c: Name) {
    assert!(js::alias_pair(&cx.bundles[ROW as usize].view, n, c));
    let (ni, ci) = (cx.slot(n), cx.slot(c));
    if !cx.first("NpAlias", &[ni, ci]) {
        return;
    }
    let (lvl, arity, ty, value) = view_defn(cx, n).unwrap();
    let (tyi, vi) = (raw_of(cx, n, &ty), raw_of(cx, n, &value));
    let Expr::Sort(s) = &ty else { unreachable!() };
    let s_level = raw_level(cx, n, s);
    let (cf, _) = rd::view_ind(cx, c, "c_");
    let fields = with(
        &[
            ("n", ni),
            ("c", ci),
            ("s", s_level),
            ("n_lvl", lvl),
            ("n_arity", arity),
            ("n_ty", tyi),
            ("value", vi),
        ],
        &cf,
    );
    keyed(cx, "np-select-alias", &fields);
}

/// `NpAliasNo(K, n, c)`: `¬AliasPair view n c`, by the first failing conjunct in the order of
/// the structure: `ne`, `alias` (no definition, value not `const c []`, level parameters or type
/// not a sort), `family` (no inductive, level parameters or type not a sort), `sameSort`.
pub fn alias_no(cx: &mut Cx, n: Name, c: Name) {
    assert!(!js::alias_pair(&cx.bundles[ROW as usize].view, n, c));
    let (ni, ci) = (cx.slot(n), cx.slot(c));
    if !cx.first("NpAliasNo", &[ni, ci]) {
        return;
    }
    if n == c {
        keyed(
            cx,
            "np-select-aliasno-same",
            &with::<_, &str>(&[("n", ni)], &[]),
        );
        return;
    }
    let base = [("n", ni), ("c", ci)];
    let Some((lvl, arity, ty, value)) = view_defn(cx, n) else {
        rd::view_not(cx, n, 3);
        keyed(
            cx,
            "np-select-aliasno-notdefn",
            &with::<_, &str>(&base, &[]),
        );
        return;
    };
    let (tyi, vi) = (raw_of(cx, n, &ty), raw_of(cx, n, &value));
    let defn = [("lvl", lvl), ("arity", arity), ("ty", tyi), ("value", vi)];
    let bad_val = match &value {
        Expr::Const(c2, us) if *c2 == c && us.is_empty() => None,
        Expr::Const(c2, _) if *c2 == c => Some(2),
        Expr::Const(..) => Some(1),
        _ => Some(0),
    };
    if let Some(w) = bad_val {
        let fields = with(
            &with::<_, &str>(&base, &[("w", w)]),
            &defn.map(|(a, b)| (a, b)),
        );
        keyed(cx, "np-select-aliasno-badval", &fields);
        return;
    }
    let arity_bad = |arity: u64, ty: &Expr| {
        if arity != 0 {
            Some(0)
        } else if !matches!(ty, Expr::Sort(_)) {
            Some(1)
        } else {
            None
        }
    };
    if let Some(w) = arity_bad(arity, &ty) {
        let fields = with(&with::<_, &str>(&base, &[("w", w)]), &defn);
        keyed(cx, "np-select-aliasno-arity-n", &fields);
        return;
    }
    if !is_ind(cx, c) {
        rd::view_not(cx, c, 0);
        keyed(cx, "np-select-aliasno-notind", &with::<_, &str>(&base, &[]));
        return;
    }
    let (cf, cty) = rd::view_ind(cx, c, "");
    let c_arity = cf.iter().find(|x| x.0 == "arity").unwrap().1;
    if let Some(w) = arity_bad(c_arity, &cty) {
        let fields = with(&with::<_, &str>(&base, &[("w", w)]), &cf);
        keyed(cx, "np-select-aliasno-arity-c", &fields);
        return;
    }
    let (Expr::Sort(s), Expr::Sort(t)) = (&ty, &cty) else {
        unreachable!()
    };
    assert!(s != t, "AliasPair fails at no conjunct");
    level::cl_neq(cx, s, t);
    let (si, ti) = (raw_level(cx, n, s), raw_level(cx, c, t));
    let (cf, _) = rd::view_ind(cx, c, "c_");
    let fields = with(
        &with::<_, &str>(
            &base,
            &[
                ("s", si),
                ("t", ti),
                ("n_lvl", lvl),
                ("n_arity", arity),
                ("n_ty", tyi),
                ("value", vi),
            ],
        ),
        &cf,
    );
    keyed(cx, "np-select-aliasno-sort", &fields);
}

/// A view entry's raw level.
fn raw_level(cx: &mut Cx, n: Name, l: &Level) -> Id {
    let (_, ci) = cx.entry(n);
    let ps = ci.to_constant_val().level_params.clone();
    cx.l_in(l, &ps)
}

/// `NpRowRef(K, c, j, ty)`: `RowRefAt p g rd c x x.tyN e` (`x = w.gen.ctors[c][j]`, `e.ty = ty`)
/// without the `ctor` conjunct.
pub fn row_ref(cx: &mut Cx, c: u64, j: u64, ty: &Expr) {
    let tyi = cx.e(ty);
    if !cx.first("NpRowRef", &[c, j, tyi]) {
        return;
    }
    let (x, gf) = rd::gen_ctor(cx, c, j);
    let (slot, n_f) = rd::cls_ctor(cx, c, j);
    debug_assert_eq!(slot, gf[0].1);
    let a = apps::erase(cx, &x.ty_n);
    let b = apps::erase(cx, ty);
    tele_rel(cx, c, j, 0, &a, &b);
    let hdr = rd::hdr_fields(cx);
    let get = |k: &str| hdr.iter().find(|x| x.0 == k).unwrap().1;
    let (fvs, body) = tele::open(cx, ty, n_f, get("n_p") + get("k")).expect("openPisAtFvars");
    let s = gf[4].1;
    rd::fields_of(cx, c, j, s, &fvs);
    row_ref_leaf(cx, c, j, ty, 0);
    let (ai, bi, fvsi, bodyi) = (cx.e(&a), cx.e(&b), cx.es(&fvs), cx.e(&body));
    let fields = with(
        &with(
            &[
                ("c", c),
                ("j", j),
                ("ty", tyi),
                ("a", ai),
                ("b", bi),
                ("body", bodyi),
                ("fvs", fvsi),
            ],
            &gf,
        ),
        &hdr,
    );
    keyed(cx, "np-select-rowref", &fields);
}

/// `NpTeleRel(K, c, j, i, A, B)`: `teleRelB ((specsOf g x).drop i) A B` (`x = w.gen.ctors[c][j]`).
fn tele_rel(cx: &mut Cx, c: u64, j: u64, i: u64, a: &Expr, b: &Expr) {
    let (ai, bi) = (cx.e(a), cx.e(b));
    if !cx.first("NpTeleRel", &[c, j, i, ai, bi]) {
        return;
    }
    let (x, gf) = rd::gen_ctor(cx, c, j);
    if i >= x.n_f {
        let fields = with(&[("c", c), ("j", j), ("i", i), ("a", ai), ("b", bi)], &gf);
        keyed(cx, "np-select-telerel-nil", &fields);
        return;
    }
    let (Expr::ForallE(a1, a2), Expr::ForallE(b1, b2)) = (a, b) else {
        panic!("teleRelB is false");
    };
    let (code, t, tele) = rd::kind(cx, c, j, i);
    let mut more = vec![];
    if code == 1 {
        let (m, tf) = rd::cls(cx, t, "t_");
        field_rel(cx, m.n_pc, tele, a1, b1);
        more = tf;
    }
    tele_rel(cx, c, j, i + 1, a2, b2);
    let y = [&**a1, &**a2, &**b1, &**b2].map(|y| cx.e(y));
    let fields = with(
        &[
            ("c", c),
            ("j", j),
            ("i", i),
            ("t", t),
            ("tele", tele),
            ("a", ai),
            ("b", bi),
            ("a1", y[0]),
            ("a2", y[1]),
            ("b1", y[2]),
            ("b2", y[3]),
        ],
        &more,
    );
    let rule = if code == 1 {
        "np-select-telerel-some"
    } else {
        "np-select-telerel-none"
    };
    keyed(cx, rule, &fields);
}

/// `NpFieldRel(n, k, A, B)`: `fieldRelB n k A B = true`.
fn field_rel(cx: &mut Cx, n: u64, k: u64, a: &Expr, b: &Expr) {
    assert!(js::field_rel_b(n, k, a, b), "fieldRelB is false");
    let (ai, bi) = (cx.e(a), cx.e(b));
    if !cx.first("NpFieldRel", &[n, k, ai, bi]) {
        return;
    }
    if k == 0 {
        let (h, xs) = main::spine(cx, a);
        let (_, ys) = main::spine(cx, b);
        let xa: Vec<Id> = expr::get_app_args(a).iter().map(|x| cx.e(x)).collect();
        let ya: Vec<Id> = expr::get_app_args(b).iter().map(|x| cx.e(x)).collect();
        let ds = tele::drop_l(cx, &xa, n);
        tele::drop_l(cx, &ya, n);
        cx.row(
            "np-select-fieldrel-leaf",
            &[
                ("n", n),
                ("a", ai),
                ("b", bi),
                ("h", h),
                ("xs", xs),
                ("ys", ys),
                ("ds", ds),
            ],
        );
        return;
    }
    let (Expr::ForallE(a1, a2), Expr::ForallE(_, b2)) = (a, b) else {
        unreachable!()
    };
    field_rel(cx, n, k - 1, a2, b2);
    let y = [&**a1, &**a2, &**b2].map(|y| cx.e(y));
    cx.row(
        "np-select-fieldrel-pi",
        &[
            ("n", n),
            ("k", k),
            ("a", ai),
            ("b", bi),
            ("a1", y[0]),
            ("a2", y[1]),
            ("b2", y[2]),
        ],
    );
}

/// `NpCanonLeaf(d, nF, T, i, tele, bs, l)`: `canonLeaf d nF T i tele = some (bs, l)`; returns
/// `(bs, l)`.
fn canon_leaf(cx: &mut Cx, d: u64, n_f: u64, t: &Expr, i: u64, tele_n: u64) -> (Vec<Expr>, Expr) {
    let out = js::canon_leaf(d, n_f, t, i, tele_n).expect("canonLeaf");
    let ti = cx.e(t);
    let (bsi, li) = (cx.es(&out.0), cx.e(&out.1));
    if !cx.first("NpCanonLeaf", &[d, n_f, ti, i, tele_n, bsi, li]) {
        return out;
    }
    let te = apps::erase(cx, t);
    let cf = tele::fvar_seq(cx, n_f, d);
    let (ws, rest) = tele::pi_doms_with(cx, &cf, &te).expect("targetPiDomsWith");
    let wsi: Vec<Id> = ws.iter().map(|w| cx.e(w)).collect();
    let w = main::get(cx, &wsi, i as usize);
    let (bs, l) = tele::strip(cx, false, &ws[i as usize], tele_n).expect("stripPis");
    debug_assert_eq!((bs, l), out);
    let (tei, cfi, wsa, resti) = (cx.e(&te), cx.es(&cf), cx.ea(&wsi), cx.e(&rest));
    cx.row(
        "np-select-canonleaf",
        &[
            ("d", d),
            ("n_f", n_f),
            ("i", i),
            ("tele", tele_n),
            ("ty", ti),
            ("l", li),
            ("te", tei),
            ("rest", resti),
            ("w", w),
            ("bs", bsi),
            ("cf", cfi),
            ("ws", wsa),
        ],
    );
    out
}

/// The shared reads of a recursive field `i` of `x = w.gen.ctors[c][j]` against the row type
/// `ty`: its kind, `canonLeaf`, the leaf's spine, the class `t`, and `pre = l.getAppArgs.take
/// nPc`. Returns the fields, `us`, `pre` and the head.
fn kinds_rec(
    cx: &mut Cx,
    c: u64,
    j: u64,
    ty: &Expr,
    i: u64,
    t: u64,
    tele_n: u64,
) -> (Fields, Vec<Level>, Vec<Expr>, Expr) {
    let (x, gf) = rd::gen_ctor(cx, c, j);
    let hdr = rd::hdr_fields(cx);
    let get = |k: &str| hdr.iter().find(|x| x.0 == k).unwrap().1;
    let d = get("n_p") + get("k");
    let (bs, l) = canon_leaf(cx, d, x.n_f, ty, i, tele_n);
    let (head, largs) = main::spine(cx, &l);
    let (m, tf) = rd::cls(cx, t, "t_");
    let hd = expr::get_app_fn(&l).clone();
    let Expr::Const(ind, us) = &hd else {
        panic!("the leaf's head is no constant")
    };
    assert_eq!(*ind, m.ind);
    let args: Vec<Id> = expr::get_app_args(&l).iter().map(|a| cx.e(a)).collect();
    let pre_i = tele::take(cx, &args, m.n_pc);
    let pre: Vec<Expr> = expr::get_app_args(&l)
        .into_iter()
        .take(m.n_pc as usize)
        .collect();
    let (tyi, bsi, li, usi) = (cx.e(ty), cx.es(&bs), cx.e(&l), cx.ls(us));
    let fields = with(
        &with(
            &with(
                &[
                    ("c", c),
                    ("j", j),
                    ("i", i),
                    ("t", t),
                    ("tele", tele_n),
                    ("ty", tyi),
                    ("l", li),
                    ("head", head),
                    ("bs", bsi),
                    ("largs", largs),
                    ("pre", pre_i),
                    ("us", usi),
                ],
                &gf,
            ),
            &hdr,
        ),
        &tf,
    );
    (fields, us.clone(), pre, hd)
}

/// The `leaf` clause of `RowRefAt` / `RowMatch` over the fields `≥ i` of `x = w.gen.ctors[c][j]`
/// against the row type `ty`.
fn leaves(cx: &mut Cx, matches: bool, c: u64, j: u64, ty: &Expr, i: u64) {
    let tyi = cx.e(ty);
    let (bus, pre) = if matches {
        ("NpRowMatch", "np-select-rowmatch")
    } else {
        ("NpRowRefLeaf", "np-select-rowrefleaf")
    };
    if !cx.first(bus, &[c, j, tyi, i]) {
        return;
    }
    let (x, gf) = rd::gen_ctor(cx, c, j);
    if i >= x.n_f {
        let fields = with(&[("c", c), ("j", j), ("i", i), ("ty", tyi)], &gf);
        keyed(cx, &format!("{pre}-nil"), &fields);
        return;
    }
    let (code, t, tele_n) = rd::kind(cx, c, j, i);
    if code == 0 {
        leaves(cx, matches, c, j, ty, i + 1);
        let fields = with::<_, &str>(
            &[
                ("c", c),
                ("j", j),
                ("i", i),
                ("t", t),
                ("tele", tele_n),
                ("ty", tyi),
            ],
            &[],
        );
        keyed(cx, &format!("{pre}-ord"), &fields);
        return;
    }
    let (fields, us, args, head) = kinds_rec(cx, c, j, ty, i, t, tele_n);
    if matches {
        let m = cx.x.w.classes[t as usize].clone();
        assert!(key_match(cx, t, &m, &us, &args), "RowMatch: KeyMatch");
        leaves(cx, matches, c, j, ty, i + 1);
        keyed(cx, &format!("{pre}-rec"), &fields);
    } else {
        let app = expr::mk_app_n(head, &args);
        let ids: Vec<Id> = args.iter().map(|a| cx.e(a)).collect();
        let head_i = fields.iter().find(|x| x.0 == "head").unwrap().1;
        let app_i = main::apps(cx, head_i, &ids);
        debug_assert_eq!(app_i, cx.e(&app));
        let names: Vec<Name> =
            cx.x.p
                .original
                .members
                .iter()
                .map(|m| m.former.index)
                .collect();
        rd::occ(cx, &app, &names);
        let h = rd::hdr_a(cx);
        leaves(cx, matches, c, j, ty, i + 1);
        let fields = [
            fields,
            with::<_, &str>(&[("app", app_i)], &[]),
            own(&h.fields),
        ]
        .concat();
        keyed(cx, &format!("{pre}-rec"), &fields);
    }
}

/// `NpRowRefLeaf(K, c, j, ty, i)`.
fn row_ref_leaf(cx: &mut Cx, c: u64, j: u64, ty: &Expr, i: u64) {
    leaves(cx, false, c, j, ty, i);
}

/// `NpRowMatch(K, c, j, ty, i)`.
fn row_match(cx: &mut Cx, c: u64, j: u64, ty: &Expr, i: u64) {
    leaves(cx, true, c, j, ty, i);
}
