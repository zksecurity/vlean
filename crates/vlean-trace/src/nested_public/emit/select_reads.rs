//! The facts that the `select` and `apart` rows read from other families, each read through the
//! owning family's emitter (`header`, `view`, `generator`, `occur`, `infer`) and returned with the
//! field names the reading rows give them.

use vlean_conleche::classes::{self, TargetMajor};
use vlean_conleche::expr::Expr;
use vlean_conleche::generator::{ClassCtor, ClassField};
use vlean_conleche::layout::shape;
use vlean_conleche::level::Level;
use vlean_conleche::Name;

use super::cx::{Cx, B};
use super::sink::Id;
use super::{generator, header, infer, occur, view};

/// The fields of `NpHdr(K, …)` as a reading row names them.
pub fn hdr_fields(cx: &mut Cx) -> Vec<(&'static str, Id)> {
    let h = header::hdr(cx);
    let names = [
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
    names.into_iter().zip(h).collect()
}

/// The arrays of `NpHdrA` that the rows use, as con-leche values.
pub struct HdrA {
    /// `w.params`.
    pub params: Vec<Expr>,
    /// The block's former constants `const c []` (`names`).
    pub names: Vec<Expr>,
    /// `p.lps.map .param`, whose A2 image is `shLv`.
    pub lps: Vec<Level>,
    /// `targetHoles formerTys |params|`.
    pub t_holes: Vec<Expr>,
    /// The fields of the fact as a reading row names them.
    pub fields: Vec<(&'static str, Id)>,
}

/// `NpHdrA(K, params, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs, memberApps)`
/// ([`header::hdr_a`]), with the con-leche values of the arrays the rows compute with.
pub fn hdr_a(cx: &mut Cx) -> HdrA {
    const NAMES: [&str; 12] = [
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
    ];
    let a = header::hdr_a(cx);
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let former_tys: Vec<Expr> = sh.formers().iter().map(|f| f.ty.clone()).collect();
    let t_holes = classes::target_holes(&former_tys, x.p.original.num_params);
    let lps: Vec<Level> = sh.lps().into_iter().map(Level::Param).collect();
    let names = header::names(cx);
    assert_eq!(
        [cx.es(&x.w.params), cx.es(&t_holes), cx.es(&names)],
        [a[0], a[2], a[9]],
        "the header's arrays"
    );
    HdrA {
        params: x.w.params.clone(),
        names,
        lps,
        t_holes,
        fields: NAMES.into_iter().zip(a).collect(),
    }
}

/// `NpCls(K, c, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy)` ([`header::cls`]) for
/// `M = w.classes[c]`; returns `M` and the fields as a reading row names them, after `prefix`.
pub fn cls(cx: &mut Cx, c: u64, prefix: &'static str) -> (TargetMajor, Vec<(String, Id)>) {
    let f = header::cls(cx, c as usize);
    let v = [
        ("ind", f.ind),
        ("m_lvls", f.lvls),
        ("m_ds", f.ds),
        ("n_pc", f.n_pc),
        ("n_idx", f.n_idx),
        ("member", f.member),
        ("n_ctors", f.n_ctors),
        ("former_ty", f.former_ty),
    ];
    let fields = v
        .iter()
        .map(|(n, i)| (format!("{prefix}{n}"), *i))
        .collect();
    (cx.x.w.classes[c as usize].clone(), fields)
}

/// `NpClsCtor(K, c, j, slot, nF)` ([`header::cls_ctor`]); returns `(slot, nF)`.
pub fn cls_ctor(cx: &mut Cx, c: u64, j: u64) -> (Id, u64) {
    header::cls_ctor(cx, c as usize, j as usize)
}

/// `NpGenCtor(K, c, j, slot, nF, tyD, tyN, s)` ([`header::gen_ctor`]): `x = w.gen.ctors[c][j]`
/// with its minor slot `s`; returns `x` and the fields as a reading row names them.
pub fn gen_ctor(cx: &mut Cx, c: u64, j: u64) -> (ClassCtor, Vec<(&'static str, Id)>) {
    let f = header::gen_ctor(cx, c as usize, j as usize);
    let g = cx.x.w.gen.ctors[c as usize][j as usize].clone();
    let fields = ["slot", "n_f", "ty_d", "ty_n", "s"]
        .into_iter()
        .zip(f)
        .collect();
    (g, fields)
}

/// `NpKind(K, c, j, i, code, t, tele)` ([`header::kind`]); returns `(code, t, tele)`.
pub fn kind(cx: &mut Cx, c: u64, j: u64, i: u64) -> (u64, u64, u64) {
    header::kind(cx, c as usize, j as usize, i as usize)
}

/// `NpFieldsOf(K, c, j, s, fvs, 0)` ([`generator::fields_of`]): `classFieldsOf … ihs 0 fvs = ok
/// kinds` at the minor slot `s` of `w.gen.ctors[c][j]`.
pub fn fields_of(cx: &mut Cx, c: u64, j: u64, s: u64, fvs: &[Expr]) {
    let kinds: Vec<ClassField> = generator::fields_of(cx, c, j, s, fvs, 0);
    let g = &cx.x.w.gen.ctors[c as usize][j as usize];
    assert_eq!(kinds, g.kinds, "classFieldsOf");
}

/// `NpViewInd(K, 0, c, arity, type, nparams, nIdx, all, ctors)` ([`view::ind`]) for the source
/// inductive `c`; returns its fields after `prefix` (`lvl`, `arity`, `ty`) and the shared ones
/// (`nparams`, `n_idx`, `all`, `ctors`), and the type (raw).
pub fn view_ind(cx: &mut Cx, c: Name, prefix: &str) -> (Vec<(String, Id)>, Expr) {
    let v = view::ind(cx, c);
    let fields = vec![
        (format!("{prefix}lvl"), 0),
        (format!("{prefix}arity"), v.arity),
        (format!("{prefix}ty"), v.ty),
        ("nparams".into(), v.nparams),
        ("n_idx".into(), v.n_idx),
        ("all".into(), v.all),
        ("ctors".into(), v.ctors),
    ];
    (fields, v.cv.ty)
}

/// `NpViewNot(K, c, tag)` ([`view::not`]): `c` has no source record of kind `tag`.
pub fn view_not(cx: &mut Cx, c: Name, tag: u64) {
    view::not(cx, c, tag);
}

/// `NpOcc(e, names, 0, 0, 1)` ([`occur::occ`]): `e.nestOcc names 0 0 = true` (judged `e`,
/// `names` the block).
pub fn occ(cx: &mut Cx, e: &Expr) {
    let names = header::names(cx);
    assert!(occur::occ(cx, e, &names, 0, 0), "nestOcc");
}

/// `NpNonProof(K, b, e, 0)`: `nonProofHead view(b) e = false`, by the `infer` rows.
pub fn non_proof_false(cx: &mut Cx, b: B, e: &Expr) {
    assert!(!infer::non_proof(cx, b, e), "nonProofHead is true");
}
