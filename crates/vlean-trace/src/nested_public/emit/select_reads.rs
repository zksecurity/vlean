//! Facts of the `header`, `view`, `generator`, `occur` and `infer` families that the `select` and
//! `apart` rows read and that no emitter provides yet, stated by hand (see the how-to of
//! [`super`]). Each function computes the fact from the witness or with con-leche's function,
//! states it with [`Cx::assume`] and returns the fields the reading rows repeat. When the owning
//! family emits, its own function replaces the one here at every call.

use vlean_cert as c;
use vlean_conleche::classes::{self, TargetMajor};
use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::Expr;
use vlean_conleche::generator::{self, ClassCtor, ClassField};
use vlean_conleche::layout::shape;
use vlean_conleche::level::Level;
use vlean_conleche::{len, Name};

use super::cx::{Cx, B};
use super::header;
use super::sink::Id;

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
/// (N2 §1.6, `np-header-hdr`).
pub fn hdr_a(cx: &mut Cx) -> HdrA {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let b = &x.p.original;
    let (n_p, nu, large) = (b.num_params, b.num_universes, cx.large());
    let former_tys: Vec<Expr> = sh.formers().iter().map(|f| f.ty.clone()).collect();
    let t_holes = classes::target_holes(&former_tys, n_p);
    let lps: Vec<Level> = sh.lps().into_iter().map(Level::Param).collect();
    let names: Vec<Expr> = b
        .members
        .iter()
        .map(|m| Expr::Const(m.former.index, vec![]))
        .collect();
    let params = cx.es(&x.w.params);
    let holes = cx.es(&x.w.holes);
    let t_holes_i = cx.es(&t_holes);
    let zero = cx.level_node(c::LevelNode::Zero);
    let sort0 = cx.sort(zero);
    let fv = |cx: &mut Cx, i: u64| cx.fvar(i, sort0);
    let phs: Vec<Id> = (0..n_p).map(|i| fv(cx, i)).collect();
    let k = len(b.members.len());
    let chs: Vec<Id> = (0..k).map(|t| fv(cx, n_p + t)).collect();
    let (phs, chs) = (cx.ea(&phs), cx.ea(&chs));
    let id_lv: Vec<Id> = (0..nu).map(|i| cx.param(i)).collect();
    let sh_lv: Vec<Id> = (0..nu).map(|i| cx.param(i + large)).collect();
    let rec_lv: Vec<Id> = (0..nu + large).map(|i| cx.param(i)).collect();
    let (id_lv, sh_lv_a, rec_lv) = (cx.la(&id_lv), cx.la(&sh_lv), cx.la(&rec_lv));
    let elim = if large == 1 { cx.param(0) } else { zero };
    let nil = cx.la(&[]);
    let recs: Vec<Id> =
        x.p.recursors()
            .iter()
            .map(|r| {
                let slot = cx.slot(r.constant.index);
                cx.cnst(slot, nil)
            })
            .collect();
    let recs = cx.ea(&recs);
    let ps: Vec<Id> = x.w.params.iter().map(|p| cx.e(p)).collect();
    let apps: Vec<Id> = b
        .members
        .iter()
        .map(|m| {
            let slot = cx.slot(m.former.index);
            let mut e = cx.cnst(slot, sh_lv_a);
            for &p in &ps {
                e = cx.app(e, p);
            }
            e
        })
        .collect();
    let member_apps = cx.ea(&apps);
    let fields = vec![
        ("params", params),
        ("holes", holes),
        ("t_holes", t_holes_i),
        ("phs", phs),
        ("chs", chs),
        ("id_lv", id_lv),
        ("sh_lv", sh_lv_a),
        ("rec_lv", rec_lv),
        ("elim", elim),
        ("names", cx.key[0]),
        ("recs", recs),
        ("member_apps", member_apps),
    ];
    let mut values = cx.key.to_vec();
    values.extend(fields.iter().map(|f| f.1));
    cx.assume("NpHdrA", &values);
    HdrA {
        params: x.w.params.clone(),
        names,
        lps,
        t_holes,
        fields,
    }
}

/// `NpCls(K, c, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy)` for `M = w.classes[c]`;
/// returns `M` and the fields as a reading row names them, after `prefix`.
pub fn cls(cx: &mut Cx, c: u64, prefix: &'static str) -> (TargetMajor, Vec<(String, Id)>) {
    let x = cx.x;
    let m = x.w.classes[c as usize].clone();
    let ind = cx.slot(m.ind);
    let (lvls, ds) = (cx.ls(&m.lvls), cx.es(&m.ds));
    let member = m.member.map_or(0, |t| t + 1);
    let former_ty = cx.e(&x.w.gen.former_tys[c as usize]);
    let v = [
        ("ind", ind),
        ("m_lvls", lvls),
        ("m_ds", ds),
        ("n_pc", m.n_pc),
        ("n_idx", m.n_idx),
        ("member", member),
        ("n_ctors", len(m.ctors.len())),
        ("former_ty", former_ty),
    ];
    let mut values = cx.key.to_vec();
    values.push(c);
    values.extend(v.iter().map(|f| f.1));
    cx.assume("NpCls", &values);
    let fields = v
        .iter()
        .map(|(n, i)| (format!("{prefix}{n}"), *i))
        .collect();
    (m, fields)
}

/// `NpClsCtor(K, c, j, slot, nF)`: `M.ctors[j]` of `M = w.classes[c]`; returns `(slot, nF)`.
pub fn cls_ctor(cx: &mut Cx, c: u64, j: u64) -> (Id, u64) {
    let (cv, n_f) = cx.x.w.classes[c as usize].ctors[j as usize].clone();
    let slot = cx.slot(cv.name);
    let values = [cx.key[0], cx.key[1], c, j, slot, n_f];
    cx.assume("NpClsCtor", &values);
    (slot, n_f)
}

/// `NpGenCtor(K, c, j, slot, nF, tyD, tyN, s)`: `x = w.gen.ctors[c][j]` with its minor slot `s`;
/// returns `x` and the fields as a reading row names them.
pub fn gen_ctor(cx: &mut Cx, c: u64, j: u64) -> (ClassCtor, Vec<(&'static str, Id)>) {
    let x = cx.x;
    let g = x.w.gen.ctors[c as usize][j as usize].clone();
    let (s, _) = generator::class_minor_slot(&x.w.read, c, g.cv.name)
        .expect("a generated constructor has its minor slot");
    let slot = cx.slot(g.cv.name);
    let (ty_d, ty_n) = (cx.e(&g.ty_d), cx.e(&g.ty_n));
    let fields = vec![
        ("slot", slot),
        ("n_f", g.n_f),
        ("ty_d", ty_d),
        ("ty_n", ty_n),
        ("s", s),
    ];
    let mut values = vec![cx.key[0], cx.key[1], c, j];
    values.extend(fields.iter().map(|f| f.1));
    cx.assume("NpGenCtor", &values);
    (g, fields)
}

/// `NpKind(K, c, j, i, code, t, tele)`: `kinds[i]` of `w.gen.ctors[c][j]` (`code` 0 ordinary,
/// 1 recursive; `t = tele = 0` for an ordinary field); returns `(code, t, tele)`.
pub fn kind(cx: &mut Cx, c: u64, j: u64, i: u64) -> (u64, u64, u64) {
    let g = &cx.x.w.gen.ctors[c as usize][j as usize];
    let k = match g.kinds.get(i as usize) {
        Some(ClassField::Recursive(t, tele)) => (1, *t, *tele),
        _ => (0, 0, 0),
    };
    let values = [cx.key[0], cx.key[1], c, j, i, k.0, k.1, k.2];
    cx.assume("NpKind", &values);
    k
}

/// `NpFieldsOf(K, c, j, s, fvs, 0)`: `classFieldsOf … ihs 0 fvs = ok kinds` at the minor slot `s`
/// of `w.gen.ctors[c][j]`.
pub fn fields_of(cx: &mut Cx, c: u64, j: u64, s: u64, fvs: &[Expr]) {
    let x = cx.x;
    let g = &x.w.gen.ctors[c as usize][j as usize];
    let sh = shape(&x.p, &x.w.sort);
    let (_, ihs) = generator::class_minor_slot(&x.w.read, c, g.cv.name).unwrap();
    assert_eq!(
        generator::class_fields_of(&sh, g.cv.name, &ihs, 0, fvs).ok(),
        Some(g.kinds.clone()),
        "classFieldsOf"
    );
    let fvs = cx.es(fvs);
    let values = [cx.key[0], cx.key[1], c, j, s, fvs, 0];
    cx.assume("NpFieldsOf", &values);
}

/// `NpViewInd(K, lvl, c, arity, type, nparams, nIdx, all, ctors)` for the inductive `c`; returns
/// its fields after `prefix` (`lvl`, `arity`, `ty`) and the shared ones (`nparams`, `n_idx`,
/// `all`, `ctors`), and the type (raw).
pub fn view_ind(cx: &mut Cx, c: Name, prefix: &str) -> (Vec<(String, Id)>, Expr) {
    let (lvl, ci) = cx.entry(c);
    let ConstantInfo::IndInfo(cv, caps) = ci.clone() else {
        panic!("the constant {c} is not an inductive in its view");
    };
    let arity = len(cv.level_params.len());
    let (slot, ty) = (cx.slot(c), cx.entry_type(&ci));
    let nil = cx.la(&[]);
    let names = |cx: &mut Cx, ns: &[Name]| {
        let ids: Vec<Id> = ns
            .iter()
            .map(|n| {
                let s = cx.slot(*n);
                cx.cnst(s, nil)
            })
            .collect();
        cx.ea(&ids)
    };
    let all = names(cx, &caps.all);
    let ctors = names(cx, &caps.ctors);
    let values = [
        cx.key[0],
        cx.key[1],
        lvl,
        slot,
        arity,
        ty,
        caps.nparams,
        caps.n_idx,
        all,
        ctors,
    ];
    cx.assume("NpViewInd", &values);
    let fields = vec![
        (format!("{prefix}lvl"), lvl),
        (format!("{prefix}arity"), arity),
        (format!("{prefix}ty"), ty),
        ("nparams".into(), caps.nparams),
        ("n_idx".into(), caps.n_idx),
        ("all".into(), all),
        ("ctors".into(), ctors),
    ];
    (fields, cv.ty)
}

/// `NpViewNot(K, c, tag)`: `c` has no source record of kind `tag` (0 ind, 3 defn).
pub fn view_not(cx: &mut Cx, c: Name, tag: u64) {
    let slot = cx.slot(c);
    let values = [cx.key[0], cx.key[1], slot, tag];
    cx.assume("NpViewNot", &values);
}

/// `NpOcc(e, names, 0, 0, 1)`: `e.nestOcc names 0 0 = true` (judged `e`, `names` the block).
pub fn occ(cx: &mut Cx, e: &Expr, names: &[Name]) {
    assert!(vlean_conleche::expr::nest_occ(names, 0, 0, e), "nestOcc");
    let values = [cx.e(e), cx.key[0], 0, 0, 1];
    cx.assume("NpOcc", &values);
}

/// `NpNonProof(K, b, e, 0)`: `nonProofHead view(b) e = false`, which the `infer` emitter does
/// not derive yet.
pub fn non_proof_false(cx: &mut Cx, b: B, e: &Expr) {
    assert!(!vlean_conleche::judgment::norm::non_proof_head(
        &cx.bundles[b as usize].view,
        e
    ));
    let values = [cx.key[0], cx.key[1], b, cx.e(e), 0];
    cx.assume("NpNonProof", &values);
}
