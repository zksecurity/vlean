//! The `generator` rows (`docs/nested-public/generator.json`, N2 §1.14): con-leche's recursor
//! generator (`Kernel/Inductives/GenRec.lean`) and the generator input `pubGenWithData`
//! (`NestedPublicGenerator.lean`, `NestedPublicWalkedGenerator.lean`), run on the witness's
//! `w.gen`. Each function emits one row per call of the source function and the case it takes,
//! and checks its result against the mirror (`vlean_conleche::generator`,
//! `vlean_conleche::judgment::select`).

use vlean_conleche::classes::{motive_slot, BlockShape, ClassSlot, TargetMajor};
use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::generator::{self as cg, ClassField, ClassGen};
use vlean_conleche::judgment::select::pub_ctor_with;
use vlean_conleche::layout::shape;
use vlean_conleche::level::Level;
use vlean_conleche::{add, len, Name, Nat};

use super::cx::Cx;
use super::shift::Op;
use super::sink::Id;
use super::{catalog, header, main, shift, tele, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots: the whole-block fact `NpGen(K)` (read by the seal), and the generated type
/// and rules of every recursor (read by `recursor` and `iota`), each equal to the witness's
/// `gtys`/`gens`, which the certificate compares with the block's recursors.
pub fn roots(cx: &mut Cx) {
    gen(cx);
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    for (r, rec) in sh.recs.iter().enumerate() {
        let c = x.w.read.rec_cls[r];
        let ty = gen_rec_ty(cx, c);
        assert_eq!(ty, x.w.gtys[r], "the generated type of recursor {r}");
        let rlvls: Vec<Level> = rec
            .cv_r
            .level_params
            .iter()
            .map(|&n| Level::Param(n))
            .collect();
        assert_eq!(x.w.gens[r].len(), x.w.gen.ctors[c as usize].len());
        for (j, stored) in x.w.gens[r].iter().enumerate() {
            let rule = gen_rule(cx, c, len(j), &rlvls);
            assert_eq!(&rule, stored, "the generated rule {j} of recursor {r}");
        }
    }
}

type Fields = Vec<(&'static str, u64)>;

/// The generator input `w.gen`.
fn g<'a>(cx: &Cx<'a>) -> &'a ClassGen {
    let x: &'a crate::nested_public::Produced = cx.x;
    &x.w.gen
}

/// The block's shape at the witness's sort.
fn sh(cx: &Cx) -> BlockShape {
    shape(&cx.x.p, &cx.x.w.sort)
}

/// The header fields `hdr_*` of a row (`NpHdr(K, …)`, family `header`).
fn hdr(cx: &mut Cx) -> Fields {
    const NAMES: [&str; 16] = [
        "hdr_q",
        "hdr_nu",
        "hdr_n_p",
        "hdr_large",
        "hdr_k",
        "hdr_n_recs",
        "hdr_n_aux",
        "hdr_n_slots",
        "hdr_n_cls",
        "hdr_n_minors",
        "hdr_n_rules_tot",
        "hdr_n_tbls",
        "hdr_rec_prefix",
        "hdr_sort",
        "hdr_is_prop",
        "hdr_recursive",
    ];
    NAMES.into_iter().zip(header::hdr(cx)).collect()
}

/// The header arrays `hdra_*` of a row (`NpHdrA(K, …)`, provided by `np-header-hdr`), computed as
/// the header computes them.
fn hdr_a(cx: &mut Cx) -> Fields {
    let x = cx.x;
    let (b, w) = (&x.p.original, &x.w);
    let sh = sh(cx);
    let (nu, np, large) = (b.num_universes, b.num_params, cx.large());
    let ps = sh.lps();
    let sh_levels: Vec<Level> = ps.iter().map(|&p| Level::Param(p)).collect();
    let param_ids: Vec<Id> = w.params.iter().map(|e| cx.e(e)).collect();
    let params = cx.ea(&param_ids);
    let holes = cx.es(&w.holes);
    let phs = tele::fvar_seq(cx, np, 0);
    let phs = cx.es(&phs);
    let chs = tele::fvar_seq(cx, len(b.members.len()), np);
    let chs = cx.es(&chs);
    let id_lv = catalog::level_params(cx, 0, nu);
    let sh_lv = catalog::level_params(cx, large, nu);
    let rec_lv = catalog::level_params(cx, 0, nu + large);
    let elim = cx.l(&g(cx).elim);
    let mut t_holes = vec![];
    let mut apps = vec![];
    for (t, m) in sh.members.iter().enumerate() {
        let r = shift::linst(cx, &ps, &m.cv_t.ty, &sh_levels);
        let typer = cx.e(&r);
        t_holes.push(cx.fvar(np + len(t), typer));
        let slot = cx.slot(m.cv_t.name);
        let head = cx.cnst(slot, sh_lv);
        apps.push(main::apps(cx, head, &param_ids));
    }
    let t_holes = cx.ea(&t_holes);
    let member_apps = cx.ea(&apps);
    let lnil = cx.la(&[]);
    let recs: Vec<Id> = sh
        .recs
        .iter()
        .map(|r| {
            let slot = cx.slot(r.cv_r.name);
            cx.cnst(slot, lnil)
        })
        .collect();
    let recs = cx.ea(&recs);
    vec![
        ("hdra_params", params),
        ("hdra_holes", holes),
        ("hdra_t_holes", t_holes),
        ("hdra_phs", phs),
        ("hdra_chs", chs),
        ("hdra_id_lv", id_lv),
        ("hdra_sh_lv", sh_lv),
        ("hdra_rec_lv", rec_lv),
        ("hdra_elim", elim),
        ("hdra_names", cx.key[0]),
        ("hdra_recs", recs),
        ("hdra_member_apps", member_apps),
    ]
}

/// The arrays `enil`, `lnil` of a row (`NpMap`'s unused arrays).
fn nils(cx: &mut Cx) -> Fields {
    vec![("enil", cx.ea(&[])), ("lnil", cx.la(&[]))]
}

/// `NpMap(9, …, xs, ys)`: `ys = xs.map fvarTypeD` (family `shift`); returns `ys` and their ids.
fn fvtype(cx: &mut Cx, xs: &[Expr]) -> (Vec<Expr>, Vec<Id>) {
    let ys = shift::map(cx, Op::FvType, xs);
    let ids = ys.iter().map(|y| cx.e(y)).collect();
    (ys, ids)
}

/// The ids of judged terms.
fn ids(cx: &mut Cx, xs: &[Expr]) -> Vec<Id> {
    xs.iter().map(|x| cx.e(x)).collect()
}

/// `NpGenHdr(K, pre, pvars)` (provided by `np-header-hdr`): `pre = w.gen.pre` and `pvars`, the
/// parameters then the slot variables. Returns `(pre, pre's entries, pvars, pvars' entries)`.
fn gen_hdr(cx: &mut Cx) -> (Id, Vec<Id>, Id, Vec<Id>) {
    let g = g(cx);
    let pre_ids = ids(cx, &g.pre);
    let pvars: Vec<Expr> = (0..len(g.pre.len()))
        .map(|i| match i < g.n_p {
            true => g.params[i as usize].clone(),
            false => g.slot_var(i - g.n_p),
        })
        .collect();
    let pvar_ids = ids(cx, &pvars);
    let (pre, pvars) = (cx.ea(&pre_ids), cx.ea(&pvar_ids));
    (pre, pre_ids, pvars, pvar_ids)
}

/// The class entry's fields `NpCls(K, c, …)` (family `header`) but `c` and `member`.
fn cls(cx: &mut Cx, c: Nat) -> Fields {
    let g = g(cx);
    let m = &g.cls[c as usize];
    vec![
        ("ind", cx.slot(m.ind)),
        ("lvls", cx.ls(&m.lvls)),
        ("ds", cx.es(&m.ds)),
        ("n_pc", m.n_pc),
        ("n_idx", m.n_idx),
        ("n_ctors", len(m.ctors.len())),
        ("former_ty", cx.e(&g.former_tys[c as usize])),
    ]
}

/// The class entry's `member` code: `t + 1` for member `t`, 0 outside.
fn member(m: &TargetMajor) -> u64 {
    m.member.map_or(0, |t| t + 1)
}

/// The slot `s` of `w.read.slots` as `NpSlot(K, s, motive, ind, lvls, ds, cls, ctor, nIhs)`
/// (family `header`): `(motive, cls, ctor)` and the fields `ind`, `lvls`, `ds`, `n_ihs`.
fn slot_entry(cx: &mut Cx, s: Nat) -> (u64, u64, Id, Fields) {
    let slots = &g(cx).slots;
    match &slots[s as usize] {
        ClassSlot::Motive(key) => {
            let cls = len(slots[..s as usize]
                .iter()
                .filter(|x| matches!(x, ClassSlot::Motive(_)))
                .count());
            let ind = cx.slot(key.ind);
            let fields = vec![
                ("ind", ind),
                ("lvls", cx.ls(&key.lvls)),
                ("ds", cx.es(&key.ds)),
                ("n_ihs", 0),
            ];
            (1, cls, ind, fields)
        }
        ClassSlot::Minor(c, ctor, ihs) => {
            let ctor = cx.slot(*ctor);
            let fields = vec![
                ("ind", ctor),
                ("lvls", cx.la(&[])),
                ("ds", cx.ea(&[])),
                ("n_ihs", len(ihs.len())),
            ];
            (0, *c, ctor, fields)
        }
    }
}

/// The generator entry `NpGenCtor(K, c, j, slot, nF, tyD, tyN, s)` (family `header`): its
/// fields, `s` the minor slot of the constructor.
fn gen_ctor(cx: &mut Cx, c: Nat, j: Nat) -> Fields {
    let g = g(cx);
    let x = &g.ctors[c as usize][j as usize];
    let s = g
        .slots
        .iter()
        .position(|sl| matches!(sl, ClassSlot::Minor(c2, k, _) if *c2 == c && *k == x.cv.name))
        .expect("the minor slot of a generated constructor");
    vec![
        ("slot", cx.slot(x.cv.name)),
        ("n_f", x.n_f),
        ("ty_d", cx.e(&x.ty_d)),
        ("ty_n", cx.e(&x.ty_n)),
        ("s", len(s)),
    ]
}

// Facts of families that do not provide them yet, stated by hand from the mirror.

/// `NpMotPos(K, s, mp)` (family `classes`): the motive positions `< s` as `bvar` codes; returns
/// `mp` and its entries.
fn mot_pos(cx: &mut Cx, s: Nat) -> (Id, Vec<Id>) {
    let slots = &g(cx).slots;
    let ids: Vec<Id> = (0..s)
        .filter(|&p| matches!(slots[p as usize], ClassSlot::Motive(_)))
        .map(|p| cx.node(vlean_cert::ExprNode::Bvar { index: p }))
        .collect();
    let mp = cx.ea(&ids);
    let key = cx.key;
    cx.assume("NpMotPos", &[key[0], key[1], s, mp]);
    (mp, ids)
}

/// `NpClasses(K)` (family `classes`): C20–C24.
fn classes_done(cx: &mut Cx) {
    let key = cx.key;
    cx.assume("NpClasses", &key);
}

/// `NpOcc(w, names, 0, 0, bit)` (family `occur`): `bit = w.nestOcc names 0 0`, `names` the
/// block's members.
fn occ(cx: &mut Cx, w: &Expr) -> bool {
    let bit = expr::nest_occ(&sh(cx).member_names(), 0, 0, w);
    let wi = cx.e(w);
    let names = cx.key[0];
    cx.assume("NpOcc", &[wi, names, 0, 0, u64::from(bit)]);
    bit
}

/// `NpPiAll(e, n, ds, res)` (family `tele`) for a view entry's raw type `e` over `ps`:
/// `tele::pi_all` stores judged terms only. Returns `(n, ds, res)`.
fn pi_all_raw(cx: &mut Cx, e: &Expr, ps: &[Name]) -> (Nat, Id, Id) {
    let (ds, res) = expr::pi_binders(e);
    let ei = cx.e_in(e, ps);
    let dsi: Vec<Id> = ds.iter().map(|d| cx.e_in(d, ps)).collect();
    let (dsa, resi) = (cx.ea(&dsi), cx.e_in(&res, ps));
    cx.assume("NpPiAll", &[ei, len(ds.len()), dsa, resi]);
    assert!(matches!(res, Expr::Sort(_)), "a definition-headed former");
    (len(ds.len()), dsa, resi)
}

// `classMinorSlot` (`GenRec.lean:216–228`).

/// `NpMinorScan(K, c, C, s, hits, at)` for every `s ≤ nSlots`: the `filterMap` over the slots,
/// one row per slot by its case. Returns the final `(hits, at)`.
pub fn minor_scan(cx: &mut Cx, c: Nat, ctor: Name) -> (Nat, Nat) {
    let slot = cx.slot(ctor);
    let base = [("c", c), ("ctor", slot)];
    cx.keyed("np-generator-scan-nil", &base);
    let (mut hits, mut at) = (0, 0);
    for s in 0..len(g(cx).slots.len()) {
        let (motive, cls, sctor, entry) = slot_entry(cx, s);
        let mut fields = base.to_vec();
        fields.extend([("s", s), ("hits", hits), ("at", at)]);
        let rule = if motive == 1 {
            // `| _ => none` at a motive
            fields.extend([("cls", cls), ("sctor", sctor)]);
            "np-generator-scan-motive"
        } else if cls == c && sctor == slot {
            // `| .minor c' C' ihs => if c' == c && C' == C then some (s, ihs)`
            (hits, at) = (hits + 1, s);
            "np-generator-scan-hit"
        } else if cls != c {
            fields.extend([("cls", cls), ("sctor", sctor)]);
            "np-generator-scan-miss-cls"
        } else {
            fields.push(("sctor", sctor));
            "np-generator-scan-miss-ctor"
        };
        fields.extend(entry);
        cx.keyed(rule, &fields);
    }
    (hits, at)
}

/// `NpMinorSlot(K, c, C, s)`: `classMinorSlot rd c C = ok (s, ihs)`. Returns `s`.
pub fn minor_slot(cx: &mut Cx, c: Nat, ctor: Name) -> Nat {
    let (hits, s) = minor_scan(cx, c, ctor);
    let expected = cg::class_minor_slot(&cx.x.w.read, c, ctor).expect("one minor premise");
    assert_eq!((hits, s), (1, expected.0), "classMinorSlot {c} {ctor}");
    let slot = cx.slot(ctor);
    let mut fields = vec![("c", c), ("ctor", slot), ("s", s)];
    fields.extend(hdr(cx));
    cx.keyed("np-generator-minorslot", &fields);
    s
}

// `classFieldsOf` (`GenRec.lean:239–250`).

/// `NpIhScan(K, s, i, l, hits, t)` for every `l ≤ nIhs`, from the end: `(ihs.drop l).filter
/// (·.1 == i)` of the minor slot `s`. Returns `(hits, t)` at `l = 0`.
pub fn ih_scan(cx: &mut Cx, s: Nat, i: Nat) -> (Nat, Nat) {
    let ClassSlot::Minor(_, _, ihs) = &g(cx).slots[s as usize] else {
        panic!("the IHs of a motive slot");
    };
    let (_, cls, sctor, entry) = slot_entry(cx, s);
    let mut fields = vec![("s", s), ("i", i), ("cls", cls), ("sctor", sctor)];
    fields.extend(entry);
    cx.keyed("np-generator-ihscan-nil", &fields);
    let (mut hits, mut t) = (0, 0);
    for (l, &(field, c)) in ihs.iter().enumerate().rev() {
        let fields = [
            ("s", s),
            ("i", i),
            ("l", len(l)),
            ("hits", hits),
            ("t", t),
            ("field", field),
            ("cls", c),
        ];
        if field == i {
            (hits, t) = (hits + 1, c);
            cx.keyed("np-generator-ihscan-hit", &fields);
        } else {
            cx.keyed("np-generator-ihscan-miss", &fields);
        }
    }
    (hits, t)
}

/// `NpFieldsOf(K, c, j, s, fvs, i)`: `classFieldsOf p C ihs i (fvs.drop i) = ok (kinds.drop i)`,
/// one row per field. Returns the kinds of the fields `≥ i`.
pub fn fields_of(cx: &mut Cx, c: Nat, j: Nat, s: Nat, fvs: &[Expr], i: Nat) -> Vec<ClassField> {
    let fv_ids = ids(cx, fvs);
    let fvs_id = cx.ea(&fv_ids);
    let mut fields = vec![("c", c), ("j", j), ("s", s), ("fvs", fvs_id), ("i", i)];
    let Some(f) = fvs.get(i as usize) else {
        // `| [] => .ok []`
        let entry = gen_ctor(cx, c, j);
        let names = ["gslot", "n_f", "gty_d", "gty_n", "gs"];
        fields.extend(names.into_iter().zip(entry.iter().map(|(_, v)| *v)));
        cx.keyed("np-generator-fields-nil", &fields);
        return vec![];
    };
    // `| f :: fs => let w := f.fvarTypeD; match w.nestOcc p.memberNames 0 0, ihs.filter (·.1 == i)`
    let Expr::FVar(fidx, w) = f else {
        panic!("an opened field is not a variable");
    };
    main::get(cx, &fv_ids, i as usize);
    let bit = occ(cx, w);
    let (hits, t) = ih_scan(cx, s, i);
    let mut rest = fields_of(cx, c, j, s, fvs, i + 1);
    let wi = cx.e(w);
    fields.extend([("f", fv_ids[i as usize]), ("fidx", *fidx), ("w", wi)]);
    let kind = match (bit, hits) {
        // `| false, [] => .ordinary`
        (false, 0) => {
            fields.extend([("kt", 0), ("ktele", 0)]);
            cx.keyed("np-generator-fields-ord", &fields);
            ClassField::Ordinary
        }
        // `| true, [(_, t)] => .recursive t (piBinders w).1.length`
        (true, 1) => {
            let (ds, res) = tele::pi_all(cx, w);
            let tele = len(ds.len());
            let (pds, pres) = (cx.es(&ds), cx.e(&res));
            fields.extend([("t", t), ("tele", tele), ("pds", pds), ("pres", pres)]);
            cx.keyed("np-generator-fields-rec", &fields);
            ClassField::Recursive(t, tele)
        }
        _ => panic!("classFieldsOf fails at field {i}"),
    };
    rest.insert(0, kind);
    rest
}

// `pubCtorWith`, `pubCtorsWith`, `pubFormerTy` (`NestedPublicWalkedGenerator.lean:23–40`,
// `NestedPublicGenerator.lean:57–61`).

/// `NpCtorGen(K, c, j)`: `pubCtorWith` gives the generator entry `j` of class `c`.
pub fn ctor_gen(cx: &mut Cx, c: Nat, j: Nat) {
    if !cx.first("NpCtorGen", &[c, j]) {
        return;
    }
    let (x, g) = (cx.x, g(cx));
    let (m, gc) = (&g.cls[c as usize], &g.ctors[c as usize][j as usize]);
    let (cv, nf) = &m.ctors[j as usize];
    let s = minor_slot(cx, c, cv.name);
    let mut fields = vec![("c", c), ("j", j)];
    fields.extend(cls(cx, c));
    fields.extend(gen_ctor(cx, c, j));
    let (at, rule) = match m.member {
        // `targetCtorAt`: a member's constructor is its shape type `T*` (`NpCtorE.typeR`)
        Some(t) => {
            let sh = sh(cx);
            let ps = sh.lps();
            let sh_levels: Vec<Level> = ps.iter().map(|&p| Level::Param(p)).collect();
            let (scv, _) = &sh.members[t as usize].ctors[j as usize];
            let ce_type = cx.e_in(&scv.ty, &scv.level_params);
            let at = shift::linst(cx, &ps, &scv.ty, &sh_levels);
            let ce_type_r = cx.e(&at);
            fields.extend([("t", t), ("ce_type", ce_type), ("ce_type_r", ce_type_r)]);
            (at, "np-generator-ctor-member")
        }
        // an outside constructor's source view type at the class's levels
        None => {
            let (lvl, ci) = view::any(cx, cv.name);
            assert_eq!(lvl, 0, "an outside constructor is a source entry");
            let ConstantInfo::CtorInfo(vcv, v_np, v_nf, parent) = ci else {
                panic!("{} is not a constructor in the view", cv.name);
            };
            let vtype = cx.e_in(&vcv.ty, &vcv.level_params);
            let at = shift::linst(cx, &vcv.level_params, &vcv.ty, &m.lvls);
            let at_id = cx.e(&at);
            fields.extend([
                ("arity", len(vcv.level_params.len())),
                ("vtype", vtype),
                ("v_np", v_np),
                ("v_nf", v_nf),
                ("parent", cx.slot(parent)),
                ("at", at_id),
            ]);
            (at, "np-generator-ctor-outside")
        }
    };
    assert_eq!(at, vlean_conleche::classes::target_ctor_at(m, cv));
    let ty_d = tele::inst_pis(cx, &m.ds, &at).expect("the parameters instantiate");
    assert_eq!(ty_d, gc.ty_d, "tyD of class {c} constructor {j}");
    fields.extend(hdr(cx));
    let sh = sh(cx);
    let (fvs, body) =
        tele::open(cx, &gc.ty_n, *nf, sh.n_p + sh.k()).expect("the datum's fields open");
    let fvs_id = cx.es(&fvs);
    let body = cx.e(&body);
    fields.extend([("fvs", fvs_id), ("body", body)]);
    let kinds = fields_of(cx, c, j, s, &fvs, 0);
    assert_eq!(kinds, gc.kinds, "the kinds of class {c} constructor {j}");
    let expected = pub_ctor_with(&sh, &x.w.read, m, c, &m.ctors[j as usize], &gc.ty_n);
    assert_eq!(expected.as_ref(), Some(gc), "pubCtorWith {c} {j}");
    cx.keyed(rule, &fields);
}

/// `NpCtorGenAll(K, c, 0)`: the `mapM` of `pubCtorWith` over the constructors of class `c`, as a
/// suffix chain from `nCtors`.
pub fn ctor_gen_all(cx: &mut Cx, c: Nat) {
    let m = &g(cx).cls[c as usize];
    let mut fields = vec![("c", c), ("member", member(m))];
    fields.extend(cls(cx, c));
    cx.keyed("np-generator-ctorgenall-nil", &fields);
    for j in (0..len(m.ctors.len())).rev() {
        ctor_gen(cx, c, j);
        cx.keyed("np-generator-ctorgenall-cons", &[("c", c), ("j", j)]);
    }
}

/// `NpFormerTy(K, c)`: `pubFormerTy p m = some formerTy` for class `c`.
pub fn former_ty(cx: &mut Cx, c: Nat) {
    if !cx.first("NpFormerTy", &[c]) {
        return;
    }
    let g = g(cx);
    let (m, ft) = (&g.cls[c as usize], &g.former_tys[c as usize]);
    let mut fields = vec![("c", c)];
    fields.extend(cls(cx, c));
    match m.member {
        // `| some t => (p.formers.getD t default).type`: the member's `NpMem.typeR`
        Some(t) => {
            let sh = sh(cx);
            let mem = &sh.members[t as usize];
            assert_eq!(ft, &mem.cv_t.ty, "the former type of member {t}");
            let mtype = cx.e_in(&mem.cv_t.ty, &mem.cv_t.level_params);
            fields.extend([
                ("t", t),
                ("mslot", cx.slot(mem.cv_t.name)),
                ("m_n_idx", mem.n_idx),
                ("m_n_ctors", len(mem.ctors.len())),
                ("mtype", mtype),
            ]);
            cx.keyed("np-generator-formerty-member", &fields);
        }
        // `| none => (pubOutsideFormer fe m.ind m.lvls).map (·.2)`: the source view type at the
        // class's levels, sort-headed
        None => {
            let (lvl, ci) = view::any(cx, m.ind);
            assert_eq!(lvl, 0, "an outside class is a source inductive");
            let ConstantInfo::IndInfo(vcv, caps) = ci else {
                panic!("{} is not an inductive in the view", m.ind);
            };
            let ps = &vcv.level_params;
            let vtype = cx.e_in(&vcv.ty, ps);
            let (pn, pds, pres) = pi_all_raw(cx, &vcv.ty, ps);
            let out = shift::linst(cx, ps, &vcv.ty, &m.lvls);
            assert_eq!(&out, ft, "the former type of outside class {c}");
            let lnil = cx.la(&[]);
            let all: Vec<Id> = caps
                .all
                .iter()
                .map(|&n| {
                    let s = cx.slot(n);
                    cx.cnst(s, lnil)
                })
                .collect();
            let ctors: Vec<Id> = caps
                .ctors
                .iter()
                .map(|&n| {
                    let s = cx.slot(n);
                    cx.cnst(s, lnil)
                })
                .collect();
            fields.extend([
                ("arity", len(ps.len())),
                ("vtype", vtype),
                ("nparams", caps.nparams),
                ("v_n_idx", caps.n_idx),
                ("all", cx.ea(&all)),
                ("ctors", cx.ea(&ctors)),
                ("pn", pn),
                ("pds", pds),
                ("pres", pres),
            ]);
            cx.keyed("np-generator-formerty-outside", &fields);
        }
    }
}

// `ClassGen.major`, `motiveTy`, `ihParts`, `minorTy` (`GenRec.lean:120–159`).

/// `NpMajorAt(K, c, d, ifs, maj)`: `g.major c d = some (ifs, maj)`.
pub fn major(cx: &mut Cx, c: Nat, d: Nat) -> (Vec<Expr>, Expr) {
    let g = g(cx);
    let m = &g.cls[c as usize];
    let ty = tele::inst_pis(cx, &m.ds, &g.former_tys[c as usize]).expect("the class's type");
    let (ifs, body) = tele::open(cx, &ty, m.n_idx, d).expect("the class's indices open");
    let (ds_ids, if_ids) = (ids(cx, &m.ds), ids(cx, &ifs));
    let args = main::concat(cx, &ds_ids, &if_ids);
    let head_e = expr::cnst(m.ind, m.lvls.clone());
    let head = cx.e(&head_e);
    let maj_id = main::apps(cx, head, &[ds_ids, if_ids].concat());
    let maj = expr::mk_app_n(head_e, &[m.ds.clone(), ifs.clone()].concat());
    assert_eq!(cx.e(&maj), maj_id);
    assert_eq!(
        Some((ifs.clone(), maj.clone())),
        g.major(c, d),
        "major {c} {d}"
    );
    let mut fields = vec![("c", c), ("d", d), ("member", member(m))];
    fields.extend(cls(cx, c));
    let (ty, ifs_id, body) = (cx.e(&ty), cx.es(&ifs), cx.e(&body));
    fields.extend([
        ("ty", ty),
        ("ifs", ifs_id),
        ("body", body),
        ("args", args),
        ("head", head),
        ("maj", maj_id),
    ]);
    cx.keyed("np-generator-major", &fields);
    (ifs, maj)
}

/// `NpMotiveTy(K, c, d, out)`: `g.motiveTy c d = some out`.
pub fn motive_ty(cx: &mut Cx, c: Nat, d: Nat) -> Expr {
    let (ifs, maj) = major(cx, c, d);
    let (doms, _) = fvtype(cx, &ifs);
    let srt = expr::sort(g(cx).elim.clone());
    let body = expr::pi(maj.clone(), srt.clone());
    let out = shift::close(cx, false, &doms, d, &body);
    assert_eq!(
        Some(&out),
        g(cx).motive_ty(c, d).as_ref(),
        "motiveTy {c} {d}"
    );
    let mut fields = vec![
        ("c", c),
        ("d", d),
        ("ifs", cx.es(&ifs)),
        ("maj", cx.e(&maj)),
        ("doms", cx.es(&doms)),
        ("body", cx.e(&body)),
        ("srt", cx.e(&srt)),
        ("out", cx.e(&out)),
    ];
    fields.extend(nils(cx));
    fields.extend(hdr_a(cx));
    cx.keyed("np-generator-motivety", &fields);
    out
}

/// `NpIhParts(K, t, tele, w, d, xs, idx)`: `g.ihParts t tele w d = some (xs, idx)`.
pub fn ih_parts(cx: &mut Cx, t: Nat, tele: Nat, w: &Expr, d: Nat) -> (Vec<Expr>, Vec<Expr>) {
    let g = g(cx);
    let (xs, leaf) = tele::open(cx, w, tele, d).expect("the IH's telescope opens");
    let (head, args) = main::spine(cx, &leaf);
    let arg_es = expr::get_app_args(&leaf);
    let arg_ids = ids(cx, &arg_es);
    let m = &g.cls[t as usize];
    let idx = tele::drop_l(cx, &arg_ids, m.n_pc);
    let idx_es: Vec<Expr> = arg_es.into_iter().skip(m.n_pc as usize).collect();
    assert_eq!(
        Some((xs.clone(), idx_es.clone())),
        g.ih_parts(t, tele, w, d),
        "ihParts {t} {tele} {d}"
    );
    let mut fields = vec![
        ("t", t),
        ("tele", tele),
        ("w", cx.e(w)),
        ("d", d),
        ("xs", cx.es(&xs)),
        ("leaf", cx.e(&leaf)),
        ("head", head),
        ("args", args),
        ("member", member(m)),
        ("idx", idx),
    ];
    fields.extend(cls(cx, t));
    cx.keyed("np-generator-ihparts", &fields);
    (xs, idx_es)
}

/// `g.motVar c` (`GenRec.lean:116–117`) as a row reads it: `NpMotPos(K, nSlots, mp)`, `Get(mp, c)
/// = bvar s`, the variable `fvar (nP + s) (sort 0)`. Returns it and the fields `m*`.
fn mot_var(cx: &mut Cx, c: Nat) -> (Expr, Fields) {
    let g = g(cx);
    let (mp, ids) = mot_pos(cx, len(g.slots.len()));
    let me = main::get(cx, &ids, c as usize);
    let rd = vlean_conleche::classes::ClassRead {
        slots: g.slots.clone(),
        rec_cls: vec![],
    };
    let s = motive_slot(&rd, c).expect("the class's motive");
    let v = g.mot_var(c);
    assert_eq!(v, expr::fvar(g.n_p + s, expr::sort0()));
    let z = cx.l(&Level::Zero);
    let sz = cx.sort(z);
    let fields = vec![
        ("ms", s),
        ("mmp", mp),
        ("mme", me),
        ("mmv", cx.e(&v)),
        ("msz", sz),
        ("mz", z),
    ];
    (v, fields)
}

/// `NpMinorTy(K, c, j, d, out)`: `g.minorTy c x d = some out` for the generator entry `x = j`.
pub fn minor_ty(cx: &mut Cx, c: Nat, j: Nat, d: Nat) -> Expr {
    let g = g(cx);
    let (m, x) = (&g.cls[c as usize], &g.ctors[c as usize][j as usize]);
    let (fvs, res) = tele::open(cx, &x.ty_d, x.n_f, d).expect("the fields open");
    let (ws, rest) = tele::pi_doms_with(cx, &fvs, &x.ty_n).expect("the datum's domains");
    let ihs = minor_ihs(cx, c, j, d, &fvs, &ws);
    let (rh, rargs) = main::spine(cx, &res);
    let rarg_ids = ids(cx, &expr::get_app_args(&res));
    let ridx = tele::drop_l(cx, &rarg_ids, m.n_pc);
    let (ds_ids, fv_ids) = (ids(cx, &m.ds), ids(cx, &fvs));
    let cargs = main::concat(cx, &ds_ids, &fv_ids);
    let chead_e = expr::cnst(x.cv.name, m.lvls.clone());
    let chead = cx.e(&chead_e);
    let capp = main::apps(cx, chead, &[ds_ids, fv_ids.clone()].concat());
    let margs_ids = [rarg_ids[m.n_pc as usize..].to_vec(), vec![capp]].concat();
    let margs = cx.ea(&margs_ids);
    let (mv, mot) = mot_var(cx, c);
    let mvi = cx.e(&mv);
    let concl = main::apps(cx, mvi, &margs_ids);
    let (fdoms, fdom_ids) = fvtype(cx, &fvs);
    let ih_ids = ids(cx, &ihs);
    let doms = main::concat(cx, &fdom_ids, &ih_ids);
    let mut concl_args: Vec<Expr> = expr::get_app_args(&res)
        .into_iter()
        .skip(m.n_pc as usize)
        .collect();
    let ctor_args = [m.ds.clone(), fvs.clone()].concat();
    concl_args.push(expr::mk_app_n(chead_e, &ctor_args));
    let concl_e = expr::mk_app_n(mv, &concl_args);
    assert_eq!(cx.e(&concl_e), concl);
    let out = shift::close(cx, false, &[fdoms, ihs].concat(), d, &concl_e);
    assert_eq!(
        Some(&out),
        g.minor_ty(c, x, d).as_ref(),
        "minorTy {c} {j} {d}"
    );
    let mut fields = vec![("c", c), ("j", j), ("d", d), ("member", member(m))];
    fields.extend(cls(cx, c));
    fields.extend(gen_ctor(cx, c, j));
    fields.extend([
        ("fvs", cx.ea(&fv_ids)),
        ("res", cx.e(&res)),
        ("ws", cx.es(&ws)),
        ("rest", cx.e(&rest)),
        ("acc", cx.ea(&ih_ids)),
        ("rh", rh),
        ("rargs", rargs),
        ("ridx", ridx),
        ("cargs", cargs),
        ("chead", chead),
        ("capp", capp),
        ("margs", margs),
        ("concl", concl),
        ("fdoms", cx.ea(&fdom_ids)),
        ("doms", doms),
        ("out", cx.e(&out)),
    ]);
    fields.extend(hdr(cx));
    fields.extend(mot);
    fields.extend(nils(cx));
    cx.keyed("np-generator-minorty", &fields);
    out
}

/// `NpMinorIhs(K, c, j, d, fvs, ws, i, acc)` for every field `i ≤ nF`: `minorTy`'s IHs of the
/// recursive fields `< i` (`GenRec.lean:147–156`), from `i = 0`. Returns the IHs.
fn minor_ihs(cx: &mut Cx, c: Nat, j: Nat, d: Nat, fvs: &[Expr], ws: &[Expr]) -> Vec<Expr> {
    let x = &g(cx).ctors[c as usize][j as usize];
    let (fv_ids, w_ids) = (ids(cx, fvs), ids(cx, ws));
    let key = [
        ("c", c),
        ("j", j),
        ("d", d),
        ("fvs", cx.ea(&fv_ids)),
        ("ws", cx.ea(&w_ids)),
    ];
    let nil = cx.ea(&[]);
    cx.keyed(
        "np-generator-minorihs-nil",
        &[&key[..], &[("acc", nil)]].concat(),
    );
    let (mut acc, mut acc_ids): (Vec<Expr>, Vec<Id>) = (vec![], vec![]);
    for i in 0..x.n_f {
        let acc_id = cx.ea(&acc_ids);
        let mut fields = [&key[..], &[("i", i), ("acc", acc_id)]].concat();
        let (t, tele) = match x.kinds.get(i as usize) {
            None | Some(ClassField::Ordinary) => {
                fields.extend([("kt", 0), ("ktele", 0)]);
                cx.keyed("np-generator-minorihs-ord", &fields);
                continue;
            }
            Some(ClassField::Recursive(t, tele)) => (*t, *tele),
        };
        let e = add(add(d, x.n_f), len(acc.len()));
        let w = main::get(cx, &w_ids, i as usize);
        let f = main::get(cx, &fv_ids, i as usize);
        let (xs, idx) = ih_parts(cx, t, tele, &ws[i as usize], e);
        let (xdoms, _) = fvtype(cx, &xs);
        let xs_ids = ids(cx, &xs);
        let fx = main::apps(cx, f, &xs_ids);
        let idx_ids = ids(cx, &idx);
        let margs_ids = [idx_ids.clone(), vec![fx]].concat();
        let (mv, mot) = mot_var(cx, t);
        let mvi = cx.e(&mv);
        let body = main::apps(cx, mvi, &margs_ids);
        let mut args = idx.clone();
        args.push(expr::mk_app_n(fvs[i as usize].clone(), &xs));
        let body_e = expr::mk_app_n(mv, &args);
        assert_eq!(cx.e(&body_e), body);
        let ih = shift::close(cx, false, &xdoms, e, &body_e);
        let ih_id = cx.e(&ih);
        acc.push(ih);
        acc_ids.push(ih_id);
        fields.extend([("t", t), ("tele", tele)]);
        fields.extend(gen_ctor(cx, c, j));
        fields.extend([
            ("w", w),
            ("f", f),
            ("xs", cx.ea(&xs_ids)),
            ("idx", cx.ea(&idx_ids)),
            ("xdoms", cx.es(&xdoms)),
            ("fx", fx),
            ("margs", cx.ea(&margs_ids)),
            ("body", body),
            ("ih", ih_id),
            ("acc2", cx.ea(&acc_ids)),
        ]);
        fields.extend(nils(cx));
        fields.extend(hdr(cx));
        fields.extend(mot);
        cx.keyed("np-generator-minorihs-rec", &fields);
    }
    acc
}

// `ClassGen.prefixBinders` (`GenRec.lean:162–172`) and the prefix.

/// `NpPreFind(K, c, C, 0, x)`: `(g.ctors.getD c []).find? (·.cv.name == C)` is entry `x`, one row
/// per entry `≤ x`. Returns `x`.
pub fn pre_find(cx: &mut Cx, c: Nat, ctor: Name) -> Nat {
    let xs = &g(cx).ctors[c as usize];
    let x = len(xs
        .iter()
        .position(|x| x.cv.name == ctor)
        .expect("a constructor of that name"));
    let slot = cx.slot(ctor);
    for j in (0..=x).rev() {
        let entry = gen_ctor(cx, c, j);
        let mut fields = vec![("c", c), ("ctor", slot), ("j", j)];
        fields.extend(entry[1..].iter().copied());
        if j == x {
            cx.keyed("np-generator-prefind-hit", &fields);
        } else {
            fields.extend([entry[0], ("x", x)]);
            cx.keyed("np-generator-prefind-miss", &fields);
        }
    }
    x
}

/// `NpPreOk(K, s)`: `sb[s]` is `slotBs`' entry `s`, `sb = pre.drop nP`.
pub fn pre_ok(cx: &mut Cx, s: Nat) {
    let n_p = g(cx).n_p;
    let (pre, pre_ids, pvars, _) = gen_hdr(cx);
    let sb = tele::drop_l(cx, &pre_ids, n_p);
    let sb_ids = &pre_ids[n_p as usize..];
    let (motive, cls, sctor, entry) = slot_entry(cx, s);
    let mut fields = vec![
        ("pre", pre),
        ("pvars", pvars),
        ("s", s),
        ("cls", cls),
        ("sctor", sctor),
        ("sb", sb),
    ];
    fields.extend(entry);
    fields.extend(hdr(cx));
    let d = add(n_p, s);
    let (rule, out) = if motive == 1 {
        // `| .motive _ => g.motiveTy ((List.range s).countP isMotive) d`
        let (mp, ids) = mot_pos(cx, s);
        fields.push(("mp", mp));
        ("np-generator-pre-motive", motive_ty(cx, len(ids.len()), d))
    } else {
        // `| .minor c C _ => (g.ctors.getD c []).find? (·.cv.name == C) >>= (g.minorTy c · d)`
        let ClassSlot::Minor(c, ctor, _) = &g(cx).slots[s as usize] else {
            unreachable!()
        };
        let x = pre_find(cx, *c, *ctor);
        fields.push(("x", x));
        ("np-generator-pre-minor", minor_ty(cx, *c, x, d))
    };
    let out = cx.e(&out);
    assert_eq!(out, sb_ids[s as usize], "slot binder {s}");
    main::get(cx, sb_ids, s as usize);
    fields.push(("out", out));
    cx.keyed(rule, &fields);
}

/// `NpPreAll(K, nSlots)`: `NpPreOk` for every slot, from `i = 0`.
pub fn pre_all(cx: &mut Cx) {
    cx.keyed("np-generator-preall-nil", &[]);
    for i in 0..len(g(cx).slots.len()) {
        pre_ok(cx, i);
        cx.keyed("np-generator-preall-step", &[("i", i)]);
    }
}

// `classGenRecTy`, `classRecOf`, `classGenRule` (`GenRec.lean:177–208`, `:539–541`).

/// `NpGenRecTy(K, c, t)`: `classGenRecTy g c = some t`.
pub fn gen_rec_ty(cx: &mut Cx, c: Nat) -> Expr {
    let g = g(cx);
    let (pre, pre_ids, pvars, _) = gen_hdr(cx);
    let r_p = len(pre_ids.len());
    let (ifs, maj) = major(cx, c, r_p);
    let t = expr::fvar(add(r_p, len(ifs.len())), maj.clone());
    let (idoms, idom_ids) = fvtype(cx, &ifs);
    let pdoms = main::concat(cx, &pre_ids, &idom_ids);
    let maj_id = cx.e(&maj);
    let doms = cx.ea(&[pre_ids.clone(), idom_ids.clone(), vec![maj_id]].concat());
    let (if_ids, t_id) = (ids(cx, &ifs), cx.e(&t));
    let margs_ids = [if_ids, vec![t_id]].concat();
    let (mv, mot) = mot_var(cx, c);
    let mvi = cx.e(&mv);
    let body = main::apps(cx, mvi, &margs_ids);
    let mut args = ifs.clone();
    args.push(t);
    let body_e = expr::mk_app_n(mv, &args);
    assert_eq!(cx.e(&body_e), body);
    let doms_e = [g.pre.clone(), idoms, vec![maj]].concat();
    let out = shift::close(cx, false, &doms_e, 0, &body_e);
    assert_eq!(
        Some(&out),
        cg::class_gen_rec_ty(g, c).as_ref(),
        "classGenRecTy {c}"
    );
    if cx.first("NpGenRecTy", &[c]) {
        let mut fields = vec![
            ("c", c),
            ("pre", pre),
            ("pvars", pvars),
            ("ifs", cx.es(&ifs)),
            ("maj", maj_id),
            ("t", t_id),
            ("idoms", cx.ea(&idom_ids)),
            ("pdoms", pdoms),
            ("doms", doms),
            ("margs", cx.ea(&margs_ids)),
            ("body", body),
            ("out", cx.e(&out)),
        ];
        fields.extend(nils(cx));
        fields.extend(hdr(cx));
        fields.extend(mot);
        cx.keyed("np-generator-rectype", &fields);
    }
    out
}

/// The recursor entry `NpRecE(K, r, slot, nIdx, tgt, nRules, type, cls, gty)` (family `header`):
/// its fields but `cls`.
fn rec_e(cx: &mut Cx, r: usize) -> Fields {
    let x = cx.x;
    let sh = sh(cx);
    let rec = &sh.recs[r];
    let k = len(sh.members.len());
    vec![
        ("slot", cx.slot(rec.cv_r.name)),
        ("n_idx", x.p.recursors()[r].num_indices),
        ("tgt", if len(r) < k { len(r) } else { k }),
        ("n_rules", len(rec.rules.len())),
        ("rty", cx.e_in(&rec.cv_r.ty, &rec.cv_r.level_params)),
        ("gty", cx.e(&x.w.gtys[r])),
    ]
}

/// `NpRecOf(K, t, name)`: `classRecOf rd cvGs t = some name`, the first recursor at class `t`
/// (`recofscan` over the recursors before it, then `recof`).
pub fn rec_of(cx: &mut Cx, t: Nat) -> Name {
    let x = cx.x;
    let sh = sh(cx);
    let rec_cls = &x.w.read.rec_cls;
    let cvs = vlean_conleche::layout::generated_consts(&sh.recs, &x.w.gtys);
    let expected = cg::class_rec_of(rec_cls, &cvs, t).expect("a recursor of the class");
    cx.keyed("np-generator-recofscan-nil", &[("t", t)]);
    for (r, &cls) in rec_cls.iter().enumerate() {
        let mut fields = vec![("t", t), ("r", len(r))];
        fields.extend(rec_e(cx, r));
        if cls == t {
            // `find?`'s true arm
            cx.keyed("np-generator-recof", &fields);
            assert_eq!(sh.recs[r].cv_r.name, expected);
            return expected;
        }
        fields.push(("cls", cls));
        cx.keyed("np-generator-recofscan-miss", &fields);
    }
    unreachable!("no recursor at class {t}")
}

/// `NpGenRule(K, c, j, rlvls, out)`: `classGenRule g recOf rlvls c x = some out` for the
/// generator entry `x = j`.
pub fn gen_rule(cx: &mut Cx, c: Nat, j: Nat, rlvls: &[Level]) -> Expr {
    let (x, g) = (cx.x, g(cx));
    let gc = &g.ctors[c as usize][j as usize];
    let (pre, pre_ids, pvars, pvar_ids) = gen_hdr(cx);
    let r_p = len(pre_ids.len());
    // `rd.slots.findIdx? (·.isMinorOf c x.cv.name)`: the scan before the slot has no hit
    let rs = len(g
        .slots
        .iter()
        .position(|sl| matches!(sl, ClassSlot::Minor(c2, k, _) if *c2 == c && *k == gc.cv.name))
        .expect("the minor slot of a generated constructor"));
    minor_scan(cx, c, gc.cv.name);
    let (_, _, _, entry) = slot_entry(cx, rs);
    let (fvs, obody) = tele::open(cx, &gc.ty_d, gc.n_f, r_p).expect("the fields open");
    let (ws, rest) = tele::pi_doms_with(cx, &fvs, &gc.ty_n).expect("the datum's domains");
    let rl = cx.ls(rlvls);
    let ihs = rule_ihs(
        cx,
        (c, j),
        (rl, rlvls),
        (&fvs, &ws),
        (pvars, &pvar_ids, pre),
    );
    let (fdoms, fdom_ids) = fvtype(cx, &fvs);
    let doms = main::concat(cx, &pre_ids, &fdom_ids);
    let sv = g.slot_var(rs);
    let z = cx.l(&Level::Zero);
    let sz = cx.sort(z);
    let svi = cx.e(&sv);
    let (fv_ids, ih_ids) = (ids(cx, &fvs), ids(cx, &ihs));
    let args = main::concat(cx, &fv_ids, &ih_ids);
    let body = main::apps(cx, svi, &[fv_ids.clone(), ih_ids.clone()].concat());
    let body_e = expr::mk_app_n(sv, &[fvs.clone(), ihs].concat());
    assert_eq!(cx.e(&body_e), body);
    let out = shift::close(cx, true, &[g.pre.clone(), fdoms].concat(), 0, &body_e);
    let cvs = vlean_conleche::layout::generated_consts(&sh(cx).recs, &x.w.gtys);
    let rec_of = |t| cg::class_rec_of(&x.w.read.rec_cls, &cvs, t);
    assert_eq!(
        Some(&out),
        cg::class_gen_rule(g, &rec_of, rlvls, c, gc).as_ref(),
        "classGenRule {c} {j}"
    );
    let mut fields = vec![("c", c), ("j", j), ("rlvls", rl)];
    fields.extend(gen_ctor(cx, c, j));
    fields.extend([("pre", pre), ("pvars", pvars), ("rs", rs)]);
    fields.extend(entry);
    fields.extend([
        ("fvs", cx.ea(&fv_ids)),
        ("obody", cx.e(&obody)),
        ("ws", cx.es(&ws)),
        ("rest", cx.e(&rest)),
        ("acc", cx.ea(&ih_ids)),
        ("fdoms", cx.ea(&fdom_ids)),
        ("doms", doms),
        ("sv", svi),
        ("sz", sz),
        ("z", z),
        ("args", args),
        ("body", body),
        ("out", cx.e(&out)),
    ]);
    fields.extend(nils(cx));
    fields.extend(hdr(cx));
    cx.keyed("np-generator-rule", &fields);
    out
}

/// `NpRuleIhs(K, c, j, rlvls, fvs, ws, pvars, i, acc)` for every field `i ≤ nF`: `classGenRule`'s
/// IHs of the recursive fields `< i` (`GenRec.lean:199–207`), from `i = 0`. Returns the IHs.
fn rule_ihs(
    cx: &mut Cx,
    (c, j): (Nat, Nat),
    (rl, rlvls): (Id, &[Level]),
    (fvs, ws): (&[Expr], &[Expr]),
    (pvars, pvar_ids, pre): (Id, &[Id], Id),
) -> Vec<Expr> {
    let g = g(cx);
    let x = &g.ctors[c as usize][j as usize];
    let r_p = len(g.pre.len());
    let (fv_ids, w_ids) = (ids(cx, fvs), ids(cx, ws));
    let key = [
        ("c", c),
        ("j", j),
        ("rlvls", rl),
        ("fvs", cx.ea(&fv_ids)),
        ("ws", cx.ea(&w_ids)),
        ("pvars", pvars),
    ];
    let nil = cx.ea(&[]);
    cx.keyed(
        "np-generator-ruleihs-nil",
        &[&key[..], &[("acc", nil)]].concat(),
    );
    let e = add(r_p, x.n_f);
    let (mut acc, mut acc_ids): (Vec<Expr>, Vec<Id>) = (vec![], vec![]);
    for i in 0..x.n_f {
        let acc_id = cx.ea(&acc_ids);
        let mut fields = [&key[..], &[("i", i), ("acc", acc_id)]].concat();
        let (t, tele) = match x.kinds.get(i as usize) {
            None | Some(ClassField::Ordinary) => {
                fields.extend([("kt", 0), ("ktele", 0)]);
                cx.keyed("np-generator-ruleihs-ord", &fields);
                continue;
            }
            Some(ClassField::Recursive(t, tele)) => (*t, *tele),
        };
        let f = main::get(cx, &fv_ids, i as usize);
        let w = main::get(cx, &w_ids, i as usize);
        let (xs, idx) = ih_parts(cx, t, tele, &ws[i as usize], e);
        let r = rec_of(cx, t);
        let rslot = cx.slot(r);
        let (xdoms, _) = fvtype(cx, &xs);
        let (xs_ids, idx_ids) = (ids(cx, &xs), ids(cx, &idx));
        let fx = main::apps(cx, f, &xs_ids);
        let pargs = main::concat(cx, pvar_ids, &idx_ids);
        let carg_ids = [pvar_ids.to_vec(), idx_ids.clone(), vec![fx]].concat();
        let head_e = expr::cnst(r, rlvls.to_vec());
        let head = cx.e(&head_e);
        let body = main::apps(cx, head, &carg_ids);
        let pvars_e: Vec<Expr> = (0..r_p)
            .map(|i| match i < g.n_p {
                true => g.params[i as usize].clone(),
                false => g.slot_var(i - g.n_p),
            })
            .collect();
        let mut args = [pvars_e, idx].concat();
        args.push(expr::mk_app_n(fvs[i as usize].clone(), &xs));
        let body_e = expr::mk_app_n(head_e, &args);
        assert_eq!(cx.e(&body_e), body);
        let ih = shift::close(cx, true, &xdoms, e, &body_e);
        let ih_id = cx.e(&ih);
        acc.push(ih);
        acc_ids.push(ih_id);
        fields.extend([("t", t), ("tele", tele)]);
        fields.extend(gen_ctor(cx, c, j));
        fields.extend([
            ("pre", pre),
            ("hpvars", pvars),
            ("w", w),
            ("f", f),
            ("xs", cx.ea(&xs_ids)),
            ("idx", cx.ea(&idx_ids)),
            ("rslot", rslot),
            ("xdoms", cx.es(&xdoms)),
            ("fx", fx),
            ("pargs", pargs),
            ("cargs", cx.ea(&carg_ids)),
            ("head", head),
            ("body", body),
            ("ih", ih_id),
            ("acc2", cx.ea(&acc_ids)),
        ]);
        fields.extend(nils(cx));
        cx.keyed("np-generator-ruleihs-rec", &fields);
    }
    acc
}

// The generation loop and the whole-block fact (`NestedPublicRelaxedCertificate.lean`, C28,
// C31–C34).

/// `NpGenStep(K, 0)`: every class's former type and constructors, a suffix chain from `nCls`.
pub fn gen_step(cx: &mut Cx) {
    let h = hdr(cx);
    cx.keyed("np-generator-genstep-nil", &h);
    for c in (0..len(g(cx).cls.len())).rev() {
        former_ty(cx, c);
        ctor_gen_all(cx, c);
        cx.keyed("np-generator-genstep-step", &[("c", c)]);
    }
}

/// `NpGen(K)`: the generator input is `pubGenWithData` of the witness, its prefix `params.map
/// binder ++ slotBs`.
pub fn gen(cx: &mut Cx) {
    if !cx.first("NpGen", &[]) {
        return;
    }
    let g = g(cx);
    gen_step(cx);
    pre_all(cx);
    classes_done(cx);
    let (pre, pre_ids, pvars, _) = gen_hdr(cx);
    let sb = tele::drop_l(cx, &pre_ids, g.n_p);
    let (pmap, pmap_ids) = fvtype(cx, &g.params);
    assert_eq!(pmap.len(), g.n_p as usize);
    let all = main::concat(cx, &pmap_ids, &pre_ids[g.n_p as usize..]);
    assert_eq!(all, pre, "the prefix is `params.map binder ++ slotBs`");
    let mut fields = vec![
        ("pre", pre),
        ("pvars", pvars),
        ("pmap", cx.ea(&pmap_ids)),
        ("sb", sb),
    ];
    fields.extend(nils(cx));
    fields.extend(hdr_a(cx));
    fields.extend(hdr(cx));
    cx.keyed("np-generator-gen", &fields);
}
