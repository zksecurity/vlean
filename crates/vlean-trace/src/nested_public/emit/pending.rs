//! Facts of families that do not emit yet (`header`, `view`, `walk`, `occur`), which the
//! `classes`, `recursor`, `iota` and `tables` rows read: each function computes the fact from the
//! witness or the con-leche mirror and states it with [`Cx::assume`], as the stubs of the owning
//! family's module do. When that family emits, its own function replaces the one here.

use vlean_conleche::classes::ClassSlot;
use vlean_conleche::env::ConstantInfo;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::layout::shape;
use vlean_conleche::level::Level;
use vlean_conleche::positivity::{self, env_find};
use vlean_conleche::{len, Name, Nat};

use super::cx::Cx;
use super::sink::Id;

/// `NpHdrA(K, params, holes, tHoles, phs, chs, idLv, shLv, recLv, elim, names, recs,
/// memberApps)` (header, N2 §1.6): the 12 fields after `K`.
pub fn hdra(cx: &mut Cx) -> [Id; 12] {
    let x = cx.x;
    let b = &x.p.original;
    let sh = shape(&x.p, &x.w.sort);
    let (n_p, nu, large) = (b.num_params, b.num_universes, cx.large());
    let params = cx.es(&x.w.params);
    let holes = cx.es(&x.w.holes);
    let t_holes: Vec<Expr> = sh
        .members
        .iter()
        .enumerate()
        .map(|(t, m)| expr::fvar(n_p + len(t), m.cv_t.ty.clone()))
        .collect();
    let t_holes = cx.es(&t_holes);
    let sort0 = expr::sort(Level::Zero);
    let phs: Vec<Expr> = (0..n_p).map(|i| expr::fvar(i, sort0.clone())).collect();
    let phs = cx.es(&phs);
    let chs: Vec<Expr> = (0..sh.k())
        .map(|t| expr::fvar(n_p + t, sort0.clone()))
        .collect();
    let chs = cx.es(&chs);
    let id_lv: Vec<Id> = (0..nu).map(|i| cx.param(i)).collect();
    let sh_lv: Vec<Id> = (0..nu).map(|i| cx.param(i + large)).collect();
    let rec_lv: Vec<Id> = (0..nu + large).map(|i| cx.param(i)).collect();
    let elim = if large == 1 {
        cx.param(0)
    } else {
        cx.level_node(vlean_cert::LevelNode::Zero)
    };
    let nil = cx.la(&[]);
    let recs: Vec<Id> =
        x.p.recursors()
            .iter()
            .map(|r| {
                let slot = cx.slot(r.constant.index);
                cx.cnst(slot, nil)
            })
            .collect();
    let sh_lv_id = cx.la(&sh_lv);
    let param_ids: Vec<Id> = x.w.params.iter().map(|p| cx.e(p)).collect();
    let member_apps: Vec<Id> = b
        .members
        .iter()
        .map(|m| {
            let slot = cx.slot(m.former.index);
            let mut e = cx.cnst(slot, sh_lv_id);
            for &p in &param_ids {
                e = cx.app(e, p);
            }
            e
        })
        .collect();
    let a = [
        params,
        holes,
        t_holes,
        phs,
        chs,
        cx.la(&id_lv),
        sh_lv_id,
        cx.la(&rec_lv),
        elim,
        cx.key[0],
        cx.ea(&recs),
        cx.ea(&member_apps),
    ];
    let mut values = cx.key.to_vec();
    values.extend_from_slice(&a);
    cx.assume("NpHdrA", &values);
    a
}

/// The fields of an `NpSlot` fact after `K, s`.
#[derive(Clone, Copy)]
pub struct Slot {
    pub motive: u64,
    pub ind: Id,
    pub lvls: Id,
    pub ds: Id,
    pub cls: u64,
    pub ctor: Id,
    pub n_ihs: u64,
}

/// `NpSlot(K, s, motive, ind, lvls, ds, cls, ctor, nIhs)` (header): `w.read.slots[s]`, a motive
/// with its class ordinal (`ctor = ind`, `nIhs = 0`) or a minor (`ind = ctor`, no `lvls`/`ds`).
pub fn slot(cx: &mut Cx, s: usize) -> Slot {
    let x = cx.x;
    let slots = &x.w.read.slots;
    let f = match &slots[s] {
        ClassSlot::Motive(k) => {
            let ind = cx.slot(k.ind);
            Slot {
                motive: 1,
                ind,
                lvls: cx.ls(&k.lvls),
                ds: cx.es(&k.ds),
                cls: len(slots[..s]
                    .iter()
                    .filter(|s| matches!(s, ClassSlot::Motive(_)))
                    .count()),
                ctor: ind,
                n_ihs: 0,
            }
        }
        ClassSlot::Minor(c, ctor, ihs) => {
            let ctor = cx.slot(*ctor);
            Slot {
                motive: 0,
                ind: ctor,
                lvls: cx.la(&[]),
                ds: cx.ea(&[]),
                cls: *c,
                ctor,
                n_ihs: len(ihs.len()),
            }
        }
    };
    let (k, s) = (cx.key, len(s));
    cx.assume(
        "NpSlot",
        &[
            k[0], k[1], s, f.motive, f.ind, f.lvls, f.ds, f.cls, f.ctor, f.n_ihs,
        ],
    );
    f
}

/// `NpIh(K, s, l, field, cls)` (header): IH `l` of minor slot `s`.
pub fn ih(cx: &mut Cx, s: usize, l: usize) -> (Nat, Nat) {
    let ClassSlot::Minor(_, _, ihs) = &cx.x.w.read.slots[s] else {
        panic!("slot {s} is no minor");
    };
    let (field, cls) = ihs[l];
    let k = cx.key;
    cx.assume("NpIh", &[k[0], k[1], len(s), len(l), field, cls]);
    (field, cls)
}

/// The fields of an `NpCls` fact after `K, c`.
#[derive(Clone, Copy)]
pub struct Cls {
    pub ind: Id,
    pub lvls: Id,
    pub ds: Id,
    pub n_pc: u64,
    pub n_idx: u64,
    pub member: u64,
    pub n_ctors: u64,
    pub former_ty: Id,
}

impl Cls {
    /// The row fields `ind`, `lvls`, `ds`, `n_pc`, `n_idx`, `n_ctors`, `former_ty` (and `member`
    /// when `member`), with `prefix`.
    pub fn fields(&self, prefix: &str, member: bool) -> Vec<(String, u64)> {
        let mut f = vec![
            ("ind", self.ind),
            ("lvls", self.lvls),
            ("ds", self.ds),
            ("n_pc", self.n_pc),
            ("n_idx", self.n_idx),
            ("n_ctors", self.n_ctors),
            ("former_ty", self.former_ty),
        ];
        if member {
            f.push(("member", self.member));
        }
        f.into_iter()
            .map(|(k, v)| (format!("{prefix}{k}"), v))
            .collect()
    }
}

/// `NpCls(K, c, ind, lvls, ds, nPc, nIdx, member, nCtors, formerTy)` (header): `w.classes[c]`
/// with `formerTy = w.gen.formerTys[c]`.
pub fn cls(cx: &mut Cx, c: usize) -> Cls {
    let x = cx.x;
    let m = &x.w.classes[c];
    let f = Cls {
        ind: cx.slot(m.ind),
        lvls: cx.ls(&m.lvls),
        ds: cx.es(&m.ds),
        n_pc: m.n_pc,
        n_idx: m.n_idx,
        member: m.member.map_or(0, |t| t + 1),
        n_ctors: len(m.ctors.len()),
        former_ty: cx.e(&x.w.gen.former_tys[c]),
    };
    let k = cx.key;
    cx.assume(
        "NpCls",
        &[
            k[0],
            k[1],
            len(c),
            f.ind,
            f.lvls,
            f.ds,
            f.n_pc,
            f.n_idx,
            f.member,
            f.n_ctors,
            f.former_ty,
        ],
    );
    f
}

/// `NpClsCtor(K, c, j, slot, nF)` (header): `w.classes[c].ctors[j]`.
pub fn cls_ctor(cx: &mut Cx, c: usize, j: usize) -> (Id, Nat) {
    let (cv, nf) = cx.x.w.classes[c].ctors[j].clone();
    let slot = cx.slot(cv.name);
    let k = cx.key;
    cx.assume("NpClsCtor", &[k[0], k[1], len(c), len(j), slot, nf]);
    (slot, nf)
}

/// `NpMem(K, t, slot, nIdx, nCtors, type, typeR)` (header): member `t`, `type` raw over
/// `formals nu` and `typeR` its A2 image.
pub fn mem(cx: &mut Cx, t: usize) -> [Id; 5] {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let m = &sh.members[t];
    let f = [
        cx.slot(m.cv_t.name),
        m.n_idx,
        len(m.ctors.len()),
        cx.e_in(&m.cv_t.ty, &m.cv_t.level_params),
        cx.e(&m.cv_t.ty),
    ];
    let k = cx.key;
    let mut values = vec![k[0], k[1], len(t)];
    values.extend_from_slice(&f);
    cx.assume("NpMem", &values);
    f
}

/// `NpCtorE(K, t, j, slot, nF, type, typeR)` (header): constructor `j` of member `t`.
pub fn ctor_e(cx: &mut Cx, t: usize, j: usize) -> [Id; 4] {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let (cv, nf) = &sh.members[t].ctors[j];
    let f = [
        cx.slot(cv.name),
        *nf,
        cx.e_in(&cv.ty, &cv.level_params),
        cx.e(&cv.ty),
    ];
    let k = cx.key;
    let mut values = vec![k[0], k[1], len(t), len(j)];
    values.extend_from_slice(&f);
    cx.assume("NpCtorE", &values);
    f
}

/// `NpRecE(K, r, slot, nIdx, tgt, nRules, type, cls, gty)` (header): recursor `r` of
/// `shape.recs`, with `recCls[r]` and `gtys[r]`.
pub fn rec_e(cx: &mut Cx, r: usize) -> [Id; 7] {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let f = [
        cx.slot(rc.cv_r.name),
        rc.m_i - rc.r_p,
        rc.tgt,
        len(rc.rules.len()),
        cx.e(&rc.cv_r.ty),
        x.w.read.rec_cls[r],
        cx.e(&x.w.gtys[r]),
    ];
    let k = cx.key;
    let mut values = vec![k[0], k[1], len(r)];
    values.extend_from_slice(&f);
    cx.assume("NpRecE", &values);
    f
}

/// The fields of an `NpViewInd` fact after `K, lvl, c`, with the entry's universe names.
pub struct ViewInd {
    pub arity: u64,
    pub ty: Id,
    pub nparams: u64,
    pub n_idx: u64,
    pub all: Id,
    pub ctors: Id,
    pub cv: vlean_conleche::env::ConstantVal,
}

/// `NpViewInd(K, lvl, c, arity, type, nparams, nIdx, all, ctors)` (view) for the inductive `c`
/// of the view at `lvl`.
pub fn view_ind(cx: &mut Cx, lvl: u64, c: Name) -> ViewInd {
    let Some(ConstantInfo::IndInfo(cv, caps)) = cx.view(lvl).find(c) else {
        panic!("the constant {c} is no inductive in view {lvl}");
    };
    let names = |cx: &mut Cx, ns: &[Name]| {
        let nil = cx.la(&[]);
        let ids: Vec<Id> = ns
            .iter()
            .map(|n| {
                let slot = cx.slot(*n);
                cx.cnst(slot, nil)
            })
            .collect();
        cx.ea(&ids)
    };
    let f = ViewInd {
        arity: len(cv.level_params.len()),
        ty: cx.e_in(&cv.ty, &cv.level_params),
        nparams: caps.nparams,
        n_idx: caps.n_idx,
        all: names(cx, &caps.all),
        ctors: names(cx, &caps.ctors),
        cv: cv.clone(),
    };
    let (k, slot) = (cx.key, cx.slot(c));
    cx.assume(
        "NpViewInd",
        &[
            k[0], k[1], lvl, slot, f.arity, f.ty, f.nparams, f.n_idx, f.all, f.ctors,
        ],
    );
    f
}

/// `NpViewNot(K, c, tag)` (view): `c` has no source record of kind `tag` (0 ind, 2 ctor, 3 defn).
pub fn view_not(cx: &mut Cx, c: Name, tag: u64) {
    let kind = match cx.view(0).find(c) {
        Some(ConstantInfo::IndInfo(..)) => 0,
        Some(ConstantInfo::CtorInfo(..)) => 2,
        Some(ConstantInfo::DefnInfo(..)) => 3,
        _ => 4,
    };
    assert_ne!(kind, tag, "{c} has a source record of kind {tag}");
    let (k, slot) = (cx.key, cx.slot(c));
    cx.assume("NpViewNot", &[k[0], k[1], slot, tag]);
}

/// `NpContainerRes(K, container, nPc, cs)` (walk): `targetCtorsOf fe C = some (nPc, cs)` over the
/// source view, `cs` the constructors as `const(k, [])`.
pub fn container_res(cx: &mut Cx, container: Name) -> (Nat, Vec<Name>, Id) {
    let fe = cx.view(0).clone();
    let (n_pc, cs) = positivity::target_ctors_of(&fe, container)
        .unwrap_or_else(|| panic!("{container} is no container"));
    let names: Vec<Name> = cs.iter().map(|(cv, _)| cv.name).collect();
    let nil = cx.la(&[]);
    let ids: Vec<Id> = names
        .iter()
        .map(|n| {
            let slot = cx.slot(*n);
            cx.cnst(slot, nil)
        })
        .collect();
    let csi = cx.ea(&ids);
    let (k, slot) = (cx.key, cx.slot(container));
    cx.assume("NpContainerRes", &[k[0], k[1], slot, n_pc, csi]);
    (n_pc, names, csi)
}

/// `NpCtorEntry(K, container, k, ok, nPc, nF)` (walk): `nestCtorEntry C (find k)` over the
/// source view, at `some`.
pub fn ctor_entry(cx: &mut Cx, container: Name, k: Name) -> (Nat, Nat) {
    let find = env_find(cx.view(0));
    let ci = find(k).unwrap_or_else(|| panic!("{k} is not in the source view"));
    let (_, n_pc, n_f) = positivity::nest_ctor_entry(container, &ci)
        .unwrap_or_else(|| panic!("{k} is no constructor of {container}"));
    let (key, cs, ks) = (cx.key, cx.slot(container), cx.slot(k));
    cx.assume("NpCtorEntry", &[key[0], key[1], cs, ks, 1, n_pc, n_f]);
    (n_pc, n_f)
}

/// `NpScopeA(xs, d, j)` (occur): `(xs.drop j).all (fun x => x.bvarB == 0 && x.fvarB ≤ d)`.
pub fn scope_a(cx: &mut Cx, xs: &[Expr], d: Nat, j: Nat) {
    assert!(xs
        .iter()
        .skip(j as usize)
        .all(|x| expr::bvar_b(x) == 0 && expr::fvar_b(x) <= d));
    let xi = cx.es(xs);
    cx.assume("NpScopeA", &[xi, d, j]);
}

/// `NpOccAny(xs, names, lo, hi, j, bit)` (occur): `(xs.drop j).any (nestOcc names lo hi)`, with
/// `names` the block's members.
pub fn occ_any(cx: &mut Cx, xs: &[Expr], lo: Nat, hi: Nat, j: Nat) -> bool {
    let names: Vec<Name> =
        cx.x.p
            .original
            .members
            .iter()
            .map(|m| m.former.index)
            .collect();
    let bit = xs
        .iter()
        .skip(j as usize)
        .any(|x| expr::nest_occ(&names, lo, hi, x));
    let xi = cx.es(xs);
    let block = cx.key[0];
    cx.assume("NpOccAny", &[xi, block, lo, hi, j, u64::from(bit)]);
    bit
}

/// `NpRuleE(K, r, j, ctor, nf, rhs, gen)` (header): rule `j` of `shape.recs[r]` with the generated
/// right-hand side `gens[r][j]`.
pub fn rule_e(cx: &mut Cx, r: usize, j: usize) -> [Id; 4] {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rule = &sh.recs[r].rules[j];
    let f = [
        cx.slot(rule.ctor),
        rule.nfields,
        cx.e(&rule.rhs),
        cx.e(&x.w.gens[r][j]),
    ];
    let k = cx.key;
    let mut values = vec![k[0], k[1], len(r), len(j)];
    values.extend_from_slice(&f);
    cx.assume("NpRuleE", &values);
    f
}

/// `NpGenCtor(K, c, j, slot, nF, tyD, tyN, s)` (header): `w.gen.ctors[c][j]` with its minor slot
/// `s` (`classMinorSlot`).
pub fn gen_ctor(cx: &mut Cx, c: usize, j: usize) -> [Id; 5] {
    let x = cx.x;
    let g = &x.w.gen.ctors[c][j];
    let (s, _) = vlean_conleche::generator::class_minor_slot(&x.w.read, len(c), g.cv.name)
        .expect("a class constructor has one minor slot");
    let f = [cx.slot(g.cv.name), g.n_f, cx.e(&g.ty_d), cx.e(&g.ty_n), s];
    let k = cx.key;
    let mut values = vec![k[0], k[1], len(c), len(j)];
    values.extend_from_slice(&f);
    cx.assume("NpGenCtor", &values);
    f
}

/// `NpGenRecTy(K, c, t)` (generator): `classGenRecTy w.gen c = some t`, by the mirror.
pub fn gen_rec_ty(cx: &mut Cx, c: usize) -> Expr {
    let t =
        vlean_conleche::generator::class_gen_rec_ty(&cx.x.w.gen, len(c)).expect("classGenRecTy");
    let (k, ti) = (cx.key, cx.e(&t));
    cx.assume("NpGenRecTy", &[k[0], k[1], len(c), ti]);
    t
}

/// `NpGenRule(K, c, j, rlvls, out)` (generator): `classGenRule w.gen (classRecOf …) rlvls c
/// w.gen.ctors[c][j] = some out`, by the mirror, `rlvls` the recursor formals as parameters.
pub fn gen_rule(cx: &mut Cx, c: usize, j: usize) -> Expr {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let cvs = vlean_conleche::layout::generated_consts(&sh.recs, &x.w.gtys);
    let rec_of = |t: Nat| vlean_conleche::generator::class_rec_of(&x.w.read.rec_cls, &cvs, t);
    let rlvls: Vec<Level> = cx.a2().iter().map(|n| Level::Param(*n)).collect();
    let g = &x.w.gen;
    let out = vlean_conleche::generator::class_gen_rule(g, &rec_of, &rlvls, len(c), &g.ctors[c][j])
        .expect("classGenRule");
    let (k, rl, oi) = (cx.key, cx.ls(&rlvls), cx.e(&out));
    cx.assume("NpGenRule", &[k[0], k[1], len(c), len(j), rl, oi]);
    out
}

/// `NpNoFv(e)` (occur): `hasFvar e = false` (judged term `e`).
pub fn no_fv(cx: &mut Cx, e: &Expr) {
    assert!(!expr::has_fvar(e), "hasFvar");
    let ei = cx.e(e);
    cx.assume("NpNoFv", &[ei]);
}

/// `NpFCtor(K, k, arity, type, np, nf)` (view): `F k = ctorInfo cvj np nf _` in the pushDelta
/// view (the block's and the source's constructors), `type` raw. Returns `cvj` and `np`.
pub fn fctor(cx: &mut Cx, k: Name) -> (vlean_conleche::env::ConstantVal, Nat) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let env = x.src.environment();
    let pushed = vlean_conleche::install::push_delta(
        &env,
        &vlean_conleche::install::block_constants(&sh),
        &x.w.tables,
    );
    let Some(ConstantInfo::CtorInfo(cv, np, nf, _)) = pushed.find(k) else {
        panic!("{k} is no constructor of the pushDelta view");
    };
    let (key, slot, ty) = (cx.key, cx.slot(k), cx.e_in(&cv.ty, &cv.level_params));
    let arity = len(cv.level_params.len());
    cx.assume("NpFCtor", &[key[0], key[1], slot, arity, ty, np, nf]);
    (cv, np)
}

/// `NpAnnRole(K, c, arity)` (view): `annotations c = some arity`.
pub fn ann_role(cx: &mut Cx, c: Name, arity: Nat) {
    let (k, slot) = (cx.key, cx.slot(c));
    cx.assume("NpAnnRole", &[k[0], k[1], slot, arity]);
}

/// `NpTbl(K, tb, member, ctor, nFields)` (header): table `tb` of `w.tables`, its member's index.
pub fn tbl(cx: &mut Cx, tb: usize) -> [Id; 3] {
    let x = cx.x;
    let t = &x.w.tables[tb];
    let member =
        x.p.original
            .members
            .iter()
            .position(|m| m.former.index == t.struct_name)
            .expect("a table's structure is a member");
    let f = [len(member), cx.slot(t.ctor), t.num_fields];
    let k = cx.key;
    cx.assume("NpTbl", &[k[0], k[1], len(tb), f[0], f[1], f[2]]);
    f
}

/// `NpTblBody(K, tb, i, body)` (header): body `i` of table `tb`.
pub fn tbl_body(cx: &mut Cx, tb: usize, i: usize) -> Id {
    let body = cx.x.w.tables[tb].bodies[i].clone();
    let (k, b) = (cx.key, cx.e(&body));
    cx.assume("NpTblBody", &[k[0], k[1], len(tb), len(i), b]);
    b
}
