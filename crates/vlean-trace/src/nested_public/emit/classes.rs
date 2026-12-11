//! The `classes` rows (`docs/nested-public/classes.json`, N2 §1.13): con-leche's class reader
//! (`Kernel/Inductives/ClassRead.lean`), `classNPcOf` (`GenRec.lean`) and the class checks
//! C20–C24 of the relaxed certificate (`NestedPublicRelaxedCertificate.lean:221–236`).
//!
//! Each function emits one row per case of the function or premise it ports, recursing as the
//! source recurses, and returns the call's result; the results of the class reader's functions are
//! the mirror's (`vlean_conleche::classes`), checked call by call.

use vlean_conleche::cert::PinsAt;
use vlean_conleche::classes::{self as cl, ClassSlot};
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::layout::shape;
use vlean_conleche::{len, Name, Nat};

use super::cx::Cx;
use super::fields::{self, Row};
use super::pending::{self, Cls};
use super::sink::Id;
use super::{apps, infer, level, main, shift, tele};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments: the class checks C20–C24.
pub fn roots(cx: &mut Cx) {
    classes(cx);
}

/// `nP`.
fn n_p(cx: &Cx) -> Nat {
    cx.x.p.original.num_params
}

/// The block's member constants `const(I, [])`.
fn block(cx: &Cx) -> Vec<Expr> {
    cx.x.p
        .original
        .members
        .iter()
        .map(|m| expr::cnst(m.former.index, vec![]))
        .collect()
}

/// The ids of judged terms.
fn ids(cx: &mut Cx, xs: &[Expr]) -> Vec<Id> {
    xs.iter().map(|x| cx.e(x)).collect()
}

/// The bvar-coded natural list `[bvar n0, …]` (N2 §0): its entries' ids.
fn coded(cx: &mut Cx, ns: &[Nat]) -> Vec<Id> {
    ns.iter()
        .map(|&n| cx.node(vlean_cert::ExprNode::Bvar { index: n }))
        .collect()
}

/// `NpFindN(xs, v, j) = idx`: `findIdx? (· == v)` on the bvar-coded `xs` from `j`
/// (`List.findIdx?`), `idx = |xs|` for none.
pub fn find_n(cx: &mut Cx, xs: &[Nat], v: Nat, j: usize) -> Nat {
    let entries = coded(cx, xs);
    let xsi = cx.ea(&entries);
    let base = Row::new().n("xs", xsi).n("v", v).n("j", len(j));
    // `| [] => none`
    if j == xs.len() {
        base.row(cx, "np-classes-findn-miss-end");
        return len(j);
    }
    let x = main::get(cx, &entries, j);
    // `| a :: l => if p a then some 0 …`
    if xs[j] == v {
        base.n("x", x).row(cx, "np-classes-findn-hit");
        return len(j);
    }
    // `… else (findIdx? p l).map succ`
    let idx = find_n(cx, xs, v, j + 1);
    base.n("x", x)
        .n("idx", idx)
        .row(cx, "np-classes-findn-step");
    idx
}

/// `classOfMotiveVar nP motPos p` at `some`, by `find_n`: the class of the motive variable `p`.
fn class_of(cx: &mut Cx, mp: &[Nat], p: Nat) -> Option<Nat> {
    let np = n_p(cx);
    let res = if np <= p {
        let t = find_n(cx, mp, p - np, 0);
        (t < len(mp.len())).then_some(t)
    } else {
        None
    };
    assert_eq!(res, cl::class_of_motive_var(np, mp, p), "classOfMotiveVar");
    res
}

/// `NpMotPos(K, s, mp)`: the motive positions among the slots below `s`, in index order.
pub fn mot_pos(cx: &mut Cx, s: usize) -> Vec<Nat> {
    let mut mp: Vec<Nat> = vec![];
    let nil = cx.ea(&[]);
    // `List.range 0 = []`.
    Row::new().n("mp", nil).keyed(cx, "np-classes-motpos-nil");
    for i in 0..s {
        let f = pending::slot(cx, i);
        let entries = coded(cx, &mp);
        let mpi = cx.ea(&entries);
        let row = Row::new()
            .n("s", len(i))
            .n("mp", mpi)
            .n("ind", f.ind)
            .n("lvls", f.lvls)
            .n("ds", f.ds)
            .n("cls", f.cls)
            .n("ctor", f.ctor)
            .n("n_ihs", f.n_ihs);
        if f.motive == 1 {
            // `| some (.motive _) => true`
            mp.push(len(i));
            let entries = coded(cx, &mp);
            let mp2 = cx.ea(&entries);
            let x = entries[entries.len() - 1];
            row.n("mp2", mp2)
                .n("x", x)
                .keyed(cx, "np-classes-motpos-motive");
        } else {
            // `| _ => false`
            row.keyed(cx, "np-classes-motpos-minor");
        }
    }
    mp
}

/// `NpNPc(K, i, n)`: `classNPcOf p fe i` (`GenRec.lean:490–494`), `fe` the source view.
pub fn npc(cx: &mut Cx, i: Name) -> Nat {
    let block = block(cx);
    let slot = cx.slot(i);
    let row = Row::new().n("i", slot);
    let n = if apps::member(cx, i, &block) {
        // `if p.memberNames.contains I then p.nP`
        let h = fields::hdr(cx, "hdr_");
        row.all(h).keyed(cx, "np-classes-npc-member");
        n_p(cx)
    } else if let Some(vlean_conleche::env::ConstantInfo::IndInfo(..)) = cx.view(0).find(i) {
        // `| some (.indInfo _ caps) => caps.nparams`
        let v = pending::view_ind(cx, 0, i);
        row.n("arity", v.arity)
            .n("ty", v.ty)
            .n("nparams", v.nparams)
            .n("n_idx", v.n_idx)
            .n("all", v.all)
            .n("ctors", v.ctors)
            .keyed(cx, "np-classes-npc-ind");
        v.nparams
    } else {
        // `| _ => 0`
        pending::view_not(cx, i, 0);
        row.keyed(cx, "np-classes-npc-other-kind");
        0
    };
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let fe = cx.view(0).clone();
    assert_eq!(n, cl::class_n_pc_of(&sh, &fe, i), "classNPcOf");
    n
}

/// `NpCRIh(K, mp, d, fvs, q, s, l)`: the IHs of `classReadMinor`'s filterMap over the binders
/// `fvs` from `q` (`ClassRead.lean:92–104`), `l` read so far, for minor slot `s`. Returns the IHs.
#[allow(clippy::too_many_arguments)]
fn crih(
    cx: &mut Cx,
    mp: &[Nat],
    d: Nat,
    fvs: &[Expr],
    q: usize,
    s: usize,
    l: usize,
) -> Vec<(Nat, Nat)> {
    let entries = coded(cx, mp);
    let mpi = cx.ea(&entries);
    let fv_ids = ids(cx, fvs);
    let fvsi = cx.ea(&fv_ids);
    let base = Row::new()
        .n("mp", mpi)
        .n("d", d)
        .n("fvs", fvsi)
        .n("q", len(q))
        .n("s", len(s))
        .n("l", len(l));
    if q == fvs.len() {
        // `List.range fvs.length` is exhausted.
        let f = pending::slot(cx, s);
        assert_eq!(f.n_ihs, len(l), "the IHs of slot {s}");
        base.n("motive", f.motive)
            .n("ind", f.ind)
            .n("lvls", f.lvls)
            .n("ds", f.ds)
            .n("cls", f.cls)
            .n("ctor", f.ctor)
            .keyed(cx, "np-classes-crih-nil");
        return vec![];
    }
    // `(fvs.getD q default).fvarTypeD.piResult.getAppFn`
    let fv = main::get(cx, &fv_ids, q);
    let ty = expr::fvar_type_d(&fvs[q]);
    let (pds, res) = tele::pi_all(cx, &ty);
    let (h, args) = main::spine(cx, &res);
    let (tyi, pdsi, resi) = (cx.e(&ty), cx.es(&pds), cx.e(&res));
    let row = base
        .n("fv", fv)
        .n("ty", tyi)
        .n("pn", len(pds.len()))
        .n("pds", pdsi)
        .n("res", resi)
        .n("h", h)
        .n("args", args);
    let np = n_p(cx);
    let (rule, row, ih) = match expr::get_app_fn(&res) {
        // `| .fvar p' _ => match classOfMotiveVar nP motPos p' with`
        Expr::FVar(p, _) => {
            let hdr = fields::hdr(cx, "hdr_");
            let row = row.all(hdr);
            match class_of(cx, mp, *p) {
                // `| none => none`: `else none`
                None if *p < np => ("np-classes-crih-skip-motive-low", row, None),
                // `| none => none`: `findIdx?` misses
                None => ("np-classes-crih-skip-motive-miss", row, None),
                Some(t) => {
                    let row = row.n("t", t);
                    let res_args = expr::get_app_args(&res);
                    match res_args.last() {
                        // `| none => none`
                        None => ("np-classes-crih-skip-noargs", row, None),
                        Some(a) => {
                            let (h2, args2) = main::spine(cx, a);
                            let row = row.n("h2", h2).n("args2", args2);
                            match expr::get_app_fn(a) {
                                // `| .fvar f _ => if d ≤ f then some (f - d, t) else none`
                                Expr::FVar(f, _) if d <= *f => {
                                    ("np-classes-crih-hit", row, Some((*f - d, t)))
                                }
                                Expr::FVar(..) => ("np-classes-crih-skip-below", row, None),
                                // `| _ => none`
                                _ => ("np-classes-crih-skip-lasthead", row, None),
                            }
                        }
                    }
                }
            }
        }
        // `| _ => none`
        _ => ("np-classes-crih-skip-head", row, None),
    };
    let rest = crih(cx, mp, d, fvs, q + 1, s, l + usize::from(ih.is_some()));
    row.keyed(cx, rule);
    match ih {
        Some(x) => {
            assert_eq!(pending::ih(cx, s, l), x, "IH {l} of slot {s}");
            let mut out = vec![x];
            out.extend(rest);
            out
        }
        None => rest,
    }
}

/// `NpCRMinor(K, mp, d, dom, s)`: `classReadMinor nP motPos d dom = some slots[s]`
/// (`ClassRead.lean:83–106`).
fn crminor(cx: &mut Cx, mp: &[Nat], d: Nat, dom: &Expr, s: usize) -> ClassSlot {
    let np = n_p(cx);
    // `let n := dom.piBinders.1.length`
    let (pds, res) = tele::pi_all(cx, dom);
    let n = len(pds.len());
    // `let (fvs, concl) ← openPisAtFvars n dom d`
    let (fvs, concl) = tele::open(cx, dom, n, d).expect("classReadMinor opens its binders");
    // `let .fvar p _ := concl.getAppFn | none`
    let (h, args) = main::spine(cx, &concl);
    let Expr::FVar(p, _) = expr::get_app_fn(&concl) else {
        panic!("a minor's conclusion is headed by a motive");
    };
    // `let c ← classOfMotiveVar nP motPos p`
    let c = class_of(cx, mp, *p).expect("a minor's motive has a class");
    // `let .const C _ := (← concl.getAppArgs.getLast?).getAppFn | none`
    let last = expr::get_app_args(&concl)
        .last()
        .cloned()
        .expect("a minor's conclusion has a major");
    let (h2, args2) = main::spine(cx, &last);
    let Expr::Const(ctor, _) = expr::get_app_fn(&last) else {
        panic!("a minor's major is headed by a constructor");
    };
    let ihs = crih(cx, mp, d, &fvs, 0, s, 0);
    let f = pending::slot(cx, s);
    assert_eq!(
        (f.motive, f.cls, f.ctor),
        (0, c, cx.slot(*ctor)),
        "slot {s}"
    );
    let entries = coded(cx, mp);
    let mpi = cx.ea(&entries);
    let (domi, pdsi, resi, fvsi, concli) = (
        cx.e(dom),
        cx.es(&pds),
        cx.e(&res),
        cx.es(&fvs),
        cx.e(&concl),
    );
    let hdr = fields::hdr(cx, "hdr_");
    Row::new()
        .n("mp", mpi)
        .n("d", d)
        .n("dom", domi)
        .n("s", len(s))
        .n("n", n)
        .n("pds", pdsi)
        .n("res", resi)
        .n("fvs", fvsi)
        .n("concl", concli)
        .n("h", h)
        .n("args", args)
        .n("c", c)
        .n("h2", h2)
        .n("args2", args2)
        .n("ind", f.ind)
        .n("lvls", f.lvls)
        .n("ds", f.ds)
        .n("n_ihs", f.n_ihs)
        .all(hdr)
        .keyed(cx, "np-classes-crminor");
    let out = ClassSlot::Minor(c, *ctor, ihs);
    assert_eq!(
        Some(&out),
        cl::class_read_minor(np, mp, d, dom).as_ref(),
        "classReadMinor"
    );
    out
}

/// `NpCRSlots(K, n, mp, d, e, s)`: `classReadSlots nPc nP n motPos d e` reproduces the slots from
/// `s` (`ClassRead.lean:111–125`). Returns them.
fn crslots(cx: &mut Cx, n: Nat, mp: &[Nat], d: Nat, e: &Expr, s: usize) -> Vec<ClassSlot> {
    let np = n_p(cx);
    let entries = coded(cx, mp);
    let mpi = cx.ea(&entries);
    let ei = cx.e(e);
    let base = Row::new().n("mp", mpi).n("d", d).n("e", ei).n("s", len(s));
    // `| 0, _, _, _ => some []`
    if n == 0 {
        let hdr = fields::hdr(cx, "hdr_");
        base.all(hdr).keyed(cx, "np-classes-crslots-nil");
        return vec![];
    }
    // `| n + 1, motPos, d, .forallE dom body => do`
    let Expr::ForallE(dom, body) = e else {
        panic!("classReadSlots reads a ∀");
    };
    let (bs, res) = tele::pi_all(cx, dom);
    let fv = expr::fvar(d, (**dom).clone());
    let body2 = shift::inst1(cx, body, &fv, 0);
    let (domi, bodyi, bsi, resi, fvi, body2i) = (
        cx.e(dom),
        cx.e(body),
        cx.es(&bs),
        cx.e(&res),
        cx.e(&fv),
        cx.e(&body2),
    );
    let row = base
        .n("n", n)
        .n("dom", domi)
        .n("body", bodyi)
        .n("m", len(bs.len()))
        .n("bs", bsi)
        .n("res", resi)
        .n("fv", fvi)
        .n("body2", body2i);
    let (slot, mp2, rule, row) = match &res {
        // `| .sort _ => … pure (ClassSlot.motive ⟨I, us, mdom.getAppArgs.take (nPc I)⟩)`
        Expr::Sort(_) => {
            let mdom = bs.last().expect("a motive has a major binder");
            let (h, args) = main::spine(cx, mdom);
            let Expr::Const(ind, us) = expr::get_app_fn(mdom) else {
                panic!("a motive's major is headed by a constant");
            };
            let npc = npc(cx, *ind);
            let margs = expr::get_app_args(mdom);
            let arg_ids = ids(cx, &margs);
            let ds = tele::take(cx, &arg_ids, npc);
            let key = cl::ClassKey {
                ind: *ind,
                lvls: us.clone(),
                ds: margs[..margs.len().min(npc as usize)].to_vec(),
            };
            let f = pending::slot(cx, s);
            let us_id = cx.ls(us);
            assert_eq!(
                (f.motive, f.ind, f.lvls, f.ds, f.cls),
                (1, cx.slot(*ind), us_id, ds, len(mp.len())),
                "slot {s}"
            );
            // `let motPos' := … motPos ++ [d - np]`
            assert!(np <= d);
            let mut mp2 = mp.to_vec();
            mp2.push(d - np);
            let entries = coded(cx, &mp2);
            let mp2i = cx.ea(&entries);
            let x = entries[entries.len() - 1];
            let hdr = fields::hdr(cx, "hdr_");
            let row = row
                .n("h", h)
                .n("args", args)
                .n("npc", npc)
                .n("ds", ds)
                .n("ctor", f.ctor)
                .n("n_ihs", f.n_ihs)
                .n("mp2", mp2i)
                .n("x", x)
                .all(hdr);
            (
                ClassSlot::Motive(key),
                mp2,
                "np-classes-crslots-motive",
                row,
            )
        }
        // `| _ => classReadMinor np motPos d dom`
        _ => (
            crminor(cx, mp, d, dom, s),
            mp.to_vec(),
            "np-classes-crslots-minor",
            row,
        ),
    };
    // `let rest ← classReadSlots nPc np n motPos' (d + 1) (body.instantiate1 (.fvar d dom))`
    let rest = crslots(cx, n - 1, &mp2, d + 1, &body2, s + 1);
    row.keyed(cx, rule);
    let mut out = vec![slot];
    out.extend(rest);
    out
}

/// `NpCRRec(K, r)`: recursor `r`'s class `recCls[r]` (`ClassRead.lean:136–139`).
fn reccls(cx: &mut Cx, r: usize) {
    let np = n_p(cx);
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let rc = &sh.recs[r];
    let [rslot, r_n_idx, tgt, n_rules, ty, cls, gty] = pending::rec_e(cx, r);
    // `let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0`
    let (fvs, concl) = tele::open(cx, &rc.cv_r.ty, rc.m_i + 1, 0).expect("a recursor's major");
    // `let .fvar p _ := concl.getAppFn | none`
    let (head, args) = main::spine(cx, &concl);
    let Expr::FVar(p, _) = expr::get_app_fn(&concl) else {
        panic!("a recursor's conclusion is headed by its motive");
    };
    let n_slots = cx.x.w.read.slots.len();
    let mp = mot_pos(cx, n_slots);
    let c = class_of(cx, &mp, *p).expect("a recursor's motive has a class");
    assert_eq!(c, cls, "recCls[{r}]");
    assert!(np <= *p);
    let entries = coded(cx, &mp);
    let mpi = cx.ea(&entries);
    let (fvsi, concli) = (cx.es(&fvs), cx.e(&concl));
    let hdr = fields::hdr(cx, "hdr_");
    Row::new()
        .n("r", len(r))
        .n("rslot", rslot)
        .n("r_n_idx", r_n_idx)
        .n("tgt", tgt)
        .n("n_rules", n_rules)
        .n("ty", ty)
        .n("cls", cls)
        .n("gty", gty)
        .n("fvs", fvsi)
        .n("concl", concli)
        .n("head", head)
        .n("args", args)
        .n("mp", mpi)
        .all(hdr)
        .keyed(cx, "np-classes-reccls");
}

/// `NpCRRecAll(K, r)`: every recursor's class from `r` (`recs.mapM`, `List.mapM`).
fn crrec_all(cx: &mut Cx, r: usize) {
    let n_recs = cx.x.p.recursors().len();
    if r == n_recs {
        let hdr = fields::hdr(cx, "hdr_");
        Row::new().all(hdr).keyed(cx, "np-classes-crrecall-nil");
        return;
    }
    reccls(cx, r);
    crrec_all(cx, r + 1);
    Row::new()
        .n("r", len(r))
        .keyed(cx, "np-classes-crrecall-step");
}

/// `NpCRead(K)`: C20 `classRead nP (classNPcOf …) recs = some w.read` (`ClassRead.lean:129–143`).
pub fn cread(cx: &mut Cx) {
    let np = n_p(cx);
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let rc0 = &sh.recs[0];
    let [rslot, r_n_idx, tgt, n_rules, ty, cls, gty] = pending::rec_e(cx, 0);
    // `let (_, body) ← openPisAtFvars nP rc0.cvR.type 0`
    let (fvs, body) = tele::open(cx, &rc0.cv_r.ty, np, 0).expect("the recursor's parameters");
    let nil = cx.ea(&[]);
    // `let slots ← classReadSlots nPc nP (rc0.rP - nP) [] nP body`
    let slots = crslots(cx, rc0.r_p - np, &[], np, &body, 0);
    assert_eq!(slots, cx.x.w.read.slots, "classRead's slots");
    crrec_all(cx, 0);
    let (fvsi, bodyi) = (cx.es(&fvs), cx.e(&body));
    let hdr = fields::hdr(cx, "hdr_");
    Row::new()
        .n("rslot", rslot)
        .n("r_n_idx", r_n_idx)
        .n("tgt", tgt)
        .n("n_rules", n_rules)
        .n("ty", ty)
        .n("cls", cls)
        .n("gty", gty)
        .n("fvs", fvsi)
        .n("body", bodyi)
        .n("nil", nil)
        .all(hdr)
        .keyed(cx, "np-classes-cread");
}

/// `NpMap(7, 0, 0, 0, params, lvls, ds, dsc)`: `ds.map (targetCanonParams params)`, by
/// `List.map`'s equations (`np-shift-map-nil`, `-repf`), with the `la` the classes rules pass:
/// the key's levels (operation 7 reads no level array).
fn map_canon(cx: &mut Cx, params: &[Expr], lvls: Id, ds: &[Expr]) -> Vec<Expr> {
    let ea = cx.es(params);
    let xi = ids(cx, ds);
    let xsi = cx.ea(&xi);
    let fixed = Row::new()
        .n("n1", 0)
        .n("n2", 0)
        .n("n3", 0)
        .n("ea", ea)
        .n("la", lvls);
    match ds.split_first() {
        // `| [] => []`
        None => {
            fixed
                .n("op", 7)
                .n("xs", xsi)
                .n("ys", xsi)
                .row(cx, "np-shift-map-nil");
            vec![]
        }
        // `| a :: as => f a :: map f as`
        Some((x, xt)) => {
            let y = apps::rep_f(cx, x, params);
            let rest = map_canon(cx, params, lvls, xt);
            let yi = cx.e(&y);
            let yti = ids(cx, &rest);
            main::concat(cx, &[xi[0]], &xi[1..]);
            let ysi = main::concat(cx, &[yi], &yti);
            let (nil, xh, yh) = (cx.ea(&[]), cx.ea(&[xi[0]]), cx.ea(&[yi]));
            let (xti, yt) = (cx.ea(&xi[1..]), cx.ea(&yti));
            fixed
                .n("x", xi[0])
                .n("y", yi)
                .n("nil", nil)
                .n("xh", xh)
                .n("xs", xsi)
                .n("xt", xti)
                .n("yh", yh)
                .n("ys", ysi)
                .n("yt", yt)
                .row(cx, "np-shift-map-repf");
            let mut out = vec![y];
            out.extend(rest);
            out
        }
    }
}

/// Class `c`'s key `classKeyCanon w.params w.read.classes[c]`: its motive slot `s` with the slot
/// fields, and the moved `ds` (`dsc`).
fn class_key(cx: &mut Cx, c: usize) -> (usize, pending::Slot, Vec<Expr>, Id) {
    let x = cx.x;
    let s = cl::motive_slot(&x.w.read, len(c)).expect("a class has a motive") as usize;
    let f = pending::slot(cx, s);
    let key = &cl::classes(&x.w.read)[c];
    let lnil = cx.la(&[]);
    let dsc = map_canon(cx, &x.w.params, lnil, &key.ds);
    assert_eq!(
        dsc,
        cl::class_key_canon(&x.w.params, key).ds,
        "classKeyCanon"
    );
    let dsci = cx.es(&dsc);
    (s, f, dsc, dsci)
}

/// The key fields `s`, `ind`, `lvls`, `ds`, `ctor`, `n_ihs`, `dsc` of a row.
fn key_fields(row: Row, s: usize, f: &pending::Slot, dsc: Id, lnil: Id) -> Row {
    row.n("s", len(s))
        .n("ind", f.ind)
        .n("lvls", f.lvls)
        .n("ds", f.ds)
        .n("ctor", f.ctor)
        .n("n_ihs", f.n_ihs)
        .n("dsc", dsc)
        .n("lnil", lnil)
}

/// `NpKeyOk(K, c)`: C21 classScopes at class `c` (`NestedPublicRelaxedCertificate.lean:227–228`).
fn key_ok(cx: &mut Cx, c: usize) {
    let (s, f, dsc, dsci) = class_key(cx, c);
    pending::scope_a(cx, &dsc, n_p(cx), 0);
    let (hdr, hdra) = (fields::hdr(cx, "hdr_"), fields::hdra(cx, "hdra_"));
    let lnil = cx.la(&[]);
    key_fields(Row::new().n("c", len(c)), s, &f, dsci, lnil)
        .all(hdr)
        .all(hdra)
        .keyed(cx, "np-classes-key");
}

/// `NpMajor(K, c)`: C23a `MajorLiteral` at class `c` (`NestedPublicGenerator.lean:72–97`).
fn major(cx: &mut Cx, c: usize) {
    let x = cx.x;
    let np = n_p(cx);
    let (s, f, dsc, dsci) = class_key(cx, c);
    let m = &x.w.classes[c];
    let key = &cl::classes(&x.w.read)[c];
    let block = block(cx);
    let (hdr, hdra) = (fields::hdr(cx, "hdr_"), fields::hdra(cx, "hdra_"));
    let lnil = cx.la(&[]);
    let row = key_fields(Row::new().n("c", len(c)), s, &f, dsci, lnil);
    let cls = pending::cls(cx, c);
    match m.member {
        // `MajorLiteral.member`
        Some(t) => {
            let t = t as usize;
            let block_ids = ids(cx, &block);
            let pre = tele::take(cx, &block_ids, len(t));
            assert!(!apps::member(cx, key.ind, &block[..t]));
            let [mslot, m_n_idx, m_n_ctors, m_type, m_type_r] = pending::mem(cx, t);
            assert_eq!(mslot, f.ind, "member {t} names the key");
            let dsc_ids = ids(cx, &dsc);
            let pt = tele::take(cx, &dsc_ids, np);
            let param_ids = ids(cx, &x.w.params);
            assert_eq!(pt, tele::take(cx, &param_ids, np), "the key's parameters");
            assert_eq!((cls.ds, cls.member), (pt, len(t) + 1), "class {c}");
            row.n("t", len(t))
                .n("m_n_idx", m_n_idx)
                .n("m_n_ctors", m_n_ctors)
                .n("m_type", m_type)
                .n("m_type_r", m_type_r)
                .n("pt", pt)
                .n("former_ty", cls.former_ty)
                .n("pre", pre)
                .all(hdr)
                .all(hdra)
                .keyed(cx, "np-classes-major-member");
        }
        // `MajorLiteral.outside`
        None => {
            assert!(!apps::member(cx, key.ind, &block));
            let (npc, _, cs) = pending::container_res(cx, key.ind);
            let dsc_ids = ids(cx, &dsc);
            let dst = tele::take(cx, &dsc_ids, npc);
            let dst_e = dsc[..dsc.len().min(npc as usize)].to_vec();
            assert_eq!(len(dst_e.len()), npc, "arity");
            pending::scope_a(cx, &dst_e, np, 0);
            assert!(pending::occ_any(cx, &dst_e, 0, 0, 0), "nested");
            let v = pending::view_ind(cx, 0, key.ind);
            let ps = v.cv.level_params.clone();
            let (pbs, pres) = cx.raw_in(&ps, |cx| {
                let (pbs, pres) = tele::pi_all(cx, &v.cv.ty);
                (cx.es(&pbs), (pbs.len(), pres))
            });
            let (pn, pres) = pres;
            assert!(matches!(pres, Expr::Sort(_)), "literal");
            let presi = cx.e_in(&pres, &ps);
            let ty0 = shift::linst(cx, &ps, &v.cv.ty, &key.lvls);
            let ty = tele::inst_pis(cx, &dst_e, &ty0).expect("inst");
            let (ibs, ires) = tele::pi_all(cx, &ty);
            let Expr::Sort(sl) = &ires else {
                panic!("sort");
            };
            assert_eq!(level::cl_eq(cx, sl, &x.w.sort), Some(true), "sameLevel");
            assert_eq!(
                (cls.ds, cls.n_pc, cls.n_idx, cls.member),
                (dst, npc, len(ibs.len()), 0),
                "class {c}"
            );
            let (ty0i, tyi, ibsi, iresi) = (cx.e(&ty0), cx.e(&ty), cx.es(&ibs), cx.e(&ires));
            row.n("np", npc)
                .n("cs", cs)
                .n("dst", dst)
                .n("arity", v.arity)
                .n("vty", v.ty)
                .n("nparams", v.nparams)
                .n("v_n_idx", v.n_idx)
                .n("all", v.all)
                .n("ctors", v.ctors)
                .n("pn", len(pn))
                .n("pbs", pbs)
                .n("pres", presi)
                .n("ty0", ty0i)
                .n("ty", tyi)
                .n("n_idx", len(ibs.len()))
                .n("ibs", ibsi)
                .n("ires", iresi)
                .n("former_ty", cls.former_ty)
                .all(hdr)
                .all(hdra)
                .keyed(cx, "np-classes-major-outside");
        }
    }
}

/// `NpClsCtors(K, c, j)`: `M.ctors.drop j` matches the class table's constructors.
fn clsctors(cx: &mut Cx, c: usize, j: usize) {
    let x = cx.x;
    let m = &x.w.classes[c];
    let cls: Cls = pending::cls(cx, c);
    let row = Row::new().n("c", len(c));
    if j == m.ctors.len() {
        row.all(cls.fields("", true))
            .keyed(cx, "np-classes-clsctors-nil");
        return;
    }
    let (slot, nf) = pending::cls_ctor(cx, c, j);
    clsctors(cx, c, j + 1);
    let row = row.n("j", len(j)).n("slot", slot).n("nf", nf);
    match m.member {
        Some(t) => {
            let [cslot, cnf, cty, cty_r] = pending::ctor_e(cx, t as usize, j);
            assert_eq!((cslot, cnf), (slot, nf), "constructor {j} of class {c}");
            row.n("t", t)
                .n("cty", cty)
                .n("cty_r", cty_r)
                .all(cls.fields("", false))
                .keyed(cx, "np-classes-clsctors-member");
        }
        None => {
            let (_, names, cs) = pending::container_res(cx, m.ind);
            let nil = cx.la(&[]);
            let entries: Vec<Id> = names
                .iter()
                .map(|n| {
                    let s = cx.slot(*n);
                    cx.cnst(s, nil)
                })
                .collect();
            let xi = main::get(cx, &entries, j);
            let (e_n_pc, enf) = pending::ctor_entry(cx, m.ind, names[j]);
            assert_eq!(enf, nf, "constructor {j} of class {c}");
            row.n("cs", cs)
                .n("x", xi)
                .n("e_n_pc", e_n_pc)
                .all(cls.fields("", false))
                .keyed(cx, "np-classes-clsctors-outside");
        }
    }
}

/// `NpPinsDs(K, c, j)`: `∀ a ∈ M.ds.drop j, ∃ ty, b.infer source d a ty`.
fn pinsds(
    cx: &mut Cx,
    c: usize,
    j: usize,
    tys: &[(Expr, vlean_conleche::judgment::infer::InferAt)],
) {
    let x = cx.x;
    let m = &x.w.classes[c];
    let cls = pending::cls(cx, c);
    let row = Row::new()
        .n("c", len(c))
        .n("j", len(j))
        .all(cls.fields("", false));
    if j == m.ds.len() {
        row.keyed(cx, "np-classes-pinsds-nil");
        return;
    }
    let ds = ids(cx, &m.ds);
    let a = main::get(cx, &ds, j);
    let (aty, t) = &tys[j];
    let ih = infer::infer(cx, 1, n_p(cx), &m.ds[j], aty, t);
    pinsds(cx, c, j + 1, tys);
    let atyi = cx.e(aty);
    let hdr = fields::hdr(cx, "hdr_");
    row.n("a", a)
        .n("aty", atyi)
        .n("ih", ih)
        .all(hdr)
        .keyed(cx, "np-classes-pinsds-step");
}

/// `NpPins(K, c)`: C23b `PinsAt` at class `c` (`NestedPublicRelaxedCertificate.lean:134–140`).
fn pins(cx: &mut Cx, c: usize) {
    let x = cx.x;
    let m = &x.w.classes[c];
    let cls = pending::cls(cx, c);
    let row = Row::new().n("c", len(c));
    let PinsAt::Outside(tys, spine) = &x.t.classes[c].1 else {
        // `M.member = some _`: the implication holds.
        assert!(m.member.is_some());
        row.all(cls.fields("", true))
            .keyed(cx, "np-classes-pins-member");
        return;
    };
    pinsds(cx, c, 0, tys);
    let v = pending::view_ind(cx, 0, m.ind);
    assert_eq!(len(m.lvls.len()), v.arity);
    let ps = v.cv.level_params.clone();
    let (pbs, (pn, pres)) = cx.raw_in(&ps, |cx| {
        let (pbs, pres) = tele::pi_all(cx, &v.cv.ty);
        (cx.es(&pbs), (pbs.len(), pres))
    });
    assert!(matches!(pres, Expr::Sort(_)), "formerDefHeaded");
    let presi = cx.e_in(&pres, &ps);
    let ty0 = shift::linst(cx, &ps, &v.cv.ty, &m.lvls);
    let sh = infer::spine(cx, 1, n_p(cx), &ty0, &m.ds, 0, spine);
    let ty0i = cx.e(&ty0);
    let hdr = fields::hdr(cx, "hdr_");
    row.all(cls.fields("", false))
        .n("arity", v.arity)
        .n("vty", v.ty)
        .n("nparams", v.nparams)
        .n("v_n_idx", v.n_idx)
        .n("all", v.all)
        .n("ctors", v.ctors)
        .n("pn", len(pn))
        .n("pbs", pbs)
        .n("pres", presi)
        .n("ty0", ty0i)
        .n("sh", sh)
        .all(hdr)
        .keyed(cx, "np-classes-pins-outside");
}

/// `NpMemScan(K, t, c) = hits`: the classes from `c` whose `member` is `some t` (C24).
fn memscan(cx: &mut Cx, t: usize, c: usize) -> Nat {
    let n_cls = cx.x.w.classes.len();
    let row = Row::new().n("t", len(t));
    if c == n_cls {
        let hdr = fields::hdr(cx, "hdr_");
        row.all(hdr).keyed(cx, "np-classes-memscan-nil");
        return 0;
    }
    let hits = memscan(cx, t, c + 1);
    let cls = pending::cls(cx, c);
    let row = row.n("c", len(c)).n("hits", hits);
    if cls.member == len(t) + 1 {
        row.all(cls.fields("", false))
            .keyed(cx, "np-classes-memscan-hit");
        hits + 1
    } else {
        row.all(cls.fields("", true))
            .keyed(cx, "np-classes-memscan-miss");
        hits
    }
}

/// `NpMemScanAll(K, t)`: every member from `t` has exactly one class (C24).
fn memscanall(cx: &mut Cx, t: usize) {
    if t == cx.x.p.original.members.len() {
        let hdr = fields::hdr(cx, "hdr_");
        Row::new().all(hdr).keyed(cx, "np-classes-memscanall-nil");
        return;
    }
    assert_eq!(memscan(cx, t, 0), 1, "memberClasses at {t}");
    memscanall(cx, t + 1);
    Row::new()
        .n("t", len(t))
        .keyed(cx, "np-classes-memscanall-step");
}

/// `NpClassesStep(K, c)`: C21–C23 for the classes from `c`, as pubMajors' `rd.classes.mapM`
/// (`NestedPublicGenerator.lean:63–67`, `List.mapM`).
fn classes_step(cx: &mut Cx, c: usize) {
    // `[] ↦ pure []`
    if c == cx.x.w.classes.len() {
        let hdr = fields::hdr(cx, "hdr_");
        Row::new().all(hdr).keyed(cx, "np-classes-classes-step-nil");
        return;
    }
    // `k :: ks`
    key_ok(cx, c);
    major(cx, c);
    pins(cx, c);
    clsctors(cx, c, 0);
    classes_step(cx, c + 1);
    Row::new()
        .n("c", len(c))
        .keyed(cx, "np-classes-classes-step-step");
}

/// `NpClasses(K)`: C20–C24 (`NestedPublicRelaxedCertificate.lean:221–236`).
pub fn classes(cx: &mut Cx) {
    if !cx.first("NpClasses", &[]) {
        return;
    }
    cread(cx);
    classes_step(cx, 0);
    let n_slots = cx.x.w.read.slots.len();
    let mp = mot_pos(cx, n_slots);
    memscanall(cx, 0);
    let entries = coded(cx, &mp);
    let mpi = cx.ea(&entries);
    let hdr = fields::hdr(cx, "hdr_");
    Row::new()
        .n("mp", mpi)
        .all(hdr)
        .keyed(cx, "np-classes-classes-done");
}
