//! The `iota` rows (`docs/nested-public/iota.json`, `docs/nested-public/contract.md` §1.16): the
//! installed stream recursors' firing data (`recFire`, `Install.lean:39–50`) and the two readings
//! of each rule's iota equation (C48, `NestedPublicRelaxedCertificate.lean:306–309`,
//! `NestedPublicReadings.lean:64–79`), one row per case of the con-leche functions they read
//! (`IotaEq.lean`, `IotaRead.lean`).
//!
//! The results of `recFire`, `iotaFrame`, `minorsOf`, `iotaPartsOf` and `iotaPartsAt` are the
//! mirror's (`vlean_conleche::install`, `vlean_conleche::iota`), checked call by call.

use vlean_conleche::env::{ConstantVal, RecRule, RecRuleFire};
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::iota::{self as io, IotaParts};
use vlean_conleche::judgment::readings::{AnnotationEqAt, IotaRelationAt};
use vlean_conleche::layout::shape;
use vlean_conleche::level::Level;
use vlean_conleche::{install, len, Nat};

use super::cx::Cx;
use super::fields::{self, Row};
use super::shift::{self, Op};
use super::sink::Id;
use super::{header, level, main, tele, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments: C48 for every stream recursor's rules
/// (`NpIotaAll`).
pub fn roots(cx: &mut Cx) {
    iota_all(cx);
}

fn ids(cx: &mut Cx, xs: &[Expr]) -> Vec<Id> {
    xs.iter().map(|x| cx.e(x)).collect()
}

/// The row fields of `NpRecE(K, r, …)` with `r`.
fn rec_fields(cx: &mut Cx, r: usize) -> Row {
    let [slot, n_idx, tgt, n_rules, ty, cls, gty] = header::rec_e(cx, r);
    Row::new()
        .n("r", len(r))
        .n("slot", slot)
        .n("n_idx", n_idx)
        .n("tgt", tgt)
        .n("n_rules", n_rules)
        .n("ty", ty)
        .n("cls", cls)
        .n("gty", gty)
}

/// The row fields of `NpRuleE(K, r, i, …)`.
fn rule_fields(cx: &mut Cx, r: usize, i: usize) -> (Row, [Id; 4]) {
    let e = header::rule_e(cx, r, i);
    let [ctor, nf, rhs, gen] = e;
    let row = Row::new()
        .n("ctor", ctor)
        .n("nf", nf)
        .n("rhs", rhs)
        .n("gen", gen);
    (row, e)
}

/// `m = len - n` in `Nat` with its `short` bit (`len < n`).
fn truncated(row: Row, length: usize, n: Nat) -> (Row, usize) {
    let short = len(length) < n;
    let m = if short { 0 } else { length - n as usize };
    (row.n("m", len(m)).n("short", u64::from(short)), m)
}

/// `NpFire(K, r, nested, lvls, pins)`: `recFire p rc` (`Install.lean:39–50`).
pub fn fire(cx: &mut Cx, r: usize) -> RecRuleFire {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let hdr = fields::hdr(cx, "h_");
    let row = rec_fields(cx, r).all(hdr);
    let out = if rc.tgt < sh.k() {
        // `if rc.tgt < p.k then .plain`
        row.keyed(cx, "np-iota-fire-plain");
        RecRuleFire::Plain
    } else {
        match tele::strip(cx, false, &rc.cv_r.ty, rc.m_i) {
            // `| _ => .plain` at `stripPis = none`
            None => {
                let (ds, res) = tele::pi_all(cx, &rc.cv_r.ty);
                let (dsi, resi) = (cx.es(&ds), cx.e(&res));
                row.n("np", len(ds.len()))
                    .n("ds", dsi)
                    .n("res", resi)
                    .keyed(cx, "np-iota-fire-fb-short");
                RecRuleFire::Plain
            }
            Some((pre, body)) => {
                let (prei, bodyi) = (cx.es(&pre), cx.e(&body));
                let row = row.n("pre", prei).n("body", bodyi);
                match &body {
                    Expr::ForallE(dom, _) => {
                        let (head, args) = main::spine(cx, dom);
                        let domi = cx.e(dom);
                        let row = row.n("dom", domi).n("head", head).n("args", args);
                        match expr::get_app_fn(dom) {
                            // `| .const _ us => .nested us ((args.take (args.length - nI)).map
                            // (Expr.dropVars nI))`
                            Expr::Const(_, us) => {
                                let n_i = rc.m_i - rc.r_p;
                                let margs = expr::get_app_args(dom);
                                let (row, m) = truncated(row, margs.len(), n_i);
                                let arg_ids = ids(cx, &margs);
                                let kept = tele::take(cx, &arg_ids, len(m));
                                let pins = shift::map(cx, Op::Drop { n: n_i }, &margs[..m]);
                                let (usi, pinsi) = (cx.ls(us), cx.es(&pins));
                                let (ea, la) = (cx.ea(&[]), cx.la(&[]));
                                row.n("us", usi)
                                    .n("kept", kept)
                                    .n("pins", pinsi)
                                    .n("ea", ea)
                                    .n("la", la)
                                    .keyed(cx, "np-iota-fire-nested");
                                RecRuleFire::Nested(us.clone(), pins)
                            }
                            // `| _ => .plain`
                            _ => {
                                row.keyed(cx, "np-iota-fire-fb-nohead");
                                RecRuleFire::Plain
                            }
                        }
                    }
                    // `| _ => .plain`
                    _ => {
                        row.keyed(cx, "np-iota-fire-fb-nopi");
                        RecRuleFire::Plain
                    }
                }
            }
        }
    };
    assert_eq!(out, install::rec_fire(&sh, rc), "recFire");
    out
}

/// `NpIotaFrame(K, r, pre, doms, body, u)`: `iotaFrame cv mI rP` (`IotaEq.lean:35–53`) at `some`.
fn frame(cx: &mut Cx, r: usize) -> io::IotaFrame {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let n_idx = rc.m_i - rc.r_p;
    let (pre, rest) = tele::strip(cx, false, &rc.cv_r.ty, rc.r_p).expect("iotaFrame");
    let (doms, body) = tele::strip(cx, false, &rest, n_idx + 1).expect("iotaFrame");
    let (bh, bargs) = main::spine(cx, &body);
    let Expr::BVar(k) = expr::get_app_fn(&body) else {
        panic!("motiveLevel?");
    };
    let pre_ids = ids(cx, &pre);
    let at = pre.len() - 1 - (*k - n_idx - 1) as usize;
    let d = main::get(cx, &pre_ids, at);
    let (dds, dres) = tele::pi_all(cx, &pre[at]);
    let Expr::Sort(u) = &dres else {
        panic!("motiveLevel?");
    };
    let out = (pre.clone(), doms.clone(), body.clone(), u.clone());
    assert_eq!(
        Some(&out),
        io::iota_frame(&rc.cv_r, rc.m_i, rc.r_p).as_ref(),
        "iotaFrame"
    );
    let (prei, resti, domsi, bodyi, ui, ddsi, dresi) = (
        cx.ea(&pre_ids),
        cx.e(&rest),
        cx.es(&doms),
        cx.e(&body),
        cx.l(u),
        cx.es(&dds),
        cx.e(&dres),
    );
    let hdr = fields::hdr(cx, "h_");
    rec_fields(cx, r)
        .n("pre", prei)
        .n("rest", resti)
        .n("doms", domsi)
        .n("body", bodyi)
        .n("u", ui)
        .n("bh", bh)
        .n("bargs", bargs)
        .n("k", *k)
        .n("d", d)
        .n("dn", len(dds.len()))
        .n("dds", ddsi)
        .n("dres", dresi)
        .all(hdr)
        .keyed(cx, "np-iota-frame");
    out
}

/// `NpMinors(K, r, mot, q, acc)`: `minorsOf pre mot` (`IotaEq.lean:90–95`) below position `q`.
fn minors(cx: &mut Cx, r: usize, mot: Nat, q: usize) -> Vec<Nat> {
    let base = Row::new().n("r", len(r)).n("mot", mot);
    if q == 0 {
        let nil = cx.ea(&[]);
        base.n("acc", nil).keyed(cx, "np-iota-minors-nil");
        return vec![];
    }
    let q = q - 1;
    let mut acc = minors(cx, r, mot, q);
    let (pre, doms, body, u) = frame(cx, r);
    let acc_entries: Vec<Id> = acc
        .iter()
        .map(|n| cx.node(vlean_cert::ExprNode::Bvar { index: *n }))
        .collect();
    let acci = cx.ea(&acc_entries);
    let pre_ids = ids(cx, &pre);
    let d = main::get(cx, &pre_ids, q);
    let (ds, res) = tele::pi_all(cx, &pre[q]);
    let (head, hargs) = main::spine(cx, &res);
    let n = len(ds.len());
    let (prei, domsi, bodyi, ui, dsi, resi) = (
        cx.ea(&pre_ids),
        cx.es(&doms),
        cx.e(&body),
        cx.l(&u),
        cx.es(&ds),
        cx.e(&res),
    );
    let row = base
        .n("q", len(q))
        .n("acc", acci)
        .n("pre", prei)
        .n("doms", domsi)
        .n("body", bodyi)
        .n("u", ui)
        .n("d", d)
        .n("n", n)
        .n("ds", dsi)
        .n("res", resi)
        .n("head", head)
        .n("hargs", hargs);
    let q = len(q);
    match expr::get_app_fn(&res) {
        // `| .bvar m => decide (mot < q) && m == piTele.1 + (q - 1 - mot)`
        Expr::BVar(m) if mot < q && *m == n + (q - 1 - mot) => {
            let qv = cx.node(vlean_cert::ExprNode::Bvar { index: q });
            let mut entries = acc_entries.clone();
            entries.push(qv);
            let acc2 = cx.ea(&entries);
            row.n("m", *m)
                .n("acc2", acc2)
                .n("qv", qv)
                .keyed(cx, "np-iota-minors-hit");
            acc.push(q);
        }
        Expr::BVar(m) if mot >= q => row.n("m", *m).keyed(cx, "np-iota-minors-miss-before"),
        Expr::BVar(m) => row.n("m", *m).keyed(cx, "np-iota-minors-miss-index"),
        // `| _ => false`
        _ => row.keyed(cx, "np-iota-minors-other"),
    }
    acc
}

/// The rule `i` of recursor `r` with its firing (`{rl with fire := recFire sh rc}`).
fn rec_rule(cx: &Cx, r: usize, i: usize) -> RecRule {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let rc = &sh.recs[r];
    RecRule {
        fire: install::rec_fire(&sh, rc),
        ..rc.rules[i].clone()
    }
}

/// `NpPartsOf(K, r, i, fd, idx, us, params)`: `iotaPartsOf cv mI rP i rl` (`IotaEq.lean:103–116`).
fn parts_of(cx: &mut Cx, r: usize, i: usize) -> IotaParts {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let (rp, n_idx) = (rc.r_p, rc.m_i - rc.r_p);
    let (rule, [_, nf, ..]) = rule_fields(cx, r, i);
    // `let (pre, doms, body, _) ← iotaFrame cv mI rP`
    let (pre, doms, body, u) = frame(cx, r);
    // `let .bvar k := body.getAppFn | none`
    let (bh, bargs) = main::spine(cx, &body);
    let Expr::BVar(k) = expr::get_app_fn(&body) else {
        panic!("iotaPartsOf");
    };
    // `let q ← (minorsOf pre (rP + nIdx - k))[i]?`
    let mot = rp + n_idx - *k;
    let acc = minors(cx, r, mot, pre.len());
    assert_eq!(acc, io::minors_of(&pre, mot), "minorsOf");
    let acc_entries: Vec<Id> = acc
        .iter()
        .map(|n| cx.node(vlean_cert::ExprNode::Bvar { index: *n }))
        .collect();
    let qv = main::get(cx, &acc_entries, i);
    let q = acc[i];
    // `let (fd, inner) ← (pre.getD q default).stripPis nF`
    let pre_ids = ids(cx, &pre);
    let d = main::get(cx, &pre_ids, q as usize);
    let (fd0, inner) = tele::strip(cx, false, &pre[q as usize], nf).expect("iotaPartsOf");
    // `let .const _ us := (doms.getD nIdx default).getAppFn | none`
    let dom_ids = ids(cx, &doms);
    let mdom = main::get(cx, &dom_ids, n_idx as usize);
    let (mh, margs) = main::spine(cx, &doms[n_idx as usize]);
    let Expr::Const(_, us) = expr::get_app_fn(&doms[n_idx as usize]) else {
        panic!("iotaPartsOf");
    };
    let lift = rp - q;
    let fd = shift::map(cx, Op::LiftJ { n: lift }, &fd0);
    // `(inner.piTele.2.getAppArgs.take nIdx).map (fun a => (a.dropVars n2).liftLooseBVars lift nF)`
    let (ds2, ib) = tele::pi_all(cx, &inner);
    let (ih, iargs) = main::spine(cx, &ib);
    let iargs_e = expr::get_app_args(&ib);
    let iarg_ids = ids(cx, &iargs_e);
    let it = tele::take(cx, &iarg_ids, n_idx);
    let n2 = len(ds2.len());
    let it_e = &iargs_e[..iargs_e.len().min(n_idx as usize)];
    let idx = shift::map(
        cx,
        Op::DropLift {
            n: n2,
            m: lift,
            c: nf,
        },
        it_e,
    );
    // `(args.take (args.length - nIdx)).map (Expr.dropVars nIdx)`
    let margs_e = expr::get_app_args(&doms[n_idx as usize]);
    let row = Row::new();
    let (row, m) = truncated(row, margs_e.len(), n_idx);
    let marg_ids = ids(cx, &margs_e);
    let pk = tele::take(cx, &marg_ids, len(m));
    let params = shift::map(cx, Op::Drop { n: n_idx }, &margs_e[..m]);
    let out = IotaParts {
        field_doms: fd.clone(),
        idx: idx.clone(),
        us: us.clone(),
        params: params.clone(),
    };
    let rl = rec_rule(cx, r, i);
    assert_eq!(
        Some(&out),
        io::iota_parts_of(&rc.cv_r, rc.m_i, rp, len(i), &rl).as_ref(),
        "iotaPartsOf"
    );
    let (ea, la) = (cx.ea(&[]), cx.la(&[]));
    let (prei, domsi, bodyi, ui, acci) = (
        cx.ea(&pre_ids),
        cx.es(&doms),
        cx.e(&body),
        cx.l(&u),
        cx.ea(&acc_entries),
    );
    let (fd0i, inneri, usi, fdi, ds2i, ibi, idxi, paramsi) = (
        cx.es(&fd0),
        cx.e(&inner),
        cx.ls(us),
        cx.es(&fd),
        cx.es(&ds2),
        cx.e(&ib),
        cx.es(&idx),
        cx.es(&params),
    );
    let hdr = fields::hdr(cx, "h_");
    let recf = rec_fields(cx, r);
    recf.n("i", len(i))
        .all(rule.into_fields())
        .all(row.into_fields())
        .n("pre", prei)
        .n("doms", domsi)
        .n("body", bodyi)
        .n("u", ui)
        .n("bh", bh)
        .n("bargs", bargs)
        .n("k", *k)
        .n("acc", acci)
        .n("qv", qv)
        .n("q", q)
        .n("d", d)
        .n("fd0", fd0i)
        .n("inner", inneri)
        .n("mdom", mdom)
        .n("mh", mh)
        .n("us", usi)
        .n("margs", margs)
        .n("fd", fdi)
        .n("n2", n2)
        .n("ds2", ds2i)
        .n("ib", ibi)
        .n("ih", ih)
        .n("iargs", iargs)
        .n("it", it)
        .n("idx", idxi)
        .n("pk", pk)
        .n("params", paramsi)
        .n("ea", ea)
        .n("la", la)
        .all(hdr)
        .keyed(cx, "np-iota-partsof");
    out
}

/// `NpPartsAt(K, r, i, fd, idx, lvls, params)`: `iotaPartsAt cvj cnP mI rP rl`
/// (`IotaRead.lean:54–82`), one rule per firing.
fn parts_at(cx: &mut Cx, r: usize, i: usize) -> (IotaParts, ConstantVal, Nat) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let rp = rc.r_p;
    let rl = rec_rule(cx, r, i);
    let (rule, [_, nf, ..]) = rule_fields(cx, r, i);
    let (cvj, cnp) = view::fctor(cx, rl.ctor);
    let ctype = cx.e_in(&cvj.ty, &cvj.level_params);
    let arity = len(cvj.level_params.len());
    let cnf = fctor_nf(cx, rl.ctor);
    let fired = fire(cx, r);
    let lvls = io::rec_rule_ctor_levels(&rl, &cvj.level_params);
    let params = io::rec_rule_iota_params(&rl, rp, cnp);
    let (fire_row, rule_name) = match &fired {
        RecRuleFire::Plain => {
            let lv = main::level_params(cx, cx.large(), arity);
            let ps = tele::bvar_seq(cx, cnp, rp);
            assert_eq!(ps, params);
            let psi = cx.es(&ps);
            (Row::new().n("lv", lv).n("ps", psi), "np-iota-partsat-plain")
        }
        RecRuleFire::Nested(lv, pins) => {
            let (lvi, pinsi) = (cx.ls(lv), cx.es(pins));
            (
                Row::new().n("lvls", lvi).n("pins", pinsi),
                "np-iota-partsat-nested",
            )
        }
        RecRuleFire::Levels(_) => unreachable!("recFire is plain or nested"),
    };
    // `(cvj.type.instantiateLevelParams cvj.levelParams lvls).stripPis cnP`
    let ct = shift::linst(cx, &cvj.level_params, &cvj.ty, &lvls);
    let (cpre, cbody) = tele::strip(cx, false, &ct, cnp).expect("iotaPartsAt");
    // `(ctorBody.instantiateLift params.reverse).stripPis rl.nfields`
    let param_ids = ids(cx, &params);
    let rev = main::reverse(cx, &param_ids);
    let rev_e: Vec<Expr> = params.iter().rev().cloned().collect();
    let inst = shift::inst_lift(cx, &cbody, &rev_e, 0);
    let (fd, concl) = tele::strip(cx, false, &inst, nf).expect("iotaPartsAt");
    // `concl.getAppArgs.drop cnP`
    let (ch, cargs) = main::spine(cx, &concl);
    let cargs_e = expr::get_app_args(&concl);
    let carg_ids = ids(cx, &cargs_e);
    let idx = tele::drop_l(cx, &carg_ids, cnp);
    let idx_e: Vec<Expr> = cargs_e.iter().skip(cnp as usize).cloned().collect();
    let out = IotaParts {
        field_doms: fd.clone(),
        idx: idx_e,
        us: lvls,
        params,
    };
    assert_eq!(
        Some(&out),
        io::iota_parts_at(&cvj, cnp, rc.m_i, rp, &rl).as_ref(),
        "iotaPartsAt"
    );
    let (cti, cprei, cbodyi, insti, fdi, concli) = (
        cx.e(&ct),
        cx.es(&cpre),
        cx.e(&cbody),
        cx.e(&inst),
        cx.es(&fd),
        cx.e(&concl),
    );
    let hdr = fields::hdr(cx, "h_");
    rec_fields(cx, r)
        .n("i", len(i))
        .all(rule.into_fields())
        .n("arity", arity)
        .n("ctype", ctype)
        .n("cnp", cnp)
        .n("cnf", cnf)
        .n("ct", cti)
        .n("cpre", cprei)
        .n("cbody", cbodyi)
        .n("rev", rev)
        .n("inst", insti)
        .n("fd", fdi)
        .n("concl", concli)
        .n("ch", ch)
        .n("cargs", cargs)
        .n("idx", idx)
        .all(fire_row.into_fields())
        .all(hdr)
        .keyed(cx, rule_name);
    (out, cvj, cnp)
}

/// The `nf` of the pushDelta view's constructor record of `k`.
fn fctor_nf(cx: &Cx, k: vlean_conleche::Name) -> Nat {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let env = x.src.environment();
    let pushed = install::push_delta(&env, &install::block_constants(&sh), &x.w.tables);
    match pushed.find(k) {
        Some(vlean_conleche::env::ConstantInfo::CtorInfo(_, _, nf, _)) => nf,
        _ => panic!("{k} is no constructor"),
    }
}

/// `NpLvlEqL(K, as, bs, j)`: `listRel Expr.lvlEq (as.drop j) (bs.drop j)` (`IotaRead.lean:161–164`).
fn lvl_eq_l(cx: &mut Cx, a: &[Expr], b: &[Expr], j: usize) {
    let (ai, bi) = (ids(cx, a), ids(cx, b));
    let (asi, bsi) = (cx.ea(&ai), cx.ea(&bi));
    let base = Row::new().n("as", asi).n("bs", bsi).n("j", len(j));
    // `| [], [] => true`
    if j == a.len() && j == b.len() {
        base.keyed(cx, "np-iota-lvleql-nil");
        return;
    }
    // `| a :: as, b :: bs => r a b && listRel r as bs`
    lvl_eq_l(cx, a, b, j + 1);
    let x = main::get(cx, &ai, j);
    let y = main::get(cx, &bi, j);
    level::lvl_eq(cx, &a[j], &b[j]);
    base.n("a", x).n("b", y).keyed(cx, "np-iota-lvleql-cons");
}

/// `NpAnnEq(K, h, s, c)`: `AnnotationEqAt annotations s c` (`NestedPublicReadings.lean:43–51`).
fn ann_eq(cx: &mut Cx, s: &Expr, c: &Expr, t: &AnnotationEqAt) -> u64 {
    let (si, ci) = (cx.e(s), cx.e(c));
    match t {
        AnnotationEqAt::Levels => {
            level::lvl_eq(cx, s, c);
            Row::new()
                .n("h", 0)
                .n("s", si)
                .n("c", ci)
                .keyed(cx, "np-iota-ann-levels");
            0
        }
        AnnotationEqAt::Unary(inner) | AnnotationEqAt::Binary(inner) => {
            let binary = matches!(t, AnnotationEqAt::Binary(_));
            let (applied, x) = match (binary, c) {
                (true, Expr::App(f, x)) => ((**f).clone(), Some(x)),
                (false, _) => (c.clone(), None),
                _ => panic!("AnnotationEqAt.binary"),
            };
            let Expr::App(hd, a) = &applied else {
                panic!("AnnotationEqAt");
            };
            let Expr::Const(slot, _) = &**hd else {
                panic!("AnnotationEqAt");
            };
            view::ann_role(cx, *slot, if binary { 2 } else { 1 });
            let h2 = ann_eq(cx, s, a, inner);
            let (ai, hdi) = (cx.e(a), cx.e(hd));
            let mut row = Row::new()
                .n("h", h2 + 1)
                .n("h2", h2)
                .n("s", si)
                .n("c", ci)
                .n("a", ai)
                .n("hd", hdi);
            if let Some(x) = x {
                let (xi, fi) = (cx.e(x), cx.e(&applied));
                row = row.n("x", xi).n("f1", fi);
            }
            row.keyed(
                cx,
                if binary {
                    "np-iota-ann-binary"
                } else {
                    "np-iota-ann-unary"
                },
            );
            h2 + 1
        }
    }
}

/// `NpAnnL(K, as, bs, j)`: `AnnotationListAt` over `as.drop j`, `bs.drop j`.
fn ann_l(cx: &mut Cx, a: &[Expr], b: &[Expr], j: usize, t: &[AnnotationEqAt]) {
    let (ai, bi) = (ids(cx, a), ids(cx, b));
    let (asi, bsi) = (cx.ea(&ai), cx.ea(&bi));
    let base = Row::new().n("as", asi).n("bs", bsi).n("j", len(j));
    if j == a.len() && j == b.len() {
        base.keyed(cx, "np-iota-annl-nil");
        return;
    }
    ann_l(cx, a, b, j + 1, t);
    let x = main::get(cx, &ai, j);
    let y = main::get(cx, &bi, j);
    let h = ann_eq(cx, &a[j], &b[j], &t[j]);
    base.n("a", x)
        .n("b", y)
        .n("h", h)
        .keyed(cx, "np-iota-annl-cons");
}

/// `NpIota(K, r, i)`: C48 `RulePartsAt` for rule `i` of the stream recursor `r`, one rule per
/// disjunct of `IotaRelationAt`.
fn iota(cx: &mut Cx, r: usize, i: usize) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let rc = &sh.recs[r];
    let minor = parts_of(cx, r, i);
    let (ctor, cvj, cnp) = parts_at(cx, r, i);
    assert_eq!(
        (&minor.idx, &minor.us, &minor.params),
        (&ctor.idx, &ctor.us, &ctor.params),
        "IotaRelationAt"
    );
    let (rule, _) = rule_fields(cx, r, i);
    let rl = rec_rule(cx, r, i);
    let ctype = cx.e_in(&cvj.ty, &cvj.level_params);
    let arity = len(cvj.level_params.len());
    let cnf = fctor_nf(cx, rl.ctor);
    let (fdi, idxi, usi, paramsi, fd2i) = (
        cx.es(&minor.field_doms),
        cx.es(&minor.idx),
        cx.ls(&minor.us),
        cx.es(&minor.params),
        cx.es(&ctor.field_doms),
    );
    let row = Row::new()
        .n("r", len(r))
        .n("i", len(i))
        .all(rule.into_fields())
        .n("fd", fdi)
        .n("idx", idxi)
        .n("us", usi)
        .n("params", paramsi)
        .n("fd2", fd2i)
        .n("arity", arity)
        .n("ctype", ctype)
        .n("cnp", cnp)
        .n("cnf", cnf);
    match &x.t.iota[r][i] {
        IotaRelationAt::Levels => {
            lvl_eq_l(cx, &minor.field_doms, &ctor.field_doms, 0);
            row.keyed(cx, "np-iota-rule-levels");
        }
        IotaRelationAt::Annotated(ps, fs) => {
            assert_eq!(fire(cx, r), RecRuleFire::Plain);
            let (rd, rr) = tele::strip(cx, false, &rc.cv_r.ty, cnp).expect("strip");
            let lv = main::level_params(cx, cx.large(), arity);
            let lvls: Vec<Level> = cvj.level_params.iter().map(|n| Level::Param(*n)).collect();
            let ct = shift::linst(cx, &cvj.level_params, &cvj.ty, &lvls);
            let (pd, pp) = tele::strip(cx, false, &ct, cnp).expect("strip");
            ann_l(cx, &rd, &pd, 0, ps);
            ann_l(cx, &minor.field_doms, &ctor.field_doms, 0, fs);
            let (rdi, rri, cti, pdi, ppi) =
                (cx.es(&rd), cx.e(&rr), cx.e(&ct), cx.es(&pd), cx.e(&pp));
            let hdr = fields::hdr(cx, "h_");
            let recf = rec_fields(cx, r).into_fields();
            row.all(recf.into_iter().filter(|(k, _)| k != "r").collect())
                .n("rd", rdi)
                .n("rr", rri)
                .n("lv", lv)
                .n("ct", cti)
                .n("pd", pdi)
                .n("pp", ppi)
                .all(hdr)
                .keyed(cx, "np-iota-rule-ann");
        }
    }
}

/// `NpIotaAll(K, nRecs, 0)`: C48 for every stream recursor's rules.
pub fn iota_all(cx: &mut Cx) {
    if !cx.first("NpIotaAll", &[]) {
        return;
    }
    Row::new().keyed(cx, "np-iota-iotaall-nil");
    let n_recs = cx.x.p.recursors().len();
    for r in 0..n_recs {
        let n_rules = shape(&cx.x.p, &cx.x.w.sort).recs[r].rules.len();
        for i in 0..n_rules {
            iota(cx, r, i);
            Row::new()
                .n("r", len(r))
                .n("i", len(i))
                .keyed(cx, "np-iota-iotaall-step");
        }
        rec_fields(cx, r)
            .n("i", len(n_rules))
            .keyed(cx, "np-iota-iotaall-next");
    }
}
