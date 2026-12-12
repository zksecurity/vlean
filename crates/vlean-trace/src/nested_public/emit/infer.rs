//! The `infer` rows (`docs/nested-public/infer.json`, `docs/nested-public/contract.md` §1.8): one
//! row per node of the derivation trees of `InferAt`, `SpineAt`, `HeadReduction`,
//! `Inert`/`RigidTerm` (through `RawInert`/`EncodedRigid`), `HeadNormalAt`, `DefinitionPath` and
//! `NormalAt` (`vlean_conleche::judgment::{infer, norm}`), and per case of `nonProofHead` and
//! `endsInSort`. Each function of a recursive judgment returns the height of its conclusion.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::infer::{InferAt, LitSlot, SpineAt};
use vlean_conleche::judgment::norm::{
    ends_in_sort, non_proof_head, DefinitionPath, EncodedRigid, HeadNormal, HeadReduction, Inert,
    NormalAt, RawInert, RigidTerm,
};
use vlean_conleche::level::Level;
use vlean_conleche::{len, Name, Nat};

use super::cx::{ps, stage, Cx, B};
use super::roots::Root;
use super::sink::Id;
use super::{compare, header, main, occur, shift, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The observed `InferAt`, `SpineAt`, `NormalAt` and `HeadNormalAt` checks.
pub fn roots(cx: &mut Cx) {
    let roots = cx.roots.clone();
    for r in roots.iter() {
        match r {
            Root::Infer { b, d, e, ty, t } => {
                for &b in b {
                    infer(cx, b, *d, e, ty, t);
                }
            }
            Root::Spine { b, d, ty, args, t } => {
                for &b in b {
                    spine(cx, b, *d, ty, args, 0, t);
                }
            }
            Root::Normal { b, e, nf, t } => {
                for &b in b {
                    normal(cx, b, e, nf, t);
                }
            }
            Root::HeadNormal { sps, e, nf, t } => {
                for &(s, p) in sps {
                    head_normal(cx, s, p, e, nf, t);
                }
            }
            _ => (),
        }
    }
}

fn next(hs: &[u64]) -> u64 {
    hs.iter().max().map_or(0, |h| h + 1)
}

fn sort_of(cx: &mut Cx, u: &Level) -> (Id, Id) {
    let ui = cx.l(u);
    (ui, cx.sort(ui))
}

/// `NpInfer(K, b, h, d, e, ty)`: `InferAt d e ty` at bundle `b`; returns `h`.
pub fn infer(cx: &mut Cx, b: B, d: Nat, e: &Expr, ty: &Expr, t: &InferAt) -> u64 {
    let (ei, tyi) = (cx.e(e), cx.e(ty));
    cx.memo("NpInfer", vec![b, d, ei, tyi], |cx| {
        infer_at(cx, b, d, e, ty, t)
    })
}

/// Keep the body unopened until the leaf. The pending substitutions start
/// empty and grow at the front. Reuse the opened domains when closing the type.
fn lams(cx: &mut Cx, b: B, d: Nat, e: &Expr, ty: &Expr, t: &InferAt) -> Nat {
    use super::fields::Row;
    let (mut term, mut proof, mut leaf) = (e, t, ty);
    let mut vs = Vec::new();
    let mut ids = Vec::new();
    let mut ds = Vec::new();
    let mut steps = Vec::new();
    let nil = cx.ea(&[]);
    while let (
        Expr::Lam(raw, body),
        InferAt::Lam {
            td,
            ty: tb,
            u,
            domain,
            dn,
            range,
        },
    ) = (term, proof)
    {
        let depth = d + len(ds.len());
        let dom = shift::inst_l(cx, raw, &vs, 0);
        let h_d = infer(cx, b, depth, &dom, td, domain);
        let su = Expr::Sort(u.clone());
        let h_dn = head_normal(cx, stage(b), ps(b), td, &su, dn);
        let x = expr::fvar(depth, dom.clone());
        let xi = cx.e(&x);
        let next = main::concat(cx, &[xi], &ids);
        let step = Row::new()
            .n("b", b)
            .n("ps", ps(b))
            .n("d", depth)
            .n("j", len(ds.len()))
            .n("vs", cx.ea(&ids))
            .n("e", cx.e(term))
            .n("raw", cx.e(raw))
            .n("body", cx.e(body))
            .n("dom", cx.e(&dom))
            .n("td", cx.e(td))
            .n("su", cx.e(&su))
            .n("x", xi)
            .n("nil", nil)
            .n("single", cx.ea(&[xi]))
            .n("next", next)
            .n("h_d", h_d)
            .n("h_dn", h_dn);
        steps.push((step, h_d, h_dn));
        ds.push(dom);
        vs.insert(0, x);
        ids.insert(0, xi);
        (term, proof, leaf) = (body, range, tb);
    }
    let opened = shift::inst_l(cx, term, &vs, 0);
    let count = len(ds.len());
    let h_r = infer(cx, b, d + count, &opened, leaf, proof);
    let mut h = next(&[h_r]);
    let (dsi, leaf_id) = (cx.es(&ds), cx.e(leaf));
    Row::new()
        .n("b", b)
        .n("h", h)
        .n("d", d + count)
        .n("vs", cx.ea(&ids))
        .n("e", cx.e(term))
        .n("ds", dsi)
        .n("j", count)
        .n("ty", leaf_id)
        .n("opened", cx.e(&opened))
        .n("h_r", h_r)
        .keyed(cx, "np-infer-lams-nil");
    let dom_ids: Vec<_> = ds.iter().map(|dom| cx.e(dom)).collect();
    for (j, (step, h_d, h_dn)) in steps.into_iter().enumerate().rev() {
        main::get(cx, &dom_ids, j);
        let h_r = h;
        h = next(&[h_r, h_d, h_dn]);
        step.n("ds", dsi)
            .n("ty", leaf_id)
            .n("h_r", h_r)
            .n("h", h)
            .keyed(cx, "np-infer-lams-cons");
    }
    assert_eq!(&shift::close(cx, false, &ds, d, leaf), ty, "InferLams");
    let root = next(&[h]);
    Row::new()
        .n("b", b)
        .n("d", d)
        .n("h", root)
        .n("vs", nil)
        .n("e", cx.e(e))
        .n("ds", dsi)
        .n("leaf", leaf_id)
        .n("ty", cx.e(ty))
        .n("h_r", h)
        .keyed(cx, "np-infer-lams");
    root
}

fn infer_at(cx: &mut Cx, b: B, d: Nat, e: &Expr, ty: &Expr, t: &InferAt) -> u64 {
    let (ei, tyi, p) = (cx.e(e), cx.e(ty), ps(b));
    let base = [("b", b)];
    match (t, e) {
        // NestedPublicInference.lean InferAt.sort
        (InferAt::Sort, Expr::Sort(u)) => {
            let (ui, _) = sort_of(cx, u);
            let su = cx.level_node(vlean_cert::LevelNode::Succ { level: ui });
            cx.keyed(
                "np-infer-sort",
                &[
                    base[0],
                    ("h", 0),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("u", ui),
                    ("su", su),
                ],
            );
            0
        }
        // InferAt.fvar
        (InferAt::Fvar, Expr::FVar(i, _)) => {
            cx.keyed(
                "np-infer-fvar",
                &[
                    base[0],
                    ("h", 0),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("i", *i),
                ],
            );
            0
        }
        // InferAt.const
        (InferAt::Const, Expr::Const(c, us)) => {
            let (lvl, ci) = view::any(cx, *c);
            let cv = ci.to_constant_val().clone();
            shift::linst(cx, &cv.level_params, &cv.ty, us);
            let (slot, usi, tyc) = (cx.slot(*c), cx.ls(us), cx.entry_type(&ci));
            cx.keyed(
                "np-infer-const",
                &[
                    base[0],
                    ("ps", p),
                    ("h", 0),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("c", slot),
                    ("us", usi),
                    ("lvl", lvl),
                    ("arity", len(us.len())),
                    ("type", tyc),
                ],
            );
            0
        }
        // InferAt.app
        (
            InferAt::App {
                tf,
                dom,
                body,
                ta,
                fun,
                norm,
                arg,
                agree,
            },
            Expr::App(f, a),
        ) => {
            let h_f = infer(cx, b, d, f, tf, fun);
            let pi = expr::pi(dom.clone(), body.clone());
            let h_n = head_normal(cx, stage(b), p, tf, &pi, norm);
            let h_a = infer(cx, b, d, a, ta, arg);
            compare::compare_at(cx, b, d, ta, dom, agree);
            shift::inst1(cx, body, a, 0);
            let h = next(&[h_f, h_n, h_a]);
            let ids = [f, a, tf].map(|x| cx.e(x));
            let (pii, domi, bodyi, tai) = (cx.e(&pi), cx.e(dom), cx.e(body), cx.e(ta));
            cx.keyed(
                "np-infer-app",
                &[
                    base[0],
                    ("ps", p),
                    ("h", h),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("f", ids[0]),
                    ("a", ids[1]),
                    ("tf", ids[2]),
                    ("pi", pii),
                    ("dom", domi),
                    ("body", bodyi),
                    ("ta", tai),
                    ("h_f", h_f),
                    ("h_n", h_n),
                    ("h_a", h_a),
                ],
            );
            h
        }
        // InferAt.pi
        (
            InferAt::Pi {
                td,
                tr,
                u,
                v,
                domain,
                dn,
                range,
                rn,
            },
            Expr::ForallE(dom, body),
        ) => {
            let h_d = infer(cx, b, d, dom, td, domain);
            let su = Expr::Sort(u.clone());
            let h_dn = head_normal(cx, stage(b), p, td, &su, dn);
            let x = expr::fvar(d, (**dom).clone());
            let opened = shift::inst1(cx, body, &x, 0);
            let h_r = infer(cx, b, d + 1, &opened, tr, range);
            let sv = Expr::Sort(v.clone());
            let h_rn = head_normal(cx, stage(b), p, tr, &sv, rn);
            let h = next(&[h_d, h_dn, h_r, h_rn]);
            let (ui, vi) = (cx.l(u), cx.l(v));
            let m = cx.level_node(vlean_cert::LevelNode::Imax {
                left: ui,
                right: vi,
            });
            let ids = [&**dom, &**body, td, &su, &x, &opened, tr, &sv].map(|y| cx.e(y));
            cx.keyed(
                "np-infer-pi",
                &[
                    base[0],
                    ("ps", p),
                    ("h", h),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("dom", ids[0]),
                    ("body", ids[1]),
                    ("td", ids[2]),
                    ("su", ids[3]),
                    ("u", ui),
                    ("x", ids[4]),
                    ("opened", ids[5]),
                    ("tr", ids[6]),
                    ("sv", ids[7]),
                    ("v", vi),
                    ("m", m),
                    ("h_d", h_d),
                    ("h_dn", h_dn),
                    ("h_r", h_r),
                    ("h_rn", h_rn),
                ],
            );
            h
        }
        // A short chain costs less through the original single-binder rule.
        (InferAt::Lam { .. }, Expr::Lam(_, body)) if matches!(&**body, Expr::Lam(_,rest) if matches!(&**rest, Expr::Lam(..))) => {
            lams(cx, b, d, e, ty, t)
        }
        // InferAt.lam
        (
            InferAt::Lam {
                td,
                ty: bty,
                u,
                domain,
                dn,
                range,
            },
            Expr::Lam(dom, body),
        ) => {
            let h_d = infer(cx, b, d, dom, td, domain);
            let su = Expr::Sort(u.clone());
            let h_dn = head_normal(cx, stage(b), p, td, &su, dn);
            let x = expr::fvar(d, (**dom).clone());
            let opened = shift::inst1(cx, body, &x, 0);
            let h_r = infer(cx, b, d + 1, &opened, bty, range);
            let closed = shift::abs1(cx, bty, d, 0);
            let h = next(&[h_d, h_dn, h_r]);
            let ids = [&**dom, &**body, td, &su, &x, &opened, bty, &closed].map(|y| cx.e(y));
            cx.keyed(
                "np-infer-lam",
                &[
                    base[0],
                    ("ps", p),
                    ("h", h),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("dom", ids[0]),
                    ("body", ids[1]),
                    ("td", ids[2]),
                    ("su", ids[3]),
                    ("x", ids[4]),
                    ("opened", ids[5]),
                    ("tb", ids[6]),
                    ("closed", ids[7]),
                    ("h_d", h_d),
                    ("h_dn", h_dn),
                    ("h_r", h_r),
                ],
            );
            h
        }
        // InferAt.letE
        (
            InferAt::LetE {
                tty,
                tv,
                u,
                annot,
                tn,
                value,
                agree,
                body,
            },
            Expr::LetE(lt, v, bd),
        ) => {
            let h_t = infer(cx, b, d, lt, tty, annot);
            let su = Expr::Sort(u.clone());
            let h_tn = head_normal(cx, stage(b), p, tty, &su, tn);
            let h_v = infer(cx, b, d, v, tv, value);
            compare::compare_at(cx, b, d, tv, lt, agree);
            let opened = shift::inst1(cx, bd, v, 0);
            let h_b = infer(cx, b, d, &opened, ty, body);
            let h = next(&[h_t, h_tn, h_v, h_b]);
            let ids = [&**lt, &**v, &**bd, tty, &su, tv, &opened].map(|y| cx.e(y));
            cx.keyed(
                "np-infer-let",
                &[
                    base[0],
                    ("ps", p),
                    ("h", h),
                    ("d", d),
                    ("e", ei),
                    ("ty", tyi),
                    ("t", ids[0]),
                    ("v", ids[1]),
                    ("body", ids[2]),
                    ("tt", ids[3]),
                    ("su", ids[4]),
                    ("tv", ids[5]),
                    ("opened", ids[6]),
                    ("h_t", h_t),
                    ("h_tn", h_tn),
                    ("h_v", h_v),
                    ("h_b", h_b),
                ],
            );
            h
        }
        // InferAt.nat, InferAt.string
        (InferAt::Nat(l), _) => literal(cx, b, d, ei, tyi, l, false),
        (InferAt::String(l), _) => literal(cx, b, d, ei, tyi, l, true),
        _ => panic!("an InferAt tree that does not match its term"),
    }
}

/// `InferAt.nat`/`.string`: `NpLit(K, str, slot)`; a natural literal also reads `NatBounded(e)`,
/// which the main circuit's literal table provides for every natural literal of the store.
fn literal(cx: &mut Cx, b: B, d: Nat, ei: Id, tyi: Id, l: &LitSlot, string: bool) -> u64 {
    view::lit(cx, u64::from(string), l.slot);
    let (slot, nil) = (cx.slot(l.slot), cx.la(&[]));
    cx.keyed(
        if string {
            "np-infer-string"
        } else {
            "np-infer-nat"
        },
        &[
            ("b", b),
            ("h", 0),
            ("d", d),
            ("e", ei),
            ("ty", tyi),
            ("slot", slot),
            ("us", nil),
        ],
    );
    0
}

/// `NpSpine(K, b, h, d, ty, args, j)`: `SpineAt d ty (args.drop j)`; returns `h`.
pub fn spine(cx: &mut Cx, b: B, d: Nat, ty: &Expr, args: &[Expr], j: usize, t: &SpineAt) -> u64 {
    let ids: Vec<Id> = args.iter().map(|a| cx.e(a)).collect();
    let (argsi, tyi) = (cx.ea(&ids), cx.e(ty));
    cx.memo("NpSpine", vec![b, d, tyi, argsi, j as u64], |cx| {
        spine_at(cx, b, d, ty, args, j, t)
    })
}

fn spine_at(cx: &mut Cx, b: B, d: Nat, ty: &Expr, args: &[Expr], j: usize, t: &SpineAt) -> u64 {
    let ids: Vec<Id> = args.iter().map(|a| cx.e(a)).collect();
    let (argsi, tyi) = (cx.ea(&ids), cx.e(ty));
    match (t, ty) {
        // NestedPublicInference.lean SpineAt.nil
        (SpineAt::Nil, _) => {
            cx.keyed(
                "np-infer-spine-nil",
                &[
                    ("b", b),
                    ("h", 0),
                    ("d", d),
                    ("ty", tyi),
                    ("args", argsi),
                    ("j", j as u64),
                ],
            );
            0
        }
        // SpineAt.cons
        (SpineAt::Cons(ta, arg, agree, rest), Expr::ForallE(dom, body)) => {
            let a = &args[j];
            main::get(cx, &ids, j);
            let h_a = infer(cx, b, d, a, ta, arg);
            compare::compare_at(cx, b, d, ta, dom, agree);
            let opened = shift::inst1(cx, body, a, 0);
            let h_r = spine(cx, b, d, &opened, args, j + 1, rest);
            let h = next(&[h_a, h_r]);
            let y = [&**dom, &**body, a, ta, &opened].map(|y| cx.e(y));
            cx.keyed(
                "np-infer-spine-cons",
                &[
                    ("b", b),
                    ("h", h),
                    ("d", d),
                    ("ty", tyi),
                    ("args", argsi),
                    ("j", j as u64),
                    ("dom", y[0]),
                    ("body", y[1]),
                    ("a", y[2]),
                    ("ta", y[3]),
                    ("opened", y[4]),
                    ("h_a", h_a),
                    ("h_r", h_r),
                ],
            );
            h
        }
        _ => panic!("a SpineAt tree that does not match its type"),
    }
}

/// `NpHR(h, e, nf)`: `HeadReduction e nf`; returns `h`.
pub fn hr(cx: &mut Cx, e: &Expr, nf: &Expr, t: &HeadReduction) -> u64 {
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    cx.memo("NpHR", vec![ei, nfi], |cx| hr_at(cx, e, nf, t))
}

fn hr_at(cx: &mut Cx, e: &Expr, nf: &Expr, t: &HeadReduction) -> u64 {
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    match (t, e) {
        // NestedPublicNormalization.lean HeadReduction.refl
        (HeadReduction::Refl, _) => {
            cx.row("np-infer-hr-refl", &[("h", 0), ("e", ei)]);
            0
        }
        // HeadReduction.beta
        (HeadReduction::Beta, Expr::App(l, a)) => {
            let Expr::Lam(lt, body) = &**l else {
                panic!("a beta step on a non-λ head");
            };
            shift::inst1(cx, body, a, 0);
            let y = [&**l, &**lt, &**body, &**a].map(|y| cx.e(y));
            cx.row(
                "np-infer-hr-beta",
                &[
                    ("h", 0),
                    ("e", ei),
                    ("e2", nfi),
                    ("l", y[0]),
                    ("t", y[1]),
                    ("body", y[2]),
                    ("a", y[3]),
                ],
            );
            0
        }
        // HeadReduction.zeta
        (HeadReduction::Zeta, Expr::LetE(lt, v, body)) => {
            shift::inst1(cx, body, v, 0);
            let y = [&**lt, &**v, &**body].map(|y| cx.e(y));
            cx.row(
                "np-infer-hr-zeta",
                &[
                    ("h", 0),
                    ("e", ei),
                    ("e2", nfi),
                    ("t", y[0]),
                    ("v", y[1]),
                    ("body", y[2]),
                ],
            );
            0
        }
        // HeadReduction.app
        (HeadReduction::App(step), Expr::App(f, a)) => {
            let Expr::App(g, _) = nf else {
                panic!("an app step to a non-application");
            };
            let h_f = hr(cx, f, g, step);
            let y = [&**f, &**g, &**a].map(|y| cx.e(y));
            cx.row(
                "np-infer-hr-app",
                &[
                    ("h", h_f + 1),
                    ("e", ei),
                    ("e2", nfi),
                    ("f", y[0]),
                    ("g", y[1]),
                    ("a", y[2]),
                    ("h_f", h_f),
                ],
            );
            h_f + 1
        }
        // HeadReduction.trans
        (HeadReduction::Trans(m, first, rest), _) => {
            let h_1 = hr(cx, e, m, first);
            let h_2 = hr(cx, m, nf, rest);
            let h = next(&[h_1, h_2]);
            let mi = cx.e(m);
            cx.row(
                "np-infer-hr-trans",
                &[
                    ("h", h),
                    ("e", ei),
                    ("m", mi),
                    ("e2", nfi),
                    ("h_1", h_1),
                    ("h_2", h_2),
                ],
            );
            h
        }
        _ => panic!("a HeadReduction tree that does not match its term"),
    }
}

/// The header fields of an `inert`/`rigid` row and its preimage guard (`NpHdr`, and
/// `NpLpIn(e, lo, nu + L)` with `lo = L` when `ps = 0`, else 0).
fn guarded(cx: &mut Cx, s: u64, p: u64, e: &Expr) -> Vec<(&'static str, u64)> {
    const HEADER: [&str; 16] = [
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
    let h = header::hdr(cx);
    let large = cx.large();
    occur::lp_in(cx, e, if p == 0 { large } else { 0 }, h[1] + large);
    let ei = cx.e(e);
    let mut fields = vec![("s", s), ("ps", p), ("e", ei)];
    fields.extend(HEADER.into_iter().zip(h));
    fields
}

/// The constant head `(c, us)` of a spine.
fn const_head(e: &Expr) -> (Name, &[Level]) {
    match expr::get_app_fn(e) {
        Expr::Const(c, us) => (*c, us),
        _ => panic!("a family or constant head that is not a constant"),
    }
}

/// The `head`, `args` fields of a spine read, and with a constant head its `c`, `us`.
fn spine_fields(cx: &mut Cx, e: &Expr, constant: bool) -> Vec<(&'static str, u64)> {
    let (head, args) = main::spine(cx, e);
    let mut fields = vec![("head", head), ("args", args)];
    if constant {
        let (c, us) = const_head(e);
        let (slot, usi) = (cx.slot(c), cx.ls(us));
        fields.extend([("c", slot), ("us", usi)]);
    }
    fields
}

/// `NpInert(K, s, ps, e)`: `RawInert stage ps e`.
pub fn inert(cx: &mut Cx, s: u64, p: u64, e: &Expr, t: &RawInert) {
    let mut fields = guarded(cx, s, p, e);
    // NestedLiteral.lean Inert (through NestedPublicWalk.lean RawInert)
    let rule = match &t.inert {
        Inert::Sort => "np-infer-inert-sort",
        Inert::Pi => "np-infer-inert-pi",
        Inert::Lam => "np-infer-inert-lam",
        Inert::Fvar => {
            fields.extend(spine_fields(cx, e, false));
            "np-infer-inert-fvar"
        }
        Inert::Family(_) => {
            view::stage(cx, s, const_head(e).0, 1);
            fields.extend(spine_fields(cx, e, true));
            "np-infer-inert-family"
        }
        Inert::Constant(_) => {
            view::stage(cx, s, const_head(e).0, 0);
            fields.extend(spine_fields(cx, e, true));
            "np-infer-inert-const"
        }
    };
    cx.keyed(rule, &fields);
}

/// `NpRigid(K, s, ps, e)`: `EncodedRigid stage ps e`.
pub fn rigid(cx: &mut Cx, s: u64, p: u64, e: &Expr, t: &EncodedRigid) {
    let mut fields = guarded(cx, s, p, e);
    occur::lbb(cx, e, 0);
    // NestedPublicNormalization.lean RigidTerm (through EncodedRigid)
    let rule = match &t.rigid {
        RigidTerm::Pi => "np-infer-rigid-pi",
        RigidTerm::Fvar => {
            fields.extend(spine_fields(cx, e, false));
            "np-infer-rigid-fvar"
        }
        RigidTerm::Family(_) => {
            view::stage(cx, s, const_head(e).0, 1);
            fields.extend(spine_fields(cx, e, true));
            "np-infer-rigid-family"
        }
    };
    cx.keyed(rule, &fields);
}

/// `NpHN(K, s, ps, h, e, nf)`: `HeadNormalAt stage ps e nf`; returns `h`.
pub fn head_normal(cx: &mut Cx, s: u64, p: u64, e: &Expr, nf: &Expr, t: &HeadNormal) -> u64 {
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    cx.memo("NpHN", vec![s, p, ei, nfi], |cx| {
        head_normal_at(cx, s, p, e, nf, t)
    })
}

fn head_normal_at(cx: &mut Cx, s: u64, p: u64, e: &Expr, nf: &Expr, t: &HeadNormal) -> u64 {
    let h_r = hr(cx, e, nf, &t.red);
    inert(cx, s, p, nf, &t.inert);
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    cx.keyed(
        "np-infer-hn",
        &[
            ("s", s),
            ("ps", p),
            ("h", h_r + 1),
            ("e", ei),
            ("nf", nfi),
            ("h_r", h_r),
        ],
    );
    h_r + 1
}

/// `NpDef(K, b, h, n, e, nf)`: `DefinitionPath … n e nf` at bundle `b`; returns `h`.
pub fn def(cx: &mut Cx, b: B, n: Nat, e: &Expr, nf: &Expr, t: &DefinitionPath) -> u64 {
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    cx.memo("NpDef", vec![b, n, ei, nfi], |cx| {
        def_at(cx, b, n, e, nf, t)
    })
}

fn def_at(cx: &mut Cx, b: B, n: Nat, e: &Expr, nf: &Expr, t: &DefinitionPath) -> u64 {
    let (ei, nfi, p) = (cx.e(e), cx.e(nf), ps(b));
    match t {
        // NestedPublicNormalization.lean DefinitionPath.stop
        DefinitionPath::Stop { steps, rigid: r } => {
            let h_r = hr(cx, e, nf, steps);
            rigid(cx, stage(b), p, nf, r);
            cx.keyed(
                "np-infer-def-stop",
                &[
                    ("b", b),
                    ("ps", p),
                    ("h", h_r + 1),
                    ("e", ei),
                    ("nf", nfi),
                    ("h_r", h_r),
                ],
            );
            h_r + 1
        }
        // DefinitionPath.delta
        DefinitionPath::Delta {
            h: m,
            steps,
            c,
            us,
            args,
            value,
            rest,
            ..
        } => {
            let h_r = hr(cx, e, m, steps);
            let (slot, usi) = (cx.slot(*c), cx.ls(us));
            let head = cx.cnst(slot, usi);
            let argi: Vec<Id> = args.iter().map(|a| cx.e(a)).collect();
            let mi = main::apps(cx, head, &argi);
            let (lvl, cv, _) = view::defn(cx, *c);
            let unfolded = shift::linst(cx, &cv.level_params, value, us);
            let (ui, argsi) = (cx.e(&unfolded), cx.ea(&argi));
            let nexti = main::apps(cx, ui, &argi);
            let next_e = expr::mk_app_n(unfolded, args);
            let h_n = def(cx, b, n - 1, &next_e, nf, rest);
            let h = next(&[h_r, h_n]);
            let tyc = cx.e_in(&cv.ty, &cv.level_params);
            let vali = cx.e_in(value, &cv.level_params);
            cx.keyed(
                "np-infer-def-delta",
                &[
                    ("b", b),
                    ("ps", p),
                    ("h", h),
                    ("n", n),
                    ("e", ei),
                    ("nf", nfi),
                    ("m", mi),
                    ("head", head),
                    ("c", slot),
                    ("us", usi),
                    ("args", argsi),
                    ("lvl", lvl),
                    ("arity", len(us.len())),
                    ("type", tyc),
                    ("value", vali),
                    ("unfolded", ui),
                    ("next", nexti),
                    ("h_r", h_r),
                    ("h_n", h_n),
                ],
            );
            h
        }
    }
}

/// `NpNorm(K, b, h, e, nf)`: `NormalAt e nf` at bundle `b`; returns `h`.
pub fn normal(cx: &mut Cx, b: B, e: &Expr, nf: &Expr, t: &NormalAt) -> u64 {
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    cx.memo("NpNorm", vec![b, ei, nfi], |cx| normal_at(cx, b, e, nf, t))
}

fn normal_at(cx: &mut Cx, b: B, e: &Expr, nf: &Expr, t: &NormalAt) -> u64 {
    let (ei, nfi) = (cx.e(e), cx.e(nf));
    match t {
        // NestedPublicNormalization.lean NormalAt, first disjunct
        NormalAt::Head(hn) => {
            let h_n = head_normal(cx, stage(b), ps(b), e, nf, hn);
            cx.keyed(
                "np-infer-norm-hn",
                &[
                    ("b", b),
                    ("ps", ps(b)),
                    ("h", h_n + 1),
                    ("e", ei),
                    ("nf", nfi),
                    ("h_n", h_n),
                ],
            );
            h_n + 1
        }
        // NormalAt, second disjunct
        NormalAt::Path(n, path) => {
            let h_d = def(cx, b, *n, e, nf, path);
            cx.keyed(
                "np-infer-norm-def",
                &[
                    ("b", b),
                    ("h", h_d + 1),
                    ("e", ei),
                    ("nf", nfi),
                    ("n", *n),
                    ("h_d", h_d),
                ],
            );
            h_d + 1
        }
    }
}

/// `NpNonProof(K, b, e, res)`: `res = nonProofHead view(b) e`, by its case on `e`.
pub fn non_proof(cx: &mut Cx, b: B, e: &Expr) -> bool {
    let view = &cx.bundles[b as usize].view;
    let expected = non_proof_head(view, e);
    let ei = cx.e(e);
    // NestedPublicNormalization.lean nonProofHead
    let res = match e {
        Expr::Sort(_) => {
            cx.keyed("np-infer-nph-sort", &[("b", b), ("e", ei)]);
            true
        }
        Expr::ForallE(..) => {
            cx.keyed("np-infer-nph-pi", &[("b", b), ("e", ei)]);
            true
        }
        Expr::Lit(_) => {
            cx.keyed("np-infer-nph-lit", &[("b", b), ("e", ei)]);
            true
        }
        Expr::BVar(_) => {
            cx.keyed("np-infer-nph-bvar", &[("b", b), ("e", ei)]);
            false
        }
        Expr::Proj(..) => {
            cx.keyed("np-infer-nph-proj", &[("b", b), ("e", ei)]);
            false
        }
        Expr::FVar(i, t) => {
            let a2 = cx.a2().to_vec();
            let res = ends(cx, t, &a2);
            let ti = cx.e(t);
            cx.keyed(
                "np-infer-nph-fvar",
                &[
                    ("b", b),
                    ("e", ei),
                    ("i", *i),
                    ("t", ti),
                    ("res", res.into()),
                ],
            );
            res
        }
        // The `some` arm: the head constant resolves in the view (the `none` arm has no rule).
        Expr::Const(c, us) => {
            let (lvl, ci) = view::any(cx, *c);
            let cv = ci.to_constant_val().clone();
            let ends_ = ends(cx, &cv.ty, &cv.level_params);
            let res = us.len() == cv.level_params.len() && ends_;
            let (slot, usi, tyc) = (cx.slot(*c), cx.ls(us), cx.entry_type(&ci));
            cx.keyed(
                "np-infer-nph-const",
                &[
                    ("b", b),
                    ("ps", ps(b)),
                    ("e", ei),
                    ("c", slot),
                    ("us", usi),
                    ("lvl", lvl),
                    ("arity", len(cv.level_params.len())),
                    ("type", tyc),
                    ("ends", ends_.into()),
                    ("res", res.into()),
                ],
            );
            res
        }
        Expr::App(f, a) => {
            let res = non_proof(cx, b, f);
            let (fi, ai) = (cx.e(f), cx.e(a));
            cx.keyed(
                "np-infer-nph-app",
                &[
                    ("b", b),
                    ("e", ei),
                    ("f", fi),
                    ("a", ai),
                    ("res", res.into()),
                ],
            );
            res
        }
        Expr::Lam(t, body) => {
            let res = non_proof(cx, b, body);
            let (ti, bi) = (cx.e(t), cx.e(body));
            cx.keyed(
                "np-infer-nph-lam",
                &[
                    ("b", b),
                    ("e", ei),
                    ("t", ti),
                    ("body", bi),
                    ("res", res.into()),
                ],
            );
            res
        }
        Expr::LetE(t, v, body) => {
            let res = non_proof(cx, b, body);
            let y = [&**t, &**v, &**body].map(|y| cx.e(y));
            cx.keyed(
                "np-infer-nph-let",
                &[
                    ("b", b),
                    ("e", ei),
                    ("t", y[0]),
                    ("v", y[1]),
                    ("body", y[2]),
                    ("res", res.into()),
                ],
            );
            res
        }
    };
    assert_eq!(res, expected, "nonProofHead disagrees with its rows");
    res
}

/// `NpEndsSort(e, res)`: `res = endsInSort e`, for `e` over the universe names `ps`.
pub fn ends(cx: &mut Cx, e: &Expr, ps: &[Name]) -> bool {
    let ei = cx.e_in(e, ps);
    // NestedPublicNormalization.lean endsInSort
    let res = match e {
        Expr::Sort(_) => {
            cx.row("np-infer-ends-sort", &[("e", ei)]);
            true
        }
        Expr::ForallE(t, body) => {
            let res = ends(cx, body, ps);
            let (ti, bi) = (cx.e_in(t, ps), cx.e_in(body, ps));
            cx.row(
                "np-infer-ends-pi",
                &[("e", ei), ("t", ti), ("body", bi), ("res", res.into())],
            );
            res
        }
        _ => {
            cx.row("np-infer-ends-other", &[("e", ei)]);
            false
        }
    };
    assert_eq!(res, ends_in_sort(e), "endsInSort disagrees with its rows");
    res
}
