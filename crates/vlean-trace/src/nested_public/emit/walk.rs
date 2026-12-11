//! The `walk` rows (`docs/nested-public/walk.json`, `docs/nested-public/contract.md` §1.10): the
//! positivity walk of `NestedPublicPositiveWalk.lean` (`WalkAt`, one row per node of the
//! certificate's trees), the root (`RootCertAt`, its fuel, telescopes, uniformity and fields), the
//! seeds (`SeedCertAt`), the literal sites (`NestedPublicSites.lean`), and the con-leche helpers
//! they read, one row per case as the function computes it, each checked against the
//! `vlean_conleche::positivity` mirror. Roots: the observed `RootCertAt`, `RootSites` and
//! `SeedCertAt` checks.

use vlean_conleche::classes::BlockShape;
use vlean_conleche::env::{ConstantInfo, ConstantVal};
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::infer::{InferAt, SpineAt};
use vlean_conleche::judgment::walk::{ContLiteral, RootCertAt, RootTeleAt, SeedCertAt, WalkAt};
use vlean_conleche::layout::{self, shape};
use vlean_conleche::level::Level;
use vlean_conleche::positivity::{self as pos, NestCtx, NestFieldKind, NestHole, NestKey};
use vlean_conleche::{len, Name, Nat};

use super::cx::Cx;
use super::fields::Row;
use super::roots::Root;
use super::shift::Op;
use super::sink::Id;
use super::{apps, header, infer, level, main, occur, select, shift, tele, view, walk_reads};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The bound on `t` of a kind code `c + 8t` (`docs/nested-public/contract.md` §0).
const KIND_INDEX_BOUND: Nat = 1 << 25;

/// The positivity context of the certificate (`relaxedCtx`) and its block shape.
struct W {
    ctx: NestCtx,
    sh: BlockShape,
    n_p: Nat,
    hi0: Nat,
    /// `ctx.names` as constants `const(c, [])`.
    names: Vec<Expr>,
    /// `ctx.lps.map .param`.
    lps: Vec<Level>,
}

impl W {
    fn new(cx: &Cx) -> W {
        let x = cx.x;
        let ctx = layout::relaxed_ctx(&x.src, &x.p, &x.w);
        let sh = shape(&x.p, &x.w.sort);
        let names = ctx.names.iter().map(|n| expr::cnst(*n, vec![])).collect();
        let lps = ctx.lps.iter().map(|n| Level::Param(*n)).collect();
        W {
            n_p: ctx.n_p,
            hi0: pos::hi_at(&ctx, 0),
            ctx,
            sh,
            names,
            lps,
        }
    }

    /// `ctx.hiAt prog.length`.
    fn hi(&self, wp: &Wp) -> Nat {
        self.hi0 + len(wp.prog.len())
    }
}

/// The walk's `act` and `prog`, with the hole variables of `prog.reverse` (the `pH` array: the
/// frames' `grpHoles`, which `NestHole` does not record).
#[derive(Clone, Default)]
struct Wp {
    act: Vec<NestKey>,
    prog: Vec<NestHole>,
    ph: Vec<Expr>,
}

/// A key's term `c.{us} ds`.
fn key_term(k: &NestKey) -> Expr {
    expr::mk_app_n(expr::cnst(k.cname, k.lvls.clone()), &k.ds)
}

fn ids(cx: &mut Cx, xs: &[Expr]) -> Vec<Id> {
    xs.iter().map(|x| cx.e(x)).collect()
}

/// `(act, pK, pH, pB)`: `act` as key terms, `prog.reverse` as key terms, hole variables and
/// `bvar base` (`docs/nested-public/contract.md` §0 "Keys and frames").
fn wp_ids(cx: &mut Cx, wp: &Wp) -> [Id; 4] {
    let act: Vec<Expr> = wp.act.iter().map(key_term).collect();
    let pk: Vec<Expr> = wp.prog.iter().rev().map(|h| key_term(&h.key)).collect();
    let pb: Vec<Expr> = wp.prog.iter().rev().map(|h| expr::bvar(h.base)).collect();
    [cx.es(&act), cx.es(&pk), cx.es(&wp.ph), cx.es(&pb)]
}

/// The row fields `h, n, act, p_k, p_h, p_b`.
fn wp_row(cx: &mut Cx, h: u64, n: Nat, wp: &Wp) -> Row {
    let [act, pk, ph, pb] = wp_ids(cx, wp);
    Row::new()
        .n("h", h)
        .n("n", n)
        .n("act", act)
        .n("p_k", pk)
        .n("p_h", ph)
        .n("p_b", pb)
}

/// The header fields a row reading the positivity context carries (`NpHdr`, `NpHdrA`).
fn ctx_fields(cx: &mut Cx) -> Vec<(String, u64)> {
    const HDR: [&str; 16] = [
        "hq",
        "hnu",
        "n_p",
        "hlarge",
        "hk",
        "hnrecs",
        "hnaux",
        "hnslots",
        "hncls",
        "hnminors",
        "hnrules",
        "hntbls",
        "hrecpre",
        "hsort",
        "hisprop",
        "hrecursive",
    ];
    const HDRA: [&str; 12] = [
        "hparams", "hholes", "hth", "hphs", "hchs", "hidlv", "hshlv", "hreclv", "helim", "names",
        "hrecs", "hmapps",
    ];
    let h = header::hdr(cx);
    let a = header::hdr_a(cx);
    HDR.iter()
        .zip(h)
        .chain(HDRA.iter().zip(a))
        .map(|(k, v)| (k.to_string(), v))
        .collect()
}

/// The natural code of a field kind, `c + 8t` (`docs/nested-public/contract.md` §0).
fn code(k: &NestFieldKind) -> Nat {
    let packed = |c: Nat, t: Nat| {
        assert!(t < KIND_INDEX_BOUND, "a kind index above 2^25");
        c + 8 * t
    };
    match k {
        NestFieldKind::Ordinary => 0,
        NestFieldKind::Recursive(t) => packed(1, *t),
        NestFieldKind::Reflexive(t) => packed(2, *t),
        NestFieldKind::InProgress => 3,
        NestFieldKind::Nested(b) => 4 + Nat::from(*b),
    }
}

fn sort_level(e: &Expr) -> &Level {
    match e {
        Expr::Sort(l) => l,
        _ => panic!("not a sort: {e:?}"),
    }
}

fn next(hs: &[u64]) -> u64 {
    hs.iter().max().map_or(0, |h| h + 1)
}

/// The family's roots: the observed `RootCertAt` (with the `RootSites` fuels) and `SeedCertAt`
/// checks.
pub fn roots(cx: &mut Cx) {
    let roots = cx.roots.clone();
    let w = W::new(cx);
    let fuels = roots.iter().find_map(|r| match r {
        Root::Sites { fuels } => Some(fuels.clone()),
        _ => None,
    });
    let seeds: Vec<usize> = (0..cx.x.w.classes.len())
        .filter(|&c| cx.x.w.classes[c].member.is_none())
        .collect();
    let mut k = 0;
    for r in roots.iter() {
        match r {
            Root::RootCert { t } => {
                let fuels = fuels
                    .as_ref()
                    .expect("RootSites is checked before the root");
                root(cx, &w, t, fuels);
            }
            Root::Seed { s, t } => {
                seed(cx, &w, seeds[k], s, t);
                k += 1;
            }
            _ => (),
        }
    }
}

// WalkAt

/// `NpWalkField(K, h, n, act, pK, pH, pB, dep, kb, e, code, nf)`: `WalkAt n (field act prog dep
/// kb e k nf)`; returns `h`.
#[allow(clippy::too_many_arguments)]
fn field(
    cx: &mut Cx,
    w: &W,
    n: Nat,
    wp: &Wp,
    dep: Nat,
    kb: Nat,
    e: &Expr,
    k: &NestFieldKind,
    nf: &Expr,
    t: &WalkAt,
) -> u64 {
    let hi = w.hi(wp);
    let ei = cx.e(e);
    let fixed = |cx: &mut Cx, h: u64| {
        let ctx = ctx_fields(cx);
        wp_row(cx, h, n, wp)
            .all(ctx)
            .n("dep", dep)
            .n("kb", kb)
            .n("e", ei)
    };
    match t {
        // `WalkAt.const`
        WalkAt::Const { w: wv, hw } => {
            assert!(n >= 1 && *k == NestFieldKind::Ordinary);
            let hn = infer::normal(cx, 1, e, wv, hw);
            assert!(!occur::occ(cx, wv, &w.names, w.n_p, hi));
            let bit_e = occur::occ(cx, e, &w.names, w.n_p, hi);
            assert_eq!(nf, if bit_e { wv } else { e });
            let (wi, nfi) = (cx.e(wv), cx.e(nf));
            fixed(cx, 0)
                .n("w", wi)
                .n("hn", hn)
                .n("bit_e", u64::from(bit_e))
                .n("nf", nfi)
                .keyed(cx, "np-walk-const");
            0
        }
        // `WalkAt.pi`
        WalkAt::Pi { m, nb, hw, hb } => {
            let Expr::ForallE(a, b) = e else {
                panic!("WalkAt.pi at a term that is no Π")
            };
            let hh = infer::head_normal(cx, 1, 0, e, e, hw);
            assert!(occur::occ(cx, e, &w.names, w.n_p, hi));
            assert!(!occur::occ(cx, a, &w.names, w.n_p, hi));
            assert!(*m < n);
            let fv = expr::fvar(dep, (**a).clone());
            let b2 = shift::inst1(cx, b, &fv, 0);
            let h2 = field(cx, w, *m, wp, dep + 1, kb + 1, &b2, k, nb, hb);
            let abs = shift::abs1(cx, nb, dep, 0);
            assert_eq!(*nf, expr::pi((**a).clone(), abs.clone()));
            let f = [
                cx.e(a),
                cx.e(b),
                cx.e(&fv),
                cx.e(&b2),
                cx.e(nb),
                cx.e(&abs),
                cx.e(nf),
            ];
            let h = h2 + 1;
            fixed(cx, h)
                .n("a", f[0])
                .n("b", f[1])
                .n("hh", hh)
                .n("fv", f[2])
                .n("b_prime", f[3])
                .n("h_prime", h2)
                .n("m", *m)
                .n("code", code(k))
                .n("nb", f[4])
                .n("abs", f[5])
                .n("nf", f[6])
                .keyed(cx, "np-walk-pi");
            h
        }
        // `WalkAt.hole`
        WalkAt::Hole { w: wv, hw } => {
            assert!(n >= 1 && nf == wv);
            let hh = infer::head_normal(cx, 1, 0, e, wv, hw);
            assert!(occur::occ(cx, wv, &w.names, w.n_p, hi));
            let (head, args) = main::spine(cx, wv);
            let Expr::FVar(i, ty) = expr::get_app_fn(wv) else {
                panic!("WalkAt.hole at a head that is no variable")
            };
            assert!(w.n_p <= *i && *i < w.hi0);
            let t = *i - w.n_p;
            let mem = header::mem(cx, t as usize);
            let argse = expr::get_app_args(wv);
            assert!(!occur::occ_any(cx, &argse, &w.names, w.n_p, hi, 0));
            let c = if kb == 0 { 1 } else { 2 };
            assert_eq!(code(k), c + 8 * t);
            let (wi, tyi) = (cx.e(wv), cx.e(ty));
            fixed(cx, 0)
                .n("w", wi)
                .n("hh", hh)
                .n("head", head)
                .n("args", args)
                .n("i", *i)
                .n("ty", tyi)
                .n("mem_slot", mem[0])
                .n("mem_n_idx", mem[1])
                .n("mem_n_ctors", mem[2])
                .n("mem_ty", mem[3])
                .n("mem_ty_r", mem[4])
                .keyed(cx, "np-walk-hole");
            0
        }
        // `WalkAt.frameHole`
        WalkAt::FrameHole { w: wv, hw } => {
            assert!(n >= 1 && nf == wv && *k == NestFieldKind::InProgress);
            let hh = infer::head_normal(cx, 1, 0, e, wv, hw);
            assert!(occur::occ(cx, wv, &w.names, w.n_p, hi));
            let (head, args) = main::spine(cx, wv);
            let Expr::FVar(i, ty) = expr::get_app_fn(wv) else {
                panic!("WalkAt.frameHole at a head that is no variable")
            };
            assert!(w.hi0 <= *i && *i < hi);
            let phi = ids(cx, &wp.ph);
            let hv = main::get(cx, &phi, (*i - w.hi0) as usize);
            let Expr::FVar(hidx, hty) = &wp.ph[(*i - w.hi0) as usize] else {
                panic!("a hole that is no variable")
            };
            let (pds, pres) = tele::pi_all(cx, hty);
            let argse = expr::get_app_args(wv);
            assert!(!occur::occ_any(cx, &argse, &w.names, w.n_p, hi, 0));
            assert_eq!(argse.len(), pds.len());
            let f = [cx.e(wv), cx.e(ty), cx.e(hty), cx.es(&pds), cx.e(&pres)];
            fixed(cx, 0)
                .n("w", f[0])
                .n("hh", hh)
                .n("head", head)
                .n("args", args)
                .n("i", *i)
                .n("ty", f[1])
                .n("hv", hv)
                .n("hidx", *hidx)
                .n("hty", f[2])
                .n("pn", len(pds.len()))
                .n("pds", f[3])
                .n("pres", f[4])
                .keyed(cx, "np-walk-frame-hole");
            0
        }
        // `WalkAt.cont`
        WalkAt::Cont {
            m,
            w: wv,
            n_i,
            cty,
            grp,
            literal,
            hw,
            hfr,
        } => {
            assert!(nf == wv && *k == NestFieldKind::Nested(kb != 0));
            let by_let = *literal == ContLiteral::Let;
            let mut extra: Vec<(String, u64)> = vec![];
            // `literal`
            let lit = if by_let {
                let Expr::LetE(lty, v, bz) = e else {
                    panic!("WalkAt.cont's let disjunct at a term that is no let")
                };
                assert!(wp.act.is_empty() && **bz == Expr::BVar(0));
                let f = [cx.e(lty), cx.e(v), cx.e(bz)];
                for (k, v) in ["lty", "v", "bz"].iter().zip(f) {
                    extra.push((k.to_string(), v));
                }
                &**v
            } else {
                e
            };
            let (hd, xargs) = main::spine(cx, lit);
            let hh = infer::head_normal(cx, 1, 0, e, wv, hw);
            assert!(occur::occ(cx, wv, &w.names, w.n_p, hi));
            let (head, args) = main::spine(cx, wv);
            let Expr::Const(c, us) = expr::get_app_fn(wv) else {
                panic!("WalkAt.cont at a head that is no constant")
            };
            assert!(matches!(expr::get_app_fn(lit), Expr::Const(c2, us2) if c2 == c && us2 == us));
            assert!(!apps::member(cx, *c, &w.names));
            let (n_pc, _, cs) = container_res(cx, *c);
            let argse = expr::get_app_args(wv);
            assert_eq!(len(argse.len()), n_pc + n_i);
            let argi = ids(cx, &argse);
            let idx = tele::drop_l(cx, &argi, n_pc);
            let np = n_pc as usize;
            assert!(!occur::occ_any(cx, &argse[np..], &w.names, w.n_p, hi, 0));
            let dsi = tele::take(cx, &argi, n_pc);
            let ds = argse[..np].to_vec();
            occur::scope_a(cx, &ds, hi, 0);
            occur::wsc_a(cx, &ds, hi, 0);
            let pke: Vec<Expr> = wp.prog.iter().rev().map(|h| key_term(&h.key)).collect();
            prog_scoped(cx, &pke, hi, 0);
            inst_lit(cx, w, hi, *c, us, &ds, *n_i, cty);
            let key = NestKey {
                cname: *c,
                lvls: us.clone(),
                ds: ds.clone(),
            };
            let keyt = main::apps(cx, head, &argi[..np]);
            let acte: Vec<Expr> = wp.act.iter().map(key_term).collect();
            not_in(cx, &acte, &key_term(&key), 0);
            assert_eq!(grp[0].0, *c);
            let (gne, gte) = grp_terms(grp);
            let gni = ids(cx, &gne);
            let g0 = main::get(cx, &gni, 0);
            assert!(*m < n);
            let flat = fvb_all(cx, &ds, w.hi0, 0);
            assert_eq!(flat, ds.iter().all(|x| expr::fvar_b(x) <= w.hi0));
            let stack = pos::nest_walk_stack(&w.ctx, &wp.prog, &ds);
            let inner = Wp {
                act: wp.act.clone(),
                ph: if flat { vec![] } else { wp.ph.clone() },
                prog: stack,
            };
            let h2 = frame(cx, w, *m, &inner, us, &ds, grp, hfr);
            if flat {
                let nil = cx.ea(&[]);
                extra.push(("nil".to_string(), nil));
            }
            let rule = format!(
                "np-walk-cont-{}-{}",
                if by_let { "let" } else { "app" },
                if flat { "flat" } else { "stack" }
            );
            let f = [
                cx.e(wv),
                cx.slot(*c),
                cx.ls(us),
                cx.e(cty),
                cx.es(&gne),
                cx.es(&gte),
            ];
            let h = h2 + 1;
            fixed(cx, h)
                .all(extra)
                .n("w", f[0])
                .n("hh", hh)
                .n("hd", hd)
                .n("xargs", xargs)
                .n("c", f[1])
                .n("us", f[2])
                .n("head", head)
                .n("args", args)
                .n("n_pc", n_pc)
                .n("cs", cs)
                .n("n_i", *n_i)
                .n("ds", dsi)
                .n("idx", idx)
                .n("cty", f[3])
                .n("keyt", keyt)
                .n("g_n", f[4])
                .n("g_t", f[5])
                .n("g0", g0)
                .n("h_prime", h2)
                .n("m", *m)
                .keyed(cx, &rule);
            h
        }
        _ => panic!("a field judgment with a tree of another judgment"),
    }
}

/// The group's names `const(c, [])` and types.
fn grp_terms(grp: &[(Name, Expr)]) -> (Vec<Expr>, Vec<Expr>) {
    (
        grp.iter().map(|(c, _)| expr::cnst(*c, vec![])).collect(),
        grp.iter().map(|(_, ty)| ty.clone()).collect(),
    )
}

/// `NpWalkFrame(K, h, n, act, pK, pH, pB, us, ds, gN, gT)`: `WalkAt n (frame act prog us ds grp)`
/// (`WalkAt.frame`); returns `h`.
#[allow(clippy::too_many_arguments)]
fn frame(
    cx: &mut Cx,
    w: &W,
    n: Nat,
    wp: &Wp,
    us: &[Level],
    ds: &[Expr],
    grp: &[(Name, Expr)],
    t: &WalkAt,
) -> u64 {
    let WalkAt::Frame { m, entries, hwalk } = t else {
        panic!("a frame judgment with a tree of another judgment")
    };
    let hi = w.hi(wp);
    let (gne, gte) = grp_terms(grp);
    let gni = ids(cx, &gne);
    let head = grp[0].0;
    let g0 = main::get(cx, &gni, 0);
    assert!(!apps::member(cx, head, &w.names));
    let (n_pc0, _, cs0) = container_res(cx, head);
    assert_eq!(n_pc0, len(ds.len()));
    grp_check(cx, w, hi, us, ds, grp, entries);
    let vi = view::ind(cx, head);
    let all = ind_all(cx, head);
    let bs = mates(cx, head, &all);
    let bsi = names_ids(cx, &bs);
    let bsa = cx.ea(&bsi);
    let ed = main::reverse(cx, &bsi);
    let edn: Vec<Name> = bs.iter().rev().copied().collect();
    assert_eq!(edn, pos::erase_dups(&all));
    let (mates, matesi) = filter_ne(cx, &edn, head, 0);
    let mut expected = vec![head];
    expected.extend(mates);
    assert_eq!(expected, grp.iter().map(|p| p.0).collect::<Vec<_>>());
    let nil = cx.ea(&[]);
    let single = cx.ea(&[g0]);
    let matesv = names_ids(cx, &expected[1..]);
    let gn = main::concat(cx, &[g0], &matesv);
    debug_assert_eq!(gn, cx.ea(&gni));
    let names: Vec<Name> = grp.iter().map(|p| p.0).collect();
    let (gcs, cs) = group_ctors(cx, w, len(ds.len()), &names, 0);
    // `grpHoles`: `NpMap` op 12, read at the empty level array (op 12 reads none).
    let holes_e = shift::map(cx, shift::Op::Hole { hi }, &gte);
    assert_eq!(holes_e, pos::grp_holes(hi, grp));
    let holes = cx.es(&holes_e);
    let lnil = cx.la(&[]);
    let (keys, bases) = grp_news(cx, hi, us, ds, grp, 0, holes);
    let keysv = ids(
        cx,
        &pos::grp_keys(us, ds, grp)
            .iter()
            .map(key_term)
            .collect::<Vec<_>>(),
    );
    let basesv: Vec<Id> = (0..grp.len()).map(|_| cx.e(&expr::bvar(hi))).collect();
    let holesv = ids(cx, &holes_e);
    let actv = ids(cx, &wp.act.iter().map(key_term).collect::<Vec<_>>());
    let pkv = ids(
        cx,
        &wp.prog
            .iter()
            .rev()
            .map(|h| key_term(&h.key))
            .collect::<Vec<_>>(),
    );
    let phv = ids(cx, &wp.ph);
    let pbv = ids(
        cx,
        &wp.prog
            .iter()
            .rev()
            .map(|h| expr::bvar(h.base))
            .collect::<Vec<_>>(),
    );
    let act2 = main::concat(cx, &keysv, &actv);
    let pk2 = main::concat(cx, &pkv, &keysv);
    let ph2 = main::concat(cx, &phv, &holesv);
    let pb2 = main::concat(cx, &pbv, &basesv);
    assert!(*m <= n);
    let mut news: Vec<NestHole> = pos::grp_news(us, ds, hi, grp).into_iter().rev().collect();
    news.extend(wp.prog.iter().cloned());
    let mut act_keys = pos::grp_keys(us, ds, grp);
    act_keys.extend(wp.act.iter().cloned());
    let mut ph_next = wp.ph.clone();
    ph_next.extend(holes_e.iter().cloned());
    let inner = Wp {
        act: act_keys,
        prog: news,
        ph: ph_next,
    };
    debug_assert_eq!(wp_ids(cx, &inner), [act2, pk2, ph2, pb2]);
    let h2 = ctors(
        cx,
        w,
        *m,
        &inner,
        hi + len(grp.len()),
        us,
        ds,
        &gne,
        &holes_e,
        &gcs,
        cs,
        0,
        hwalk,
    );
    let h = h2 + 1;
    let f = [
        cx.ls(us),
        cx.es(ds),
        cx.es(&gne),
        cx.es(&gte),
        cx.slot(head),
    ];
    let ctx = ctx_fields(cx);
    wp_row(cx, h, n, wp)
        .all(ctx)
        .n("us", f[0])
        .n("ds", f[1])
        .n("g_n", f[2])
        .n("g_t", f[3])
        .n("g0", g0)
        .n("hc", f[4])
        .n("v_arity", vi.arity)
        .n("v_ty", vi.ty)
        .n("v_nparams", vi.nparams)
        .n("v_n_idx", vi.n_idx)
        .n("all", vi.all)
        .n("v_ctors", vi.ctors)
        .n("bs", bsa)
        .n("ed", ed)
        .n("cs0", cs0)
        .n("nil", nil)
        .n("single", single)
        .n("mates", matesi)
        .n("cs", cs)
        .n("keys", keys)
        .n("holes", holes)
        .n("bases", bases)
        .n("act_prime", act2)
        .n("p_k_prime", pk2)
        .n("p_h_prime", ph2)
        .n("p_b_prime", pb2)
        .n("h_prime", h2)
        .n("m", *m)
        .n("lnil", lnil)
        .keyed(cx, "np-walk-frame");
    h
}

/// The names as constants `const(c, [])`.
fn names_ids(cx: &mut Cx, ns: &[Name]) -> Vec<Id> {
    let nil = cx.la(&[]);
    ns.iter()
        .map(|n| {
            let s = cx.slot(*n);
            cx.cnst(s, nil)
        })
        .collect()
}

/// `caps.all` of the inductive `c` of the source view.
fn ind_all(cx: &Cx, c: Name) -> Vec<Name> {
    match cx.view(0).find(c) {
        Some(ConstantInfo::IndInfo(_, caps)) => caps.all,
        _ => panic!("{c} is no inductive of the source view"),
    }
}

/// `NpWalkCtors(K, h, n, act, pK, pH, pB, hi, us, ds, names, holes, cs, from)`: `WalkAt n (ctors
/// act prog hi us ds names holes (cs.drop from))`; returns `h`.
#[allow(clippy::too_many_arguments)]
fn ctors(
    cx: &mut Cx,
    w: &W,
    n: Nat,
    wp: &Wp,
    hi: Nat,
    us: &[Level],
    ds: &[Expr],
    names: &[Expr],
    holes: &[Expr],
    cs: &[(ConstantVal, Nat)],
    csi: Id,
    from: usize,
    t: &WalkAt,
) -> u64 {
    let f = [cx.ls(us), cx.es(ds), cx.es(names), cx.es(holes)];
    let fixed = |row: Row| {
        row.n("hi", hi)
            .n("us", f[0])
            .n("ds", f[1])
            .n("cnames", f[2])
            .n("holes", f[3])
            .n("cs", csi)
            .n("from", len(from))
    };
    match t {
        // `WalkAt.ctorsNil`
        WalkAt::CtorsNil => {
            assert_eq!(from, cs.len());
            let row = wp_row(cx, 0, n, wp);
            fixed(row).keyed(cx, "np-walk-ctors-nil");
            0
        }
        // `WalkAt.ctorsCons`
        WalkAt::CtorsCons {
            m1,
            m2,
            sv,
            ks,
            nds,
            cur,
            hty,
            hrow,
            htele,
            hrest,
        } => {
            let (cv, n_f) = &cs[from];
            let kn = cv.name;
            let lnil = cx.la(&[]);
            let csv: Vec<Id> = cs
                .iter()
                .map(|(c, _)| {
                    let s = cx.slot(c.name);
                    cx.cnst(s, lnil)
                })
                .collect();
            let x = main::get(cx, &csv, from);
            let (fcv, f_np) = view::fctor(cx, kn);
            let f_ty = cx.e_in(&fcv.ty, &fcv.level_params);
            let ti = shift::linst(cx, &fcv.level_params, &fcv.ty, us);
            let crest_e = crest(cx, names, us, ds, holes, &ti);
            let ssv = expr::sort(sv.clone());
            let hinf = infer::infer(cx, 1, hi, &crest_e, &ssv, hty);
            let row_nf = pos::nest_ctor_nf(&w.ctx, &wp.prog, hi, us, ds, cv, nds, cur);
            let (rds, rty) = ctor_nf(cx, w, wp, hi, us, ds, kn, nds, cur);
            assert_eq!((&rds, &rty), (&row_nf.ds, &row_nf.ty));
            select::row(cx, &row_nf, hrow);
            assert!(*m1 <= n && *m2 <= n);
            let h1 = tele_walk(cx, w, *m1, wp, hi, *n_f, 0, &crest_e, ks, nds, cur, htele);
            u4(cx, hi, ks, nds, cur, 0);
            let (rhead, rargs) = main::spine(cx, cur);
            assert!(pos::nest_res_head(cur));
            let curargs = expr::get_app_args(cur);
            assert!(!occur::occ_any(cx, &curargs, &w.names, w.n_p, hi, 0));
            let h2 = ctors(
                cx,
                w,
                *m2,
                wp,
                hi,
                us,
                ds,
                names,
                holes,
                cs,
                csi,
                from + 1,
                hrest,
            );
            let h = next(&[h1, h2]);
            let ksv: Vec<Expr> = ks.iter().map(|k| expr::bvar(code(k))).collect();
            let g = [
                cx.slot(kn),
                f_ty,
                cx.e(&ti),
                cx.e(&crest_e),
                cx.l(sv),
                cx.e(&ssv),
                cx.es(&rds),
                cx.e(&rty),
                cx.es(&ksv),
                cx.es(nds),
                cx.e(cur),
            ];
            let ctx = ctx_fields(cx);
            let row = wp_row(cx, h, n, wp).all(ctx);
            fixed(row)
                .n("x", x)
                .n("k", g[0])
                .n("f_arity", len(fcv.level_params.len()))
                .n("f_ty", g[1])
                .n("f_np", f_np)
                .n("nf", *n_f)
                .n("ti", g[2])
                .n("crest", g[3])
                .n("hinf", hinf)
                .n("sv", g[4])
                .n("ssv", g[5])
                .n("rds", g[6])
                .n("rty", g[7])
                .n("ks", g[8])
                .n("nds", g[9])
                .n("cur", g[10])
                .n("rhead", rhead)
                .n("rargs", rargs)
                .n("h1", h1)
                .n("m1", *m1)
                .n("h2", h2)
                .n("m2", *m2)
                .keyed(cx, "np-walk-ctors-cons");
            h
        }
        _ => panic!("a ctors judgment with a tree of another judgment"),
    }
}

/// `NpWalkTele(K, h, n, act, pK, pH, pB, base, nF, j, cur, ks, nds, res)`: `WalkAt n (tele act
/// prog base nF j cur ks nds res)`; returns `h`.
#[allow(clippy::too_many_arguments)]
fn tele_walk(
    cx: &mut Cx,
    w: &W,
    n: Nat,
    wp: &Wp,
    base: Nat,
    n_f: Nat,
    j: Nat,
    cur: &Expr,
    ks: &[NestFieldKind],
    nds: &[Expr],
    res: &Expr,
    t: &WalkAt,
) -> u64 {
    let ksv: Vec<Expr> = ks.iter().map(|k| expr::bvar(code(k))).collect();
    let f = [cx.e(cur), cx.es(&ksv), cx.es(nds)];
    match t {
        // `WalkAt.teleNil`
        WalkAt::TeleNil => {
            assert!(n_f == 0 && ks.is_empty() && nds.is_empty() && cur == res);
            wp_row(cx, 0, n, wp)
                .n("base", base)
                .n("n_f", 0)
                .n("j", j)
                .n("cur", f[0])
                .n("ks", f[1])
                .n("nds", f[2])
                .keyed(cx, "np-walk-tele-nil");
            0
        }
        // `WalkAt.teleCons`
        WalkAt::TeleCons { m1, m3, ha, hb } => {
            let Expr::ForallE(a, b) = cur else {
                panic!("WalkAt.teleCons at a term that is no Π")
            };
            assert!(n_f >= 1 && *m1 <= n && *m3 <= n);
            let h1 = field(cx, w, *m1, wp, base + j, 0, a, &ks[0], &nds[0], ha);
            let fv = expr::fvar(base + j, (**a).clone());
            let b2 = shift::inst1(cx, b, &fv, 0);
            let h3 = tele_walk(
                cx,
                w,
                *m3,
                wp,
                base,
                n_f - 1,
                j + 1,
                &b2,
                &ks[1..],
                &nds[1..],
                res,
                hb,
            );
            let kc = expr::bvar(code(&ks[0]));
            let kci = cx.e(&kc);
            let ndi = cx.e(&nds[0]);
            let ks_rest = ids(cx, &ksv[1..]);
            let nds_rest = ids(cx, &nds[1..]);
            let sk_all = main::concat(cx, &[kci], &ks_rest);
            let sn_all = main::concat(cx, &[ndi], &nds_rest);
            debug_assert_eq!([sk_all, sn_all], [f[1], f[2]]);
            let g = [
                cx.e(a),
                cx.e(b),
                cx.e(&fv),
                cx.e(&b2),
                cx.ea(&ks_rest),
                cx.ea(&nds_rest),
                cx.e(res),
                cx.ea(&[]),
                cx.ea(&[kci]),
                cx.ea(&[ndi]),
            ];
            let h = next(&[h1, h3]);
            wp_row(cx, h, n, wp)
                .n("base", base)
                .n("n_rest", n_f - 1)
                .n("j", j)
                .n("cur", f[0])
                .n("a", g[0])
                .n("b", g[1])
                .n("code", code(&ks[0]))
                .n("nd", ndi)
                .n("h1", h1)
                .n("m1", *m1)
                .n("fv", g[2])
                .n("b_prime", g[3])
                .n("h3", h3)
                .n("m3", *m3)
                .n("ks_rest", g[4])
                .n("nds_rest", g[5])
                .n("res", g[6])
                .n("kc", kci)
                .n("nil", g[7])
                .n("sk", g[8])
                .n("sn", g[9])
                .n("ks", f[1])
                .n("nds", f[2])
                .keyed(cx, "np-walk-tele-cons");
            h
        }
        _ => panic!("a tele judgment with a tree of another judgment"),
    }
}

// The walk's list relations.

/// `NpNotIn(K, act, key, j)`: `key ∉ act.drop j`, entry by entry (`NpNeq`).
fn not_in(cx: &mut Cx, act: &[Expr], key: &Expr, j: usize) {
    let (acti, keyi) = (cx.es(act), cx.e(key));
    let row = Row::new().n("act", acti).n("key", keyi).n("j", len(j));
    if j == act.len() {
        return row.keyed(cx, "np-walk-notin-nil");
    }
    let av = ids(cx, act);
    let x = main::get(cx, &av, j);
    occur::neq(cx, key, &act[j]);
    not_in(cx, act, key, j + 1);
    row.n("x", x).keyed(cx, "np-walk-notin-cons");
}

/// `NpProgScoped(K, pK, d, j)`: every key of `pK.drop j` has `WScoped d` parameters.
fn prog_scoped(cx: &mut Cx, pk: &[Expr], d: Nat, j: usize) {
    let pki = cx.es(pk);
    let row = Row::new().n("p_k", pki).n("d", d).n("j", len(j));
    if j == pk.len() {
        return row.keyed(cx, "np-walk-progscoped-nil");
    }
    let pv = ids(cx, pk);
    let kt = main::get(cx, &pv, j);
    let (head, args) = main::spine(cx, &pk[j]);
    occur::wsc_a(cx, &expr::get_app_args(&pk[j]), d, 0);
    prog_scoped(cx, pk, d, j + 1);
    row.n("kt", kt)
        .n("head", head)
        .n("args", args)
        .keyed(cx, "np-walk-progscoped-cons");
}

/// `NpFvbAll(xs, d, j, res)`: `(xs.drop j).all (·.fvarB ≤ d) = res`; returns `res`.
fn fvb_all(cx: &mut Cx, xs: &[Expr], d: Nat, j: usize) -> bool {
    let xsi = cx.es(xs);
    let row = Row::new().n("xs", xsi).n("d", d).n("j", len(j));
    if j == xs.len() {
        row.n("res", 1).row(cx, "np-walk-fvball-nil");
        return true;
    }
    let xv = ids(cx, xs);
    let a = main::get(cx, &xv, j);
    let rest = fvb_all(cx, xs, d, j + 1);
    let res = expr::fvar_b(&xs[j]) <= d && rest;
    row.n("res", u64::from(res))
        .n("a", a)
        .n("res_prime", u64::from(rest))
        .row(cx, "np-walk-fvball-cons");
    res
}

/// `NpGrpCheck(K, hiP, us, ds, gN, gT, 0)`: `hnd`, `hinst`, `hblk` and `hkty` for every member of
/// the group, from the end.
#[allow(clippy::too_many_arguments)]
fn grp_check(
    cx: &mut Cx,
    w: &W,
    hi_p: Nat,
    us: &[Level],
    ds: &[Expr],
    grp: &[(Name, Expr)],
    entries: &[(Nat, SpineAt)],
) {
    assert_eq!(entries.len(), grp.len());
    let (gne, gte) = grp_terms(grp);
    let f = [cx.ls(us), cx.es(ds), cx.es(&gne), cx.es(&gte)];
    let fixed = |j: usize| {
        Row::new()
            .n("hi_p", hi_p)
            .n("us", f[0])
            .n("ds", f[1])
            .n("g_n", f[2])
            .n("g_t", f[3])
            .n("j", len(j))
    };
    fixed(grp.len()).keyed(cx, "np-walk-grpcheck-nil");
    let gni = ids(cx, &gne);
    let gti = ids(cx, &gte);
    for j in (0..grp.len()).rev() {
        let (cj, tj) = (&grp[j].0, &grp[j].1);
        let gj = main::get(cx, &gni, j);
        let tji = main::get(cx, &gti, j);
        let tl = tele::drop_l(cx, &gni, len(j + 1));
        assert!(!apps::member(cx, *cj, &gne[j + 1..]));
        let (n_i, spine) = &entries[j];
        inst_lit(cx, w, hi_p, *cj, us, ds, *n_i, tj);
        key_at(cx, hi_p, *cj, us, ds, spine);
        let cji = cx.slot(*cj);
        let row = fixed(j)
            .n("gj", gj)
            .n("cj", cji)
            .n("tj", tji)
            .n("n_i", *n_i)
            .n("tl", tl);
        if j == 0 {
            row.keyed(cx, "np-walk-grpcheck-step-head");
        } else {
            let head = grp[0].0;
            let g0 = main::get(cx, &gni, 0);
            let vi = view::ind(cx, head);
            let all = ind_all(cx, head);
            let alle: Vec<Expr> = all.iter().map(|n| expr::cnst(*n, vec![])).collect();
            assert!(apps::member(cx, *cj, &alle));
            let hc = cx.slot(head);
            row.n("g0", g0)
                .n("hc", hc)
                .n("v_arity", vi.arity)
                .n("v_ty", vi.ty)
                .n("v_nparams", vi.nparams)
                .n("v_n_idx", vi.n_idx)
                .n("all", vi.all)
                .n("v_ctors", vi.ctors)
                .keyed(cx, "np-walk-grpcheck-step-tail");
        }
    }
}

/// `NpGrpNews(K, hiP, us, ds, gN, gT, j, keys, holes, bases)`: `grpKeys`/`grpNews` of `grp.drop
/// j` by `List.map`'s equations, `holes` carried; returns `(keys, bases)`.
#[allow(clippy::too_many_arguments)]
fn grp_news(
    cx: &mut Cx,
    hi_p: Nat,
    us: &[Level],
    ds: &[Expr],
    grp: &[(Name, Expr)],
    j: usize,
    holes: Id,
) -> (Id, Id) {
    let (gne, gte) = grp_terms(grp);
    let f = [cx.ls(us), cx.es(ds), cx.es(&gne), cx.es(&gte)];
    let keys_e: Vec<Expr> = pos::grp_keys(us, ds, &grp[j..])
        .iter()
        .map(key_term)
        .collect();
    let keysv = ids(cx, &keys_e);
    let basev: Vec<Id> = (j..grp.len()).map(|_| cx.e(&expr::bvar(hi_p))).collect();
    let (keys, bases) = (cx.ea(&keysv), cx.ea(&basev));
    let row = Row::new()
        .n("hi_p", hi_p)
        .n("us", f[0])
        .n("ds", f[1])
        .n("g_n", f[2])
        .n("g_t", f[3])
        .n("j", len(j))
        .n("keys", keys)
        .n("holes", holes)
        .n("bases", bases);
    if j == grp.len() {
        row.keyed(cx, "np-walk-grpnews-nil");
        return (keys, bases);
    }
    let (k2, b2) = grp_news(cx, hi_p, us, ds, grp, j + 1, holes);
    let gni = ids(cx, &gne);
    let gj = main::get(cx, &gni, j);
    let cu = expr::cnst(grp[j].0, us.to_vec());
    let cui = cx.e(&cu);
    let dsv = ids(cx, ds);
    let kt = main::apps(cx, cui, &dsv);
    let base = cx.e(&expr::bvar(hi_p));
    let nil = cx.ea(&[]);
    let (sk, sb) = (cx.ea(&[kt]), cx.ea(&[base]));
    let kc = main::concat(cx, &[kt], &keysv[1..]);
    let bc = main::concat(cx, &[base], &basev[1..]);
    debug_assert_eq!([kc, bc], [keys, bases]);
    let cj = cx.slot(grp[j].0);
    row.n("gj", gj)
        .n("cj", cj)
        .n("cu", cui)
        .n("kt", kt)
        .n("base", base)
        .n("nil", nil)
        .n("sk", sk)
        .n("sb", sb)
        .n("keys_prime", k2)
        .n("bases_prime", b2)
        .keyed(cx, "np-walk-grpnews-cons");
    (keys, bases)
}

/// `NpU4(K, hi, ks, nds, cur, 0)`: `hu4` for every field, from the end.
fn u4(cx: &mut Cx, hi: Nat, ks: &[NestFieldKind], nds: &[Expr], cur: &Expr, i0: usize) {
    let ksv: Vec<Expr> = ks.iter().map(|k| expr::bvar(code(k))).collect();
    let f = [cx.es(&ksv), cx.es(nds), cx.e(cur)];
    let fixed = |i: usize| {
        Row::new()
            .n("hi", hi)
            .n("ks", f[0])
            .n("nds", f[1])
            .n("cur", f[2])
            .n("i", len(i))
    };
    fixed(ks.len()).keyed(cx, "np-walk-u4-nil");
    let kv = ids(cx, &ksv);
    for i in (i0..ks.len()).rev() {
        let kc = main::get(cx, &kv, i);
        let row = fixed(i).n("kc", kc);
        let c = code(&ks[i]);
        if c == 0 {
            row.keyed(cx, "np-walk-u4-ord");
            continue;
        }
        let ct = shift::close(cx, false, nds, hi, cur);
        let cti = cx.e(&ct);
        let row = row.n("code", c).n("ct", cti);
        match tele::strip(cx, false, &ct, len(i + 1)) {
            // `| some (_, rest) => rest.hasLooseBVarB 0`
            Some((sds, sbody)) => {
                assert!(!occur::b_occ(cx, &sbody, 0));
                let g = [cx.es(&sds), cx.e(&sbody)];
                row.n("sds", g[0])
                    .n("sbody", g[1])
                    .keyed(cx, "np-walk-u4-rec");
            }
            // `| none => false`
            None => {
                let (pds, pres) = tele::pi_all(cx, &ct);
                assert!(len(pds.len()) < len(i + 1));
                let g = [cx.es(&pds), cx.e(&pres)];
                row.n("pn", len(pds.len()))
                    .n("pds", g[0])
                    .n("pres", g[1])
                    .keyed(cx, "np-walk-u4-rec-short");
            }
        }
    }
}

// InstLit and KeyAt.

/// The source view's inductive `c` as `InstLit`/`KeyAt` read it (`family_at`): its `NpViewInd`
/// fields and its `NpPiAll` (raw); returns the record.
fn family_at(cx: &mut Cx, c: Name, us: &[Level]) -> (Row, ConstantVal) {
    let vi = view::ind(cx, c);
    let cv = vi.cv.clone();
    assert_eq!(us.len(), cv.level_params.len());
    let (fpds, fres, fs) = cx.raw_in(&cv.level_params, |cx| {
        let (ds, res) = tele::pi_all(cx, &cv.ty);
        let fs = cx.l(sort_level(&res));
        (cx.es(&ds), cx.e(&res), (fs, len(ds.len())))
    });
    let row = Row::new()
        .n("arity", vi.arity)
        .n("ty", vi.ty)
        .n("nparams", vi.nparams)
        .n("n_idx", vi.n_idx)
        .n("all", vi.all)
        .n("ctors", vi.ctors)
        .n("fpn", fs.1)
        .n("fpds", fpds)
        .n("fres", fres)
        .n("fs", fs.0);
    (row, cv)
}

/// `NpInstLit(K, hi, c, us, ds, nI, cty)`: `InstLit ctx hi ⟨c, us, ds⟩ nI cty`.
#[allow(clippy::too_many_arguments)]
fn inst_lit(cx: &mut Cx, w: &W, hi: Nat, c: Name, us: &[Level], ds: &[Expr], n_i: Nat, cty: &Expr) {
    let f = [cx.slot(c), cx.ls(us), cx.es(ds), cx.e(cty)];
    if !cx.first("NpInstLit", &[hi, f[0], f[1], f[2], n_i, f[3]]) {
        return;
    }
    let (row, cv) = family_at(cx, c, us);
    let (sds, sbody) = cx.raw_in(&cv.level_params, |cx| {
        let (sds, sbody) = tele::strip(cx, false, &cv.ty, len(ds.len()))
            .expect("InstLit: the former has the key's parameters");
        (cx.es(&sds), cx.e(&sbody))
    });
    let ti = shift::linst(cx, &cv.level_params, &cv.ty, us);
    let got = tele::inst_pis(cx, ds, &ti);
    assert_eq!(got.as_ref(), Some(cty));
    let (bs, cres) = tele::pi_all(cx, cty);
    assert_eq!(len(bs.len()), n_i);
    let s = sort_level(&cres).clone();
    inst_bind(cx, w, hi, &bs, 0);
    assert_eq!(level::cl_eq(cx, &s, &w.ctx.sort), Some(true));
    let g = [cx.e(&ti), cx.es(&bs), cx.e(&cres), cx.l(&s)];
    let ctx = ctx_fields(cx);
    row.all(ctx)
        .n("hi", hi)
        .n("c", f[0])
        .n("us", f[1])
        .n("ds", f[2])
        .n("n_i", n_i)
        .n("cty", f[3])
        .n("sds", sds)
        .n("sbody", sbody)
        .n("ti", g[0])
        .n("bs", g[1])
        .n("cres", g[2])
        .n("s", g[3])
        .keyed(cx, "np-walk-instlit");
}

/// `NpInstBind(K, hi, bs, i)`: no binder `≥ i` has a nested occurrence.
fn inst_bind(cx: &mut Cx, w: &W, hi: Nat, bs: &[Expr], i: usize) {
    let bsi = cx.es(bs);
    let row = Row::new().n("hi", hi).n("bs", bsi).n("i", len(i));
    if i == bs.len() {
        return row.keyed(cx, "np-walk-instbind-nil");
    }
    let bv = ids(cx, bs);
    let x = main::get(cx, &bv, i);
    assert!(!occur::occ(cx, &bs[i], &w.names, w.n_p, hi));
    inst_bind(cx, w, hi, bs, i + 1);
    let ctx = ctx_fields(cx);
    row.all(ctx).n("x", x).keyed(cx, "np-walk-instbind-step");
}

/// `NpKeyAt(K, d, c, us, ds)`: `KeyAt … d c us ds`.
fn key_at(cx: &mut Cx, d: Nat, c: Name, us: &[Level], ds: &[Expr], t: &SpineAt) {
    let (row, cv) = family_at(cx, c, us);
    let ti = shift::linst(cx, &cv.level_params, &cv.ty, us);
    let hs = infer::spine(cx, 1, d, &ti, ds, 0, t);
    let f = [cx.slot(c), cx.ls(us), cx.es(ds), cx.e(&ti)];
    row.n("d", d)
        .n("c", f[0])
        .n("us", f[1])
        .n("ds", f[2])
        .n("ti", f[3])
        .n("hs", hs)
        .keyed(cx, "np-walk-keyat");
}

// Containers.

/// `NpCtorEntry(K, C, k, ok, nPc, nF)`: `nestCtorEntry C (ctx.find? k)` over the source view, one
/// row per case; returns `some (nPc, nF)`.
pub fn ctor_entry(cx: &mut Cx, container: Name, k: Name) -> Option<(Nat, Nat)> {
    let find = pos::env_find(cx.view(0));
    let want = find(k).and_then(|ci| pos::nest_ctor_entry(container, &ci));
    let want = want.map(|(_, np, nf)| (np, nf));
    let (cs, ks) = (cx.slot(container), cx.slot(k));
    if !cx.first("NpCtorEntry", &[cs, ks]) {
        return want;
    }
    let row = Row::new().n("container", cs).n("k", ks);
    let Some(ConstantInfo::CtorInfo(..)) = find(k) else {
        // `| _ => none`
        view::not(cx, k, 2);
        row.keyed(cx, "np-walk-entry-none-kind");
        return want;
    };
    let (f, ci) = walk_reads::view_ctor(cx, k);
    let ConstantInfo::CtorInfo(cv, np, nf, _) = ci else {
        unreachable!()
    };
    let row = row
        .n("arity", f[0])
        .n("ty", f[1])
        .n("np", f[2])
        .n("nf", f[3])
        .n("parent", f[4]);
    let ps = cv.level_params.clone();
    let got = cx.raw_in(&ps, |cx| match tele::strip(cx, false, &cv.ty, np + nf) {
        // `| none => none`
        None => {
            let (pds, pres) = tele::pi_all(cx, &cv.ty);
            let g = [cx.es(&pds), cx.e(&pres)];
            row.n("n", len(pds.len()))
                .n("ds", g[0])
                .n("res", g[1])
                .keyed(cx, "np-walk-entry-none-short");
            None
        }
        Some((ds, body)) => {
            let (head, args) = main::spine(cx, &body);
            let g = [cx.es(&ds), cx.e(&body)];
            let row = row
                .n("ds", g[0])
                .n("body", g[1])
                .n("head", head)
                .n("args", args);
            match expr::get_app_fn(&body) {
                Expr::Const(n, _) if *n == container => {
                    row.keyed(cx, "np-walk-entry-ok");
                    Some((np, nf))
                }
                Expr::Const(..) => {
                    row.keyed(cx, "np-walk-entry-none-name");
                    None
                }
                _ => {
                    row.keyed(cx, "np-walk-entry-none-head");
                    None
                }
            }
        }
    });
    assert_eq!(got, want, "NpCtorEntry disagrees with nestCtorEntry");
    got
}

/// `NpContainerRes(K, C, nPc, cs)`: `nestContainer ctx C = some (nPc, cs)` over the source view
/// (core `filterMap`'s suffix equations, then the result's `match`), `cs` the kept constructors as
/// `const(k, [])`; returns `(nPc, names, cs)`.
pub fn container_res(cx: &mut Cx, container: Name) -> (Nat, Vec<Name>, Id) {
    let fe = cx.view(0).clone();
    let (n_pc, kept) = pos::target_ctors_of(&fe, container)
        .unwrap_or_else(|| panic!("{container} is no container"));
    let names: Vec<Name> = kept.iter().map(|(cv, _)| cv.name).collect();
    let namesv = names_ids(cx, &names);
    let csi = cx.ea(&namesv);
    let cslot = cx.slot(container);
    if !cx.first("NpContainerRes", &[cslot]) {
        return (n_pc, names, csi);
    }
    let vi = view::ind(cx, container);
    let Some(ConstantInfo::IndInfo(_, caps)) = fe.find(container) else {
        unreachable!()
    };
    let fixed = || {
        Row::new()
            .n("container", cslot)
            .n("arity", vi.arity)
            .n("ty", vi.ty)
            .n("nparams", vi.nparams)
            .n("n_idx", vi.n_idx)
            .n("all", vi.all)
            .n("ctors", vi.ctors)
    };
    let ctorsv = names_ids(cx, &caps.ctors);
    // `[].filterMap f = []`
    let nil = cx.ea(&[]);
    fixed()
        .n("i", len(caps.ctors.len()))
        .n("acc", nil)
        .keyed(cx, "np-walk-container-nil");
    let (mut acc, mut first): (Vec<Id>, Nat) = (vec![], 0);
    let mut got = vec![];
    for i in (0..caps.ctors.len()).rev() {
        let k = caps.ctors[i];
        let x = main::get(cx, &ctorsv, i);
        let ks = cx.slot(k);
        let rest = cx.ea(&acc);
        match ctor_entry(cx, container, k) {
            // `none => filterMap f as`
            None => {
                fixed()
                    .n("i", len(i))
                    .n("acc", rest)
                    .n("first_pc", first)
                    .n("x", x)
                    .n("k", ks)
                    .keyed(cx, "np-walk-container-skip");
            }
            // `some b => b :: filterMap f as`
            Some((np, nf)) => {
                let lnil = cx.la(&[]);
                let sx = cx.ea(&[x]);
                let out = main::concat(cx, &[x], &acc);
                fixed()
                    .n("i", len(i))
                    .n("acc", out)
                    .n("x", x)
                    .n("k", ks)
                    .n("np", np)
                    .n("nf", nf)
                    .n("entry", x)
                    .n("lnil", lnil)
                    .n("nil", nil)
                    .n("sx", sx)
                    .n("acc_prime", rest)
                    .n("first_pc_prime", first)
                    .keyed(cx, "np-walk-container-keep");
                acc.insert(0, x);
                first = np;
                got.insert(0, k);
            }
        }
    }
    let acci = cx.ea(&acc);
    let row = fixed().n("acc", acci).n("first_pc", first);
    if acc.is_empty() {
        // `| [] => some (caps.nparams, [])`
        assert_eq!(n_pc, caps.nparams);
        row.keyed(cx, "np-walk-container-res-empty");
    } else {
        // `| (_, nPc, _) :: _ => some (nPc, cs.map …)`
        assert_eq!(n_pc, first);
        row.keyed(cx, "np-walk-container-res-some");
    }
    assert_eq!((got, acci), (names.clone(), csi));
    (n_pc, names, csi)
}

/// `NpGroupCtors(K, nPc, names, i, acc)`: `groupCtors ctx nPc (names.drop i) = some acc`;
/// returns the constructors and `acc`.
fn group_ctors(
    cx: &mut Cx,
    w: &W,
    n_pc: Nat,
    names: &[Name],
    i: usize,
) -> (Vec<(ConstantVal, Nat)>, Id) {
    let namesv = names_ids(cx, names);
    let namesi = cx.ea(&namesv);
    let row = Row::new().n("n_pc", n_pc).n("names", namesi).n("i", len(i));
    if i == names.len() {
        // `| [] => some []`
        let nil = cx.ea(&[]);
        row.n("acc", nil).keyed(cx, "np-walk-groupctors-nil");
        return (vec![], nil);
    }
    let x = main::get(cx, &namesv, i);
    let c = names[i];
    let (n_pc_c, lnames, l) = container_res(cx, c);
    let (rest, resti) = group_ctors(cx, w, n_pc, names, i + 1);
    let lv = names_ids(cx, &lnames);
    let restv: Vec<Id> = {
        let ns: Vec<Name> = rest.iter().map(|(cv, _)| cv.name).collect();
        names_ids(cx, &ns)
    };
    let acc = main::concat(cx, &lv, &restv);
    let rule = if n_pc_c == n_pc {
        "np-walk-groupctors-cons-eq"
    } else {
        assert!(lnames.is_empty(), "groupCtors fails");
        "np-walk-groupctors-cons-empty"
    };
    let cs = cx.slot(c);
    row.n("acc", acc)
        .n("x", x)
        .n("c", cs)
        .n("n_pc_c", n_pc_c)
        .n("l", l)
        .n("rest", resti)
        .keyed(cx, rule);
    let (_, l) = pos::nest_container(&w.ctx, c).expect("a container");
    let mut out = l;
    out.extend(rest);
    (out, acc)
}

/// `NpFrameMates(K, C, all, |all|, bs)`: `eraseDupsBy.loop` over `all` from `[]`; returns `bs`.
fn mates(cx: &mut Cx, c: Name, all: &[Name]) -> Vec<Name> {
    let allv = names_ids(cx, all);
    let (cs, alli) = (cx.slot(c), cx.ea(&allv));
    let fixed = || Row::new().n("container", cs).n("all", alli);
    let nil = cx.ea(&[]);
    fixed().n("acc", nil).keyed(cx, "np-walk-mates-start");
    let mut acc: Vec<Name> = vec![];
    for (i, &a) in all.iter().enumerate() {
        let accv = names_ids(cx, &acc);
        let acce: Vec<Expr> = acc.iter().map(|n| expr::cnst(*n, vec![])).collect();
        let acci = cx.ea(&accv);
        let x = main::get(cx, &allv, i);
        let s = cx.slot(a);
        let row = fixed().n("i", len(i)).n("acc", acci).n("x", x).n("s", s);
        if apps::member(cx, a, &acce) {
            // `true => loop as bs`
            row.keyed(cx, "np-walk-mates-dup");
        } else {
            // `false => loop as (a :: bs)`
            let sx = cx.ea(&[x]);
            let acc2 = main::concat(cx, &[x], &accv);
            row.n("acc_prime", acc2)
                .n("nil", nil)
                .n("sx", sx)
                .keyed(cx, "np-walk-mates-keep");
            acc.insert(0, a);
        }
    }
    acc
}

/// `NpFilterNe(xs, C, j, out)`: `(xs.drop j).filter (· != C) = out`; returns `out`.
fn filter_ne(cx: &mut Cx, xs: &[Name], c: Name, j: usize) -> (Vec<Name>, Id) {
    let xv = names_ids(cx, xs);
    let (xsi, cs) = (cx.ea(&xv), cx.slot(c));
    let row = Row::new().n("xs", xsi).n("container", cs).n("j", len(j));
    if j == xs.len() {
        let nil = cx.ea(&[]);
        row.n("out", nil).row(cx, "np-walk-filterne-nil");
        return (vec![], nil);
    }
    let x = main::get(cx, &xv, j);
    let (rest, resti) = filter_ne(cx, xs, c, j + 1);
    let s = cx.slot(xs[j]);
    let row = row.n("x", x).n("s", s).n("rest", resti);
    if xs[j] == c {
        row.n("out", resti).row(cx, "np-walk-filterne-drop");
        return (rest, resti);
    }
    let restv = names_ids(cx, &rest);
    let out = main::concat(cx, &[x], &restv);
    let (nil, sx) = (cx.ea(&[]), cx.ea(&[x]));
    row.n("out", out)
        .n("nil", nil)
        .n("sx", sx)
        .row(cx, "np-walk-filterne-keep");
    let mut all = vec![xs[j]];
    all.extend(rest);
    (all, out)
}

// Crests and rows.

/// `NpCrest(K, names, us, ds, holes, cty, out)`: `nestCrest names us ds holes cty = some out`.
fn crest(
    cx: &mut Cx,
    names: &[Expr],
    us: &[Level],
    ds: &[Expr],
    holes: &[Expr],
    cty: &Expr,
) -> Expr {
    let ns: Vec<Name> = names
        .iter()
        .map(|x| match x {
            Expr::Const(n, _) => *n,
            _ => panic!("a name that is no constant"),
        })
        .collect();
    let want = pos::nest_crest(&ns, us, ds, holes, cty).expect("nestCrest is some");
    assert!(ds.iter().all(|d| expr::bvar_b(d) == 0));
    let n = len(ds.len());
    let ph = tele::fvar_seq(cx, n, 0);
    let i1 = tele::inst_pis(cx, &ph, cty).expect("instPisWith (nestPhs |ds|) cty");
    let i2 = apps::rep_apps(cx, &i1, names, us, 0, n);
    let dsv = ids(cx, ds);
    let hv = ids(cx, holes);
    let f = main::concat(cx, &dsv, &hv);
    let mut table = ds.to_vec();
    table.extend_from_slice(holes);
    let out = apps::rep_f(cx, &i2, &table);
    assert_eq!(out, want, "NpCrest disagrees with nestCrest");
    let g = [
        cx.es(names),
        cx.ls(us),
        cx.ea(&dsv),
        cx.ea(&hv),
        cx.e(cty),
        cx.e(&out),
        cx.es(&ph),
        cx.e(&i1),
        cx.e(&i2),
    ];
    Row::new()
        .n("names", g[0])
        .n("us", g[1])
        .n("ds", g[2])
        .n("holes", g[3])
        .n("cty", g[4])
        .n("out", g[5])
        .n("ph", g[6])
        .n("i1", g[7])
        .n("i2", g[8])
        .n("f", f)
        .keyed(cx, "np-walk-crest");
    out
}

/// `NpImgArr(K, pK, pH, pB, top, arr)`: the table of `nestHoleImg ctx prog` below `top`, `bvar 0`
/// where there is no image; returns it.
fn img_arr(cx: &mut Cx, w: &W, wp: &Wp, top: Nat) -> Vec<Expr> {
    let [_, pk, ph, pb] = wp_ids(cx, wp);
    let fixed = || Row::new().n("p_k", pk).n("p_h", ph).n("p_b", pb);
    let nil = cx.ea(&[]);
    fixed().n("arr", nil).keyed(cx, "np-walk-img-nil");
    let pke: Vec<Expr> = wp.prog.iter().rev().map(|h| key_term(&h.key)).collect();
    let pkv = ids(cx, &pke);
    let hdra = header::hdr_a(cx);
    let (params, shlv) = (hdra[0], hdra[6]);
    let mut arr: Vec<Expr> = vec![];
    for i in 0..top {
        let arri = cx.es(&arr);
        let row = fixed().n("i", i).n("arr", arri);
        let ctx = ctx_fields(cx);
        let row = row.all(ctx);
        let (rule, image, row) = if i < w.n_p {
            let z = expr::bvar(0);
            let zi = cx.e(&z);
            ("np-walk-img-none", z, row.n("z", zi))
        } else if i < w.hi0 {
            let namesv = ids(cx, &w.names);
            let t = (i - w.n_p) as usize;
            let nm = main::get(cx, &namesv, t);
            let slot = cx.slot(w.ctx.names[t]);
            let cu = cx.cnst(slot, shlv);
            let pv = ids(cx, &cx.x.w.params.clone());
            debug_assert_eq!(cx.ea(&pv), params);
            let imgi = main::apps(cx, cu, &pv);
            let image = expr::mk_app_n(expr::cnst(w.ctx.names[t], w.lps.clone()), &cx.x.w.params);
            (
                "np-walk-img-member",
                image,
                row.n("nm", nm).n("slot", slot).n("cu", cu).n("img", imgi),
            )
        } else {
            let m = (i - w.hi0) as usize;
            let kt = main::get(cx, &pkv, m);
            let (head, kds) = main::spine(cx, &pke[m]);
            let kdse = expr::get_app_args(&pke[m]);
            let lnil = cx.la(&[]);
            let kds2 = shift::map(cx, Op::RepF { f: &arr }, &kdse);
            let kv = ids(cx, &kds2);
            let imgi = main::apps(cx, head, &kv);
            let image = expr::mk_app_n(expr::get_app_fn(&pke[m]).clone(), &kds2);
            let k2 = cx.ea(&kv);
            (
                "np-walk-img-frame",
                image,
                row.n("kt", kt)
                    .n("head", head)
                    .n("kds", kds)
                    .n("lnil", lnil)
                    .n("kds_prime", k2)
                    .n("img", imgi),
            )
        };
        let want = pos::nest_hole_img(&w.ctx, &wp.prog, i).unwrap_or(expr::bvar(0));
        assert_eq!(image, want, "NpImgArr disagrees with nestHoleImg at {i}");
        arr.push(image);
        let arr2 = cx.es(&arr);
        row.n("arr_prime", arr2).keyed(cx, rule);
    }
    arr
}

/// `NpCtorNf(K, pK, pH, pB, hi, us, ds, cv, nds, cur, rds, rty)`: `nestCtorNf ctx prog hi us ds cv
/// nds cur`; returns `(rds, rty)`.
#[allow(clippy::too_many_arguments)]
fn ctor_nf(
    cx: &mut Cx,
    w: &W,
    wp: &Wp,
    hi: Nat,
    us: &[Level],
    ds: &[Expr],
    cv: Name,
    nds: &[Expr],
    cur: &Expr,
) -> (Vec<Expr>, Expr) {
    let top = w.hi(wp);
    let arr = img_arr(cx, w, wp, top);
    let ct = shift::close(cx, false, nds, hi, cur);
    let rty = apps::rep_f(cx, &ct, &arr);
    let rds = shift::map(cx, Op::RepF { f: &arr }, ds);
    let [_, pk, ph, pb] = wp_ids(cx, wp);
    let g = [
        cx.ls(us),
        cx.es(ds),
        cx.slot(cv),
        cx.es(nds),
        cx.e(cur),
        cx.es(&rds),
        cx.e(&rty),
        cx.es(&arr),
        cx.e(&ct),
        cx.la(&[]),
    ];
    let ctx = ctx_fields(cx);
    Row::new()
        .all(ctx)
        .n("p_k", pk)
        .n("p_h", ph)
        .n("p_b", pb)
        .n("hi", hi)
        .n("us", g[0])
        .n("ds", g[1])
        .n("cv", g[2])
        .n("nds", g[3])
        .n("cur", g[4])
        .n("rds", g[5])
        .n("rty", g[6])
        .n("arr", g[7])
        .n("ct", g[8])
        .n("lnil", g[9])
        .keyed(cx, "np-walk-ctornf");
    (rds, rty)
}

// The root.

/// The member `t`'s `NpMem` fields as the root rows name them (`slot`, `n_idx`, `n_ctors`, `ty`,
/// `ty_r`).
fn member_row(cx: &mut Cx, t: usize) -> Row {
    let m = header::mem(cx, t);
    Row::new()
        .n("slot", m[0])
        .n("n_idx", m[1])
        .n("n_ctors", m[2])
        .n("ty", m[3])
        .n("ty_r", m[4])
}

/// Constructor `(t, j)`'s `NpCtorE` fields and its crest at `ctx.lps`, `ctx.params` and the
/// header's holes; returns the row fields, the crest and `nF`.
fn root_crest(cx: &mut Cx, w: &W, t: usize, j: usize, slot: &str) -> (Row, Expr, Nat) {
    let ce = header::ctor_e(cx, t, j);
    let (cv, n_f) = w.sh.members[t].ctors[j].clone();
    let x = cx.x;
    let crest_e = crest(cx, &w.names, &w.lps, &x.w.params, &x.w.holes, &cv.ty);
    let ci = cx.e(&crest_e);
    let row = Row::new()
        .n(slot, ce[0])
        .n("nf", ce[1])
        .n("cty", ce[2])
        .n("cty_r", ce[3])
        .n("crest", ci);
    (row, crest_e, n_f)
}

/// `NpRootOk(K)`: `RootCertAt` with the `RootSites` fuels.
fn root(cx: &mut Cx, w: &W, t: &RootCertAt, fuels: &[Vec<Nat>]) {
    let x = cx.x;
    let k = w.sh.members.len();
    // `holesRead`
    holes(cx, w);
    // `walk`, per member
    assert_eq!(t.walks.len(), k);
    for (tt, (n, walk)) in t.walks.iter().enumerate() {
        root_fuel(cx, w, tt, *n);
        let m = &w.sh.members[tt];
        let ks: Vec<Name> = m.ctors.iter().map(|(cv, _)| cv.name).collect();
        let cs = walk_reads::ctor_list(cx, m.cv_t.name, len(tt), &ks);
        let h = ctors(
            cx,
            w,
            *n,
            &Wp::default(),
            w.hi0,
            &w.lps,
            &x.w.params,
            &w.names,
            &x.w.holes,
            &m.ctors,
            cs,
            0,
            walk,
        );
        let nil = cx.ea(&[]);
        let ctx = ctx_fields(cx);
        member_row(cx, tt)
            .all(ctx)
            .n("t", len(tt))
            .n("cs", cs)
            .n("n", *n)
            .n("h", h)
            .n("nil", nil)
            .keyed(cx, "np-walk-rootwalk");
    }
    cx.keyed("np-walk-rootwalkall-nil", &[]);
    for tt in 0..k {
        cx.keyed("np-walk-rootwalkall-step", &[("t", len(tt))]);
    }
    // `uniform`, `fields`, `RootSites`, per constructor
    assert_eq!(t.fields.len(), k);
    cx.keyed("np-walk-rootloop-nil", &[]);
    for tt in 0..k {
        let cs = &w.sh.members[tt].ctors;
        assert_eq!(t.fields[tt].len(), cs.len());
        for j in 0..cs.len() {
            uniform(cx, w, tt, j);
            root_tele(cx, w, tt, j, &t.fields[tt][j]);
            let (row, crest_e, n_f) = root_crest(cx, w, tt, j, "cslot");
            let (fvs, rest) = tele::open(cx, &crest_e, n_f, w.hi0).expect("the crest opens");
            let fuel = fuels[tt][j];
            sites(cx, w, &fvs, fuel, 0);
            let g = [cx.es(&fvs), cx.e(&rest)];
            let mem = member_row(cx, tt);
            let ctx = ctx_fields(cx);
            row.all(mem.into_fields())
                .all(ctx)
                .n("t", len(tt))
                .n("j", len(j))
                .n("fvs", g[0])
                .n("rest", g[1])
                .n("fuel", fuel)
                .keyed(cx, "np-walk-rootloop-step");
        }
        member_row(cx, tt)
            .n("t", len(tt))
            .n("j", len(cs.len()))
            .keyed(cx, "np-walk-rootloop-next");
    }
    // `head`, and the certificate
    let ty0 = w.sh.members[0].cv_t.ty.clone();
    let (ps, body) = tele::open(cx, &ty0, w.n_p, 0).expect("the head former opens");
    assert_eq!(ps, x.w.params);
    let bi = cx.e(&body);
    let ctx = ctx_fields(cx);
    member_row(cx, 0)
        .all(ctx)
        .n("body", bi)
        .keyed(cx, "np-walk-root");
}

/// `NpHoles(K, k)`: `nestHoles ctx = some holes`, member by member.
fn holes(cx: &mut Cx, w: &W) {
    let x = cx.x;
    assert_eq!(pos::nest_holes(&w.ctx).as_deref(), Some(&x.w.holes[..]));
    cx.keyed("np-walk-holes-nil", &[]);
    let hv = ids(cx, &x.w.holes);
    for (t, m) in w.sh.members.iter().enumerate() {
        let ty = &m.cv_t.ty;
        let ht = tele::inst_pis(cx, &x.w.params, ty).expect("the former takes the parameters");
        let hvi = main::get(cx, &hv, t);
        let hti = cx.e(&ht);
        let ctx = ctx_fields(cx);
        member_row(cx, t)
            .all(ctx)
            .n("t", len(t))
            .n("ht", hti)
            .n("hv", hvi)
            .keyed(cx, "np-walk-holes-step");
    }
}

/// `NpRootFuel(K, t, 0, n)`: `n ≤ whnfWalkFuel crest` for every constructor of member `t`.
fn root_fuel(cx: &mut Cx, w: &W, t: usize, n: Nat) {
    let cs = w.sh.members[t].ctors.len();
    member_row(cx, t)
        .n("t", len(t))
        .n("j", len(cs))
        .n("n", n)
        .keyed(cx, "np-walk-rootfuel-nil");
    for j in (0..cs).rev() {
        let (row, crest_e, _) = root_crest(cx, w, t, j, "cslot");
        let dep = occur::depth(cx, &crest_e);
        assert!(n <= dep + expr::FUEL_SLACK);
        let ctx = ctx_fields(cx);
        row.all(ctx)
            .n("t", len(t))
            .n("j", len(j))
            .n("n", n)
            .n("dep", dep)
            .keyed(cx, "np-walk-rootfuel-step");
    }
}

/// `NpUniform(K, cv)`: `nestUniformOk ctx cv` for the root constructor `(t, j)`.
fn uniform(cx: &mut Cx, w: &W, t: usize, j: usize) {
    let ce = header::ctor_e(cx, t, j);
    let cv = w.sh.members[t].ctors[j].0.clone();
    assert!(pos::nest_uniform_ok(&w.ctx, &cv));
    assert!(!occur::pi_doms_occ(
        cx, &cv.ty, &w.names, w.n_p, w.hi0, w.n_p
    ));
    let phs = pos::nest_phs(w.n_p);
    let i1 = tele::inst_pis(cx, &phs, &cv.ty).expect("the constructor takes the parameters");
    let cr = apps::rep_apps(cx, &i1, &w.names, &w.lps, 0, w.n_p);
    assert!(!occur::occ(cx, &cr, &w.names, 0, 0));
    let g = [cx.e(&i1), cx.e(&cr)];
    let ctx = ctx_fields(cx);
    Row::new()
        .all(ctx)
        .n("cv", ce[0])
        .n("t", len(t))
        .n("j", len(j))
        .n("nf", ce[1])
        .n("cty", ce[2])
        .n("cty_r", ce[3])
        .n("i1", g[0])
        .n("crest", g[1])
        .keyed(cx, "np-walk-uniform");
}

/// `NpRootTele(K, t, j)`: `RootTeleAt` of the root constructor `(t, j)`.
fn root_tele(cx: &mut Cx, w: &W, t: usize, j: usize, rt: &RootTeleAt) {
    let (row, crest_e, n_f) = root_crest(cx, w, t, j, "slot");
    let h = tele_walk(
        cx,
        w,
        rt.m,
        &Wp::default(),
        w.hi0,
        n_f,
        0,
        &crest_e,
        &rt.ks,
        &rt.nds,
        &rt.cur,
        &rt.walk,
    );
    let closed = shift::close(cx, false, &rt.nds, w.hi0, &rt.cur);
    let slot = header::ctor_e(cx, t, j)[0];
    abs_ctor(cx, w, slot, n_f, &closed, &rt.fields);
    let ksv: Vec<Expr> = rt.ks.iter().map(|k| expr::bvar(code(k))).collect();
    let g = [
        cx.ea(&[]),
        cx.es(&ksv),
        cx.es(&rt.nds),
        cx.e(&rt.cur),
        cx.e(&closed),
    ];
    let ctx = ctx_fields(cx);
    row.all(ctx)
        .n("t", len(t))
        .n("j", len(j))
        .n("h", h)
        .n("m", rt.m)
        .n("nil", g[0])
        .n("ks", g[1])
        .n("nds", g[2])
        .n("cur", g[3])
        .n("closed", g[4])
        .keyed(cx, "np-walk-roottele");
}

/// `NpAbsCtor(K, cv, nF, nf)`: `AbsCtorAt ctx c nf`.
fn abs_ctor(cx: &mut Cx, w: &W, slot: Id, n_f: Nat, nf: &Expr, t: &[(Level, InferAt)]) {
    let hdr = header::hdr(cx);
    let (nu, large, is_prop) = (hdr[1], hdr[3], hdr[14]);
    occur::lp_in(cx, nf, large, nu + large);
    let (xs, rest) = tele::open(cx, nf, n_f, w.hi0).expect("AbsCtorAt: the result opens");
    fields_at(cx, 1, is_prop, 0, &w.ctx.sort, w.hi0, &xs, &[], 0, t);
    let g = [cx.e(nf), cx.es(&xs), cx.e(&rest), cx.ea(&[])];
    let ctx = ctx_fields(cx);
    Row::new()
        .all(ctx)
        .n("cv", slot)
        .n("n_f", n_f)
        .n("nf", g[0])
        .n("xs", g[1])
        .n("rest", g[2])
        .n("idx", g[3])
        .keyed(cx, "np-walk-absctor");
}

/// `NpFields(K, b, isProp, large, s, nP, fvs, idx, j)`: `FieldsAt` over `fvs.drop j`.
#[allow(clippy::too_many_arguments)]
pub fn fields_at(
    cx: &mut Cx,
    b: u64,
    is_prop: u64,
    large: u64,
    s: &Level,
    n_p: Nat,
    fvs: &[Expr],
    idx: &[Expr],
    j: usize,
    t: &[(Level, InferAt)],
) {
    assert_eq!(t.len(), fvs.len());
    let f = [cx.l(s), cx.es(fvs), cx.es(idx)];
    let fixed = |j: usize| {
        Row::new()
            .n("b", b)
            .n("is_prop", is_prop)
            .n("large", large)
            .n("s", f[0])
            .n("n_p", n_p)
            .n("fvs", f[1])
            .n("idx", f[2])
            .n("j", len(j))
    };
    fixed(fvs.len()).keyed(cx, "np-walk-fields-nil");
    let fv = ids(cx, fvs);
    for j in (j..fvs.len()).rev() {
        let fvi = main::get(cx, &fv, j);
        let Expr::FVar(fidx, fty) = &fvs[j] else {
            panic!("a field that is no variable")
        };
        let (u, inf) = &t[j];
        let su = expr::sort(u.clone());
        let hf = infer::infer(cx, b, n_p + len(j), fty, &su, inf);
        let g = [cx.e(fty), cx.l(u), cx.e(&su)];
        let row = fixed(j)
            .n("fv", fvi)
            .n("fidx", *fidx)
            .n("fty", g[0])
            .n("hf", hf)
            .n("u", g[1])
            .n("su", g[2]);
        match (is_prop, large) {
            // `isProp = false → Level.leq u s = some true`
            (0, _) => {
                assert_eq!(level::cl_leq_top(cx, u, s), Some(true));
                row.keyed(cx, "np-walk-fields-step-type");
            }
            // `isProp = true → large = true → …` with `large = false`
            (_, 0) => row.keyed(cx, "np-walk-fields-step-small"),
            // `Level.isEquiv u .zero == some true || idxArgs.contains fv`, by its arm
            _ => {
                let z = cx.l(&Level::Zero);
                let eq = level::cl_eq(cx, u, &Level::Zero);
                if eq == Some(true) {
                    row.n("z", z).keyed(cx, "np-walk-fields-step-zero");
                } else {
                    assert!(idx.contains(&fvs[j]));
                    row.n("z", z)
                        .n("eq", level::code(eq))
                        .keyed(cx, "np-walk-fields-step-index");
                }
            }
        }
    }
}

// Sites.

/// `NpSites(K, fvs, fuel, i)`: `literalSite ctx fuel (ctx.hiAt 0 + i') fvs[i'].fvarTypeD` for
/// every `i' ≥ i`.
fn sites(cx: &mut Cx, w: &W, fvs: &[Expr], fuel: Nat, i0: usize) {
    let fvsi = cx.es(fvs);
    let fixed = |i: usize| Row::new().n("fvs", fvsi).n("fuel", fuel).n("i", len(i));
    fixed(fvs.len()).keyed(cx, "np-walk-sites-nil");
    let fv = ids(cx, fvs);
    for i in (i0..fvs.len()).rev() {
        let fvi = main::get(cx, &fv, i);
        let Expr::FVar(_, fty) = &fvs[i] else {
            panic!("a field that is no variable")
        };
        site(cx, w, fuel, w.hi0 + len(i), fty);
        let ftyi = cx.e(fty);
        let ctx = ctx_fields(cx);
        fixed(i)
            .all(ctx)
            .n("fv", fvi)
            .n("fty", ftyi)
            .keyed(cx, "np-walk-sites-step");
    }
}

/// `NpSite(K, fuel, depth, e)`: `literalSite ctx fuel depth e = true`, one row per case.
fn site(cx: &mut Cx, w: &W, fuel: Nat, depth: Nat, e: &Expr) {
    assert!(fuel >= 1);
    let ei = cx.e(e);
    if !cx.first("NpSite", &[fuel, depth, ei]) {
        return;
    }
    let ctx = ctx_fields(cx);
    let row = Row::new()
        .all(ctx)
        .n("fuel", fuel)
        .n("depth", depth)
        .n("e", ei);
    // `if !e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) then true`
    if !occur::occ(cx, e, &w.names, w.n_p, w.hi0) {
        return row.keyed(cx, "np-walk-site-none");
    }
    let src_ind = |cx: &mut Cx, cn: Name, row: Row| {
        let vi = view::ind(cx, cn);
        row.n("arity", vi.arity)
            .n("ty", vi.ty)
            .n("nparams", vi.nparams)
            .n("n_idx", vi.n_idx)
            .n("all", vi.all)
            .n("ctors", vi.ctors)
    };
    match e {
        // `| .forallE domain body => !domain.nestOcc … && literalSite ctx fuel (depth + 1) …`
        Expr::ForallE(dom, body) => {
            assert!(!occur::occ(cx, dom, &w.names, w.n_p, w.hi0));
            let fv = expr::fvar(depth, (**dom).clone());
            let b2 = shift::inst1(cx, body, &fv, 0);
            site(cx, w, fuel - 1, depth + 1, &b2);
            let g = [cx.e(dom), cx.e(body), cx.e(&fv), cx.e(&b2)];
            row.n("dom", g[0])
                .n("body", g[1])
                .n("fv", g[2])
                .n("b_prime", g[3])
                .keyed(cx, "np-walk-site-pi");
        }
        // `| .letE _ value (.bvar 0) => … | .const name _ => … indInfo => true`
        Expr::LetE(lty, v, bz) if **bz == Expr::BVar(0) => {
            let (hd, xargs) = main::spine(cx, v);
            let Expr::Const(cn, clv) = expr::get_app_fn(v) else {
                panic!("literalSite's let at a value whose head is no constant")
            };
            let g = [cx.e(lty), cx.e(v), cx.e(bz), cx.slot(*cn), cx.ls(clv)];
            let row = row
                .n("lty", g[0])
                .n("v", g[1])
                .n("bz", g[2])
                .n("hd", hd)
                .n("xargs", xargs)
                .n("cn", g[3])
                .n("clv", g[4]);
            src_ind(cx, *cn, row).keyed(cx, "np-walk-site-let");
        }
        // `| _ => match e.getAppFn with | .fvar _ _ => true | .const name _ => … indInfo => true`
        _ => {
            let bz = match e {
                Expr::LetE(_, _, b) => cx.e(b),
                _ => ei,
            };
            let (hd, xargs) = main::spine(cx, e);
            let row = row.n("bz", bz).n("hd", hd).n("xargs", xargs);
            match expr::get_app_fn(e) {
                Expr::FVar(i, ty) => {
                    let tyi = cx.e(ty);
                    row.n("hi", *i).n("hty", tyi).keyed(cx, "np-walk-site-fvar");
                }
                Expr::Const(cn, clv) => {
                    let g = [cx.slot(*cn), cx.ls(clv)];
                    let row = row.n("cn", g[0]).n("clv", g[1]);
                    src_ind(cx, *cn, row).keyed(cx, "np-walk-site-ind");
                }
                _ => panic!("literalSite is false"),
            }
        }
    }
}

// Seeds.

/// `NpSeedMap(K, holes, xs, ys)`: `nestSeedOf`'s parameter map over `xs`, by `List.map`'s
/// equations; returns `ys`.
fn seed_map(cx: &mut Cx, w: &W, xs: &[Expr]) -> Vec<Expr> {
    let x = cx.x;
    let holesi = cx.es(&x.w.holes);
    let xv = ids(cx, xs);
    let mut ys: Vec<Expr> = vec![];
    let mut table = x.w.params.clone();
    table.extend(x.w.holes.iter().cloned());
    let nil = cx.ea(&[]);
    cx.keyed(
        "np-walk-seedmap-nil",
        &[("holes", holesi), ("xs", nil), ("ys", nil)],
    );
    let pv = ids(cx, &x.w.params);
    let hv = ids(cx, &x.w.holes);
    for j in (0..xs.len()).rev() {
        let z = apps::rep_apps(cx, &xs[j], &w.names, &w.lps, 0, w.n_p);
        let km = main::concat(cx, &pv, &hv);
        let y = apps::rep_f(cx, &z, &table);
        let yi = cx.e(&y);
        let rest = ids(cx, &ys);
        let ysi = main::concat(cx, &[yi], &rest);
        let xsi = main::concat(cx, &[xv[j]], &xv[j + 1..]);
        let g = [
            cx.ea(&[xv[j]]),
            cx.ea(&xv[j + 1..]),
            cx.ea(&[yi]),
            cx.ea(&rest),
            cx.e(&z),
        ];
        let ctx = ctx_fields(cx);
        Row::new()
            .all(ctx)
            .n("holes", holesi)
            .n("xs", xsi)
            .n("ys", ysi)
            .n("nil", nil)
            .n("x", xv[j])
            .n("sx", g[0])
            .n("xs_prime", g[1])
            .n("y", yi)
            .n("sy", g[2])
            .n("ys_prime", g[3])
            .n("z", g[4])
            .n("km", km)
            .keyed(cx, "np-walk-seedmap-cons");
        ys.insert(0, y);
    }
    ys
}

/// `NpSeedFuel(K, ds, |ds|, acc)`: the fold of the parameters' walk fuels; returns `acc`.
fn seed_fuel(cx: &mut Cx, ds: &[Expr]) -> Nat {
    let dv = ids(cx, ds);
    let dsi = cx.ea(&dv);
    cx.keyed("np-walk-seedfuel-nil", &[("ds", dsi)]);
    let mut acc = expr::FUEL_SLACK;
    for (j, dj) in ds.iter().enumerate() {
        let d = main::get(cx, &dv, j);
        let dep = occur::depth(cx, dj);
        let acc2 = acc.max(dep + expr::FUEL_SLACK);
        cx.keyed(
            "np-walk-seedfuel-step",
            &[
                ("ds", dsi),
                ("j", len(j)),
                ("acc", acc),
                ("d", d),
                ("dep", dep),
                ("acc_prime", acc2),
            ],
        );
        acc = acc2;
    }
    acc
}

/// `NpSeedOk(K, c)`: `SeedCertAt ctx s` for the seed `s` of class `c`.
fn seed(cx: &mut Cx, w: &W, c: usize, s: &(NestKey, Nat), t: &SeedCertAt) {
    let x = cx.x;
    let m = &x.w.classes[c];
    let cls = header::cls(cx, c);
    let ds2 = seed_map(cx, w, &m.ds);
    assert_eq!(ds2, s.0.ds);
    assert_eq!((m.ind, &m.lvls), (s.0.cname, &s.0.lvls));
    inst_lit(cx, w, w.hi0, m.ind, &m.lvls, &ds2, t.n_i, &t.cty);
    assert_eq!(len(ds2.len()), m.n_pc);
    let h = frame(cx, w, t.n, &Wp::default(), &m.lvls, &ds2, &t.grp, &t.walk);
    let (gne, gte) = grp_terms(&t.grp);
    let gni = ids(cx, &gne);
    let g0 = main::get(cx, &gni, 0);
    assert_eq!(t.grp[0].0, m.ind);
    let acc = seed_fuel(cx, &ds2);
    assert!(t.n <= acc);
    let g = [
        cx.es(&ds2),
        cx.e(&t.cty),
        cx.ea(&[]),
        cx.es(&gne),
        cx.es(&gte),
    ];
    let ctx = ctx_fields(cx);
    Row::new()
        .all(ctx)
        .n("c", len(c))
        .n("ind", cls.ind)
        .n("lvls", cls.lvls)
        .n("ds", cls.ds)
        .n("n_pc", cls.n_pc)
        .n("n_idx", cls.n_idx)
        .n("n_ctors", cls.n_ctors)
        .n("former_ty", cls.former_ty)
        .n("ds_prime", g[0])
        .n("n_i", t.n_i)
        .n("cty", g[1])
        .n("h", h)
        .n("n", t.n)
        .n("nil", g[2])
        .n("g_n", g[3])
        .n("g_t", g[4])
        .n("g0", g0)
        .n("acc", acc)
        .keyed(cx, "np-walk-seed");
}
