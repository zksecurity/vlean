//! The `apart` rows (`docs/nested-public/apart.json`): `KeyApartAt`, `ParamsApartAt` and
//! `ParamApartAt` (`NestedPublicSelection.lean`) and the rigid apartness judgments of
//! `NestedPublicApartness.lean`, one row per node of the certificate's tree, at the ctorRow
//! bundle.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::apart::{
    ApartArgsAt, ApartAt, ApartHeadData, ApartHeadsAt, ApartInert, ApartPairAt, DirectApart,
};
use vlean_conleche::judgment::norm::non_proof_head;
use vlean_conleche::judgment::select::{KeyApartAt, ParamApartAt, ParamsApartAt};
use vlean_conleche::level::Level;
use vlean_conleche::{len, Nat};

use super::cx::{Cx, B};
use super::roots::Root;
use super::select::{abs_canon, pair_lit, scope};
use super::select_reads as rd;
use super::sink::Id;
use super::{borrowed, compare, infer, level, main, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The ctorRow bundle.
const ROW: B = 2;

/// Observed `ApartAt` checks outside a row selection (none in a certificate check: every one is
/// part of a `RowSelectAt` tree, which `select` emits).
pub fn roots(cx: &mut Cx) {
    let roots = cx.roots.clone();
    for r in roots.iter() {
        if let Root::Apart { b, d, x, y, t } = r {
            assert!(b.contains(&ROW), "an apartness off the ctorRow bundle");
            apart(cx, *d, x, y, t);
        }
    }
}

fn row(cx: &mut Cx, rule: &str, fields: &[(&str, Id)], more: &[(String, Id)]) {
    let mut f: Vec<(&str, Id)> = fields.to_vec();
    f.extend(more.iter().map(|(n, i)| (n.as_str(), *i)));
    cx.keyed(rule, &f);
}

fn own(fields: &[(&'static str, Id)]) -> Vec<(String, Id)> {
    fields.iter().map(|(n, i)| (n.to_string(), *i)).collect()
}

/// `NpKeyApart(K, c, us, ds)`: `KeyApartAt … (w.classes[c]) us ds`.
pub fn key_apart(cx: &mut Cx, c: u64, us: &[Level], ds: &[Expr], t: &KeyApartAt) {
    let (usi, dsi) = (cx.ls(us), cx.es(ds));
    if !cx.first("NpKeyApart", &[c, usi, dsi]) {
        return;
    }
    let (m, mf) = rd::cls(cx, c, "");
    let base = [("c", c), ("us", usi), ("ds", dsi)];
    match t {
        KeyApartAt::Levels => {
            assert_eq!(level::cl_eq_l(cx, &m.lvls, us), Some(false));
            row(cx, "np-apart-key-lv", &base, &mf);
        }
        KeyApartAt::Params(pa) => {
            assert_eq!(level::cl_eq_l(cx, &m.lvls, us), Some(true));
            let h = rd::hdr_a(cx);
            let d = len(h.params.len() + h.t_holes.len());
            let ht = params_apart(cx, d, &m.ds, ds, 0, pa);
            let mut more = mf;
            more.extend(own(&h.fields));
            let mut f = base.to_vec();
            f.push(("h", ht));
            row(cx, "np-apart-key-params", &f, &more);
        }
    }
}

/// `NpParamsApart(K, h, d, as, bs, j)`: `ParamsApartAt … d (as.drop j) (bs.drop j)`; returns `h`.
fn params_apart(
    cx: &mut Cx,
    d: Nat,
    as_: &[Expr],
    bs: &[Expr],
    j: usize,
    t: &ParamsApartAt,
) -> u64 {
    let (asi, bsi) = (cx.es(as_), cx.es(bs));
    let ia: Vec<Id> = as_.iter().map(|x| cx.e(x)).collect();
    let ib: Vec<Id> = bs.iter().map(|x| cx.e(x)).collect();
    let base = [("d", d), ("j", len(j)), ("as", asi), ("bs", bsi)];
    match t {
        ParamsApartAt::Here(_) | ParamsApartAt::Skip(_) if j >= as_.len() || j >= bs.len() => {
            panic!("ParamsApartAt: a cons case at an empty list")
        }
        ParamsApartAt::Here(p) => {
            let (ai, bi) = (main::get(cx, &ia, j), main::get(cx, &ib, j));
            let h2 = param_apart(cx, d, &as_[j], &bs[j], p);
            let mut f = base.to_vec();
            f.extend([("h", h2 + 1), ("h_prime", h2), ("a", ai), ("b", bi)]);
            row(cx, "np-apart-params-here", &f, &[]);
            h2 + 1
        }
        ParamsApartAt::Skip(rest) => {
            let (ai, bi) = (main::get(cx, &ia, j), main::get(cx, &ib, j));
            pair_lit(cx, &as_[j], &bs[j]);
            let h2 = params_apart(cx, d, as_, bs, j + 1, rest);
            let mut f = base.to_vec();
            f.extend([("h", h2 + 1), ("h_prime", h2), ("a", ai), ("b", bi)]);
            row(cx, "np-apart-params-skip", &f, &[]);
            h2 + 1
        }
        ParamsApartAt::ShortL => {
            assert!(j >= as_.len() && j < bs.len());
            let bi = main::get(cx, &ib, j);
            let mut f = base.to_vec();
            f.extend([("h", 0), ("b", bi)]);
            row(cx, "np-apart-params-shortl", &f, &[]);
            0
        }
        ParamsApartAt::ShortR => {
            assert!(j >= bs.len() && j < as_.len());
            let ai = main::get(cx, &ia, j);
            let mut f = base.to_vec();
            f.extend([("h", 0), ("a", ai)]);
            row(cx, "np-apart-params-shortr", &f, &[]);
            0
        }
    }
}

/// `NpParamApart(K, h, d, a, b)`: `ParamApartAt … d a b`; returns `h`.
fn param_apart(cx: &mut Cx, d: Nat, a: &Expr, b: &Expr, t: &ParamApartAt) -> u64 {
    let h = rd::hdr_a(cx);
    let sc = scope(h.params.len(), a, b);
    let (ai, bi) = (cx.e(a), cx.e(b));
    match t {
        ParamApartAt::Open => {
            // The `&&` arm of `NestedPublicSelection.lean:18–19` that reaches `false`.
            let arm = sc
                .iter()
                .position(|ok| !ok)
                .expect("ParamApartAt.open_ in scope");
            let rule = [
                "np-apart-param-open-abvar",
                "np-apart-param-open-bbvar",
                "np-apart-param-open-afvar",
                "np-apart-param-open-bfvar",
            ][arm];
            let more = if arm >= 2 { own(&h.fields) } else { vec![] };
            row(cx, rule, &[("h", 0), ("d", d), ("a", ai), ("b", bi)], &more);
            0
        }
        ParamApartAt::Rigid(apart_t) => {
            assert!(sc.iter().all(|ok| *ok), "ParamApartAt.rigid out of scope");
            let (ca, xa) = abs_canon(cx, &h, a);
            let (cb, xb) = abs_canon(cx, &h, b);
            let h2 = apart(cx, d, &xa, &xb, apart_t);
            let ids = [&ca, &cb, &xa, &xb].map(|x| cx.e(x));
            row(
                cx,
                "np-apart-param-rigid",
                &[
                    ("h", h2 + 1),
                    ("h_prime", h2),
                    ("d", d),
                    ("a", ai),
                    ("b", bi),
                    ("ca", ids[0]),
                    ("cb", ids[1]),
                    ("xa", ids[2]),
                    ("xb", ids[3]),
                ],
                &own(&h.fields),
            );
            h2 + 1
        }
    }
}

/// `NpApart(K, h, d, x, y)`: `ApartAt … d x y`; returns `h`.
pub fn apart(cx: &mut Cx, d: Nat, x: &Expr, y: &Expr, t: &ApartAt) -> u64 {
    let (xi, yi) = (cx.e(x), cx.e(y));
    match t {
        ApartAt::Direct(p, shape) => {
            pair(cx, d, x, y, p);
            direct(cx, x, y, *shape);
            row(
                cx,
                "np-apart-at-direct",
                &[("h", 0), ("d", d), ("x", xi), ("y", yi)],
                &[],
            );
            0
        }
        ApartAt::Spine(p, args) => {
            pair(cx, d, x, y, p);
            let (f, xs) = main::spine(cx, x);
            let (_, ys) = main::spine(cx, y);
            let h2 = apart_args(
                cx,
                d,
                &expr::get_app_args(x),
                &expr::get_app_args(y),
                0,
                args,
            );
            row(
                cx,
                "np-apart-at-spine",
                &[
                    ("h", h2 + 1),
                    ("h_prime", h2),
                    ("d", d),
                    ("x", xi),
                    ("y", yi),
                    ("f", f),
                    ("xs", xs),
                    ("ys", ys),
                ],
                &[],
            );
            h2 + 1
        }
        ApartAt::Heads(p, atoms) => {
            pair(cx, d, x, y, p);
            let (f, xs) = main::spine(cx, x);
            let (g, ys) = main::spine(cx, y);
            heads_at(cx, d, expr::get_app_fn(x), expr::get_app_fn(y), atoms);
            row(
                cx,
                "np-apart-at-heads",
                &[
                    ("h", 0),
                    ("d", d),
                    ("x", xi),
                    ("y", yi),
                    ("f", f),
                    ("g", g),
                    ("xs", xs),
                    ("ys", ys),
                ],
                &[],
            );
            0
        }
    }
}

/// `NpApartArgs(K, h, d, as, bs, j)`: `ApartArgsAt … d (as.drop j) (bs.drop j)`; returns `h`.
fn apart_args(cx: &mut Cx, d: Nat, as_: &[Expr], bs: &[Expr], j: usize, t: &ApartArgsAt) -> u64 {
    let (asi, bsi) = (cx.es(as_), cx.es(bs));
    let ia: Vec<Id> = as_.iter().map(|x| cx.e(x)).collect();
    let ib: Vec<Id> = bs.iter().map(|x| cx.e(x)).collect();
    let (ai, bi) = (main::get(cx, &ia, j), main::get(cx, &ib, j));
    let (h2, rule) = match t {
        ApartArgsAt::Here(at) => (apart(cx, d, &as_[j], &bs[j], at), "np-apart-args-here"),
        ApartArgsAt::Skip(same, rest) => {
            compare::level_shape(cx, &as_[j], &bs[j], same);
            (
                apart_args(cx, d, as_, bs, j + 1, rest),
                "np-apart-args-skip",
            )
        }
    };
    row(
        cx,
        rule,
        &[
            ("h", h2 + 1),
            ("h_prime", h2),
            ("d", d),
            ("j", len(j)),
            ("as", asi),
            ("bs", bsi),
            ("a", ai),
            ("b", bi),
        ],
        &[],
    );
    h2 + 1
}

/// `(nonProofHead view x || nonProofHead view y) = true`: the left arm when `x` is a non-proof
/// head, else the right arm.
fn non_proof_arm(cx: &mut Cx, x: &Expr, y: &Expr) -> bool {
    if non_proof_head(&cx.bundles[ROW as usize].view, x) {
        infer::non_proof(cx, ROW, x);
        false
    } else {
        rd::non_proof_false(cx, ROW, x);
        infer::non_proof(cx, ROW, y);
        true
    }
}

/// `NpApartPair(K, d, x, y)`: `ApartPairAt … d x y`.
fn pair(cx: &mut Cx, d: Nat, x: &Expr, y: &Expr, t: &ApartPairAt) {
    let (xi, yi) = (cx.e(x), cx.e(y));
    if !cx.first("NpApartPair", &[d, xi, yi]) {
        return;
    }
    inert(cx, x, &t.left);
    inert(cx, y, &t.right);
    borrowed::neq(cx, x, y);
    let (sx, sy) = (Expr::Sort(t.u.clone()), Expr::Sort(t.v.clone()));
    let hx = infer::infer(cx, ROW, d, x, &sx, &t.left_typed);
    let hy = infer::infer(cx, ROW, d, y, &sy, &t.right_typed);
    let right = non_proof_arm(cx, x, y);
    let (tx, ty) = (cx.e(&sx), cx.e(&sy));
    row(
        cx,
        if right {
            "np-apart-pair-right"
        } else {
            "np-apart-pair-left"
        },
        &[
            ("d", d),
            ("hx", hx),
            ("hy", hy),
            ("x", xi),
            ("y", yi),
            ("tx", tx),
            ("ty", ty),
        ],
        &[],
    );
}

/// `NpApartHeads(K, d, x, y)`: `ApartHeadsAt … d x y`.
fn heads_at(cx: &mut Cx, d: Nat, x: &Expr, y: &Expr, t: &ApartHeadsAt) {
    let (xi, yi) = (cx.e(x), cx.e(y));
    if !cx.first("NpApartHeads", &[d, xi, yi]) {
        return;
    }
    inert(cx, x, &t.left);
    inert(cx, y, &t.right);
    borrowed::neq(cx, x, y);
    direct(cx, x, y, t.direct);
    let right = non_proof_arm(cx, x, y);
    head_data(cx, d, x, &t.left_data);
    head_data(cx, d, y, &t.right_data);
    row(
        cx,
        if right {
            "np-apart-headsat-right"
        } else {
            "np-apart-headsat-left"
        },
        &[("d", d), ("x", xi), ("y", yi)],
        &[],
    );
}

/// `NpHeadData(K, d, x)`: `ApartHeadData … d x`.
fn head_data(cx: &mut Cx, d: Nat, x: &Expr, t: &ApartHeadData) {
    let xi = cx.e(x);
    if !cx.first("NpHeadData", &[d, xi]) {
        return;
    }
    let h1 = infer::infer(cx, ROW, d, x, &t.ty, &t.head);
    let a2 = cx.a2().to_vec();
    infer::ends(cx, &t.ty, &a2);
    let s = Expr::Sort(t.u.clone());
    let h2 = infer::infer(cx, ROW, d, &t.ty, &s, &t.sort);
    assert_eq!(level::cl_eq(cx, &t.u, &Level::Zero), Some(false));
    let (ti, si, ui, zi) = (cx.e(&t.ty), cx.e(&s), cx.l(&t.u), cx.l(&Level::Zero));
    row(
        cx,
        "np-apart-headdata",
        &[
            ("d", d),
            ("h1", h1),
            ("h2", h2),
            ("x", xi),
            ("t", ti),
            ("s", si),
            ("u", ui),
            ("z", zi),
        ],
        &[],
    );
}

/// `NpDirect(x, y)`: `DirectApart x y`, by the constructor of the tree.
fn direct(cx: &mut Cx, x: &Expr, y: &Expr, t: DirectApart) {
    let (xi, yi) = (cx.e(x), cx.e(y));
    let rule = match t {
        DirectApart::Fvars => "np-apart-direct-fvars",
        DirectApart::Consts => "np-apart-direct-consts",
        DirectApart::FvarConst => "np-apart-direct-fvar-const",
        DirectApart::ConstFvar => "np-apart-direct-const-fvar",
        DirectApart::FvarApp => "np-apart-direct-fvar-app",
        DirectApart::AppFvar => "np-apart-direct-app-fvar",
        DirectApart::ConstApp => "np-apart-direct-const-app",
        DirectApart::AppConst => "np-apart-direct-app-const",
        DirectApart::Lengths => {
            let (f, xs) = main::spine(cx, x);
            let (g, ys) = main::spine(cx, y);
            cx.row(
                "np-apart-direct-lengths",
                &[
                    ("x", xi),
                    ("y", yi),
                    ("f", f),
                    ("g", g),
                    ("xs", xs),
                    ("ys", ys),
                ],
            );
            return;
        }
    };
    cx.row(rule, &[("x", xi), ("y", yi)]);
}

/// `NpApartInert(K, x)`: `ApartInert stage2 x`.
fn inert(cx: &mut Cx, x: &Expr, t: &ApartInert) {
    let xi = cx.e(x);
    match (t, x) {
        (ApartInert::Fvar, Expr::FVar(..)) => cx.keyed("np-apart-inert-fvar", &[("x", xi)]),
        (ApartInert::Family(_), Expr::Const(c, _)) => {
            view::stage(cx, 2, *c, 1);
            cx.keyed("np-apart-inert-family", &[("x", xi)]);
        }
        (ApartInert::App(head), Expr::App(f, _)) => {
            inert(cx, f, head);
            cx.keyed("np-apart-inert-app", &[("x", xi)]);
        }
        _ => panic!("ApartInert does not hold"),
    }
}
