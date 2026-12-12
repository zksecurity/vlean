//! The `compare` rows (`docs/nested-public/compare.json`, `docs/nested-public/contract.md` §1.9):
//! one row per node of the derivation trees of `CompareAt`, `CompareDerivation`,
//! `TelescopeComparison`, `ScalarCompare`, `LevelShape`, `StreamCompareAt` and `LambdaTeleAt`
//! (`vlean_conleche::judgment::{compare, stream}`). Each function of a recursive judgment returns
//! the height of its conclusion.

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::compare::{
    wrapper_app, CompareAt, CompareDerivation, LevelShape, ScalarCompare, TelescopeComparison,
};
use vlean_conleche::judgment::stream::{LambdaTeleAt, StreamCompareAt};
use vlean_conleche::Nat;

use super::cx::{ps, stage, Cx, B};
use super::roots::Root;
use super::sink::Id;
use super::{infer, level, main, shift, view};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The observed `CompareAt`, `StreamCompareAt` and `LevelShape` checks.
pub fn roots(cx: &mut Cx) {
    let roots = cx.roots.clone();
    for r in roots.iter() {
        match r {
            Root::Compare { b, d, x, y, t } => {
                for &b in b {
                    compare_at(cx, b, *d, x, y, t);
                }
            }
            Root::Stream { b, d, x, y, t } => {
                for &b in b {
                    stream(cx, b, *d, x, y, t);
                }
            }
            Root::LevelShape { x, y, t } => level_shape(cx, x, y, t),
            _ => (),
        }
    }
}

fn next(hs: &[u64]) -> u64 {
    hs.iter().max().map_or(0, |h| h + 1)
}

/// `NpCmpAt(K, b, d, x, y)`: `CompareAt d x y` at bundle `b`.
pub fn compare_at(cx: &mut Cx, b: B, d: Nat, x: &Expr, y: &Expr, t: &CompareAt) {
    let (xi, yi) = (cx.e(x), cx.e(y));
    if !cx.first("NpCmpAt", &[b, d, xi, yi]) {
        return;
    }
    let h_c = derivation(cx, b, t.fuel, d, x, y, &t.deriv);
    // NestedPublicComparison.lean CompareAt
    cx.keyed(
        "np-compare-at",
        &[
            ("b", b),
            ("h_c", h_c),
            ("fuel", t.fuel),
            ("d", d),
            ("x", xi),
            ("y", yi),
        ],
    );
}

/// `NpCmp(K, b, h, fuel, d, x, y)`: `CompareDerivation fuel d x y`; returns `h`.
pub fn derivation(
    cx: &mut Cx,
    b: B,
    fuel: Nat,
    d: Nat,
    x: &Expr,
    y: &Expr,
    t: &CompareDerivation,
) -> u64 {
    let (xi, yi) = (cx.e(x), cx.e(y));
    cx.memo("NpCmp", vec![b, fuel, d, xi, yi], |cx| {
        derivation_at(cx, b, fuel, d, x, y, t)
    })
}

fn derivation_at(
    cx: &mut Cx,
    b: B,
    fuel: Nat,
    d: Nat,
    x: &Expr,
    y: &Expr,
    t: &CompareDerivation,
) -> u64 {
    let (xi, yi) = (cx.e(x), cx.e(y));
    match (t, x, y) {
        // NestedPublicComparison.lean CompareDerivation.scalar
        (CompareDerivation::Scalar(s), _, _) => {
            let h_s = scalar(cx, b, x, y, s);
            cx.keyed(
                "np-compare-cmp-scalar",
                &[
                    ("b", b),
                    ("h", h_s + 1),
                    ("fuel", fuel),
                    ("d", d),
                    ("x", xi),
                    ("y", yi),
                    ("h_s", h_s),
                ],
            );
            h_s + 1
        }
        // CompareDerivation.pi
        (CompareDerivation::Pi(tele), Expr::ForallE(a, bx), Expr::ForallE(a2, by)) => {
            let h_t = telescope(cx, b, fuel - 1, d, &[], a, bx, a2, by, tele);
            let ids = [&**a, &**bx, &**a2, &**by].map(|z| cx.e(z));
            let nil = cx.ea(&[]);
            cx.keyed(
                "np-compare-cmp-pi",
                &[
                    ("b", b),
                    ("h", h_t + 1),
                    ("fuel", fuel),
                    ("d", d),
                    ("x", xi),
                    ("y", yi),
                    ("a", ids[0]),
                    ("bx", ids[1]),
                    ("a2", ids[2]),
                    ("by", ids[3]),
                    ("nil", nil),
                    ("h_t", h_t),
                ],
            );
            h_t + 1
        }
        _ => panic!("a CompareDerivation tree that does not match its terms"),
    }
}

/// `.fvar d (t2.instantiateList fvs) :: fvs` and the fields of its construction: `opened`, `fv`,
/// `nil`, `one`, `fvs_prime` (`docs/nested-public/contract.md` §0 "Lists"); the extended list is
/// returned too.
fn open_cons(
    cx: &mut Cx,
    d: Nat,
    t2: &Expr,
    fvs: &[Expr],
) -> (Vec<(&'static str, u64)>, Vec<Expr>) {
    let opened = shift::inst_l(cx, t2, fvs, 0);
    let fv = expr::fvar(d, opened.clone());
    let fvi = cx.e(&fv);
    let fvs_ids: Vec<Id> = fvs.iter().map(|f| cx.e(f)).collect();
    let out = main::concat(cx, &[fvi], &fvs_ids);
    let (openedi, nil, one) = (cx.e(&opened), cx.ea(&[]), cx.ea(&[fvi]));
    let mut fvs2 = vec![fv];
    fvs2.extend(fvs.iter().cloned());
    (
        vec![
            ("opened", openedi),
            ("fv", fvi),
            ("nil", nil),
            ("one", one),
            ("fvs_prime", out),
        ],
        fvs2,
    )
}

/// `NpTele(K, b, h, fuel, d, fvs, a, x, a2, y)`: `TelescopeComparison fuel d fvs a x a2 y`;
/// returns `h`.
#[allow(clippy::too_many_arguments)]
pub fn telescope(
    cx: &mut Cx,
    b: B,
    fuel: Nat,
    d: Nat,
    fvs: &[Expr],
    a: &Expr,
    x: &Expr,
    a2: &Expr,
    y: &Expr,
    t: &TelescopeComparison,
) -> u64 {
    let left = shift::inst_l(cx, a, fvs, 0);
    let (opening, fvs2) = open_cons(cx, d, a2, fvs);
    let right = expr::instantiate_list(a2, fvs, 0);
    let head = cx.es(fvs);
    let ids = [a, x, a2, y, &left].map(|z| cx.e(z));
    let mut fields = vec![
        ("b", b),
        ("h", 0),
        ("fuel", fuel),
        ("d", d),
        ("fvs", head),
        ("a", ids[0]),
        ("x", ids[1]),
        ("a2", ids[2]),
        ("y", ids[3]),
    ];
    match (t, x, y) {
        // NestedPublicComparison.lean TelescopeComparison.next
        (TelescopeComparison::Next(domain, rest), Expr::ForallE(t1, bx), Expr::ForallE(t2, by)) => {
            let h_d = derivation(cx, b, fuel, d, &left, &right, domain);
            let h_r = telescope(cx, b, fuel - 1, d + 1, &fvs2, t1, bx, t2, by, rest);
            let h = next(&[h_d, h_r]);
            fields[1].1 = h;
            let z = [&**t1, &**bx, &**t2, &**by].map(|z| cx.e(z));
            fields.extend([("t", z[0]), ("bx", z[1]), ("t2", z[2]), ("by", z[3])]);
            fields.push(("left", ids[4]));
            fields.extend(opening);
            fields.extend([("h_d", h_d), ("h_r", h_r)]);
            cx.keyed("np-compare-tele-next", &fields);
            h
        }
        // TelescopeComparison.last
        (TelescopeComparison::Last(domain, body), _, _) => {
            let h_d = derivation(cx, b, fuel, d, &left, &right, domain);
            let ox = shift::inst_l(cx, x, &fvs2, 0);
            let oy = shift::inst_l(cx, y, &fvs2, 0);
            let h_b = derivation(cx, b, fuel, d + 1, &ox, &oy, body);
            let h = next(&[h_d, h_b]);
            fields[1].1 = h;
            fields.push(("left", ids[4]));
            fields.extend(opening);
            let (oxi, oyi) = (cx.e(&ox), cx.e(&oy));
            fields.extend([("ox", oxi), ("oy", oyi), ("h_d", h_d), ("h_b", h_b)]);
            cx.keyed("np-compare-tele-last", &fields);
            h
        }
        _ => panic!("a TelescopeComparison tree that does not match its terms"),
    }
}

/// `NpScalar(K, b, h, x, y)`: `ScalarCompare x y` at bundle `b`; returns `h`.
pub fn scalar(cx: &mut Cx, b: B, x: &Expr, y: &Expr, t: &ScalarCompare) -> u64 {
    let (s, p) = (stage(b), ps(b));
    match t {
        // NestedPublicComparison.lean ScalarCompare.levels
        ScalarCompare::Levels(ls) => {
            level_shape(cx, x, y, ls);
            let (xi, yi) = (cx.e(x), cx.e(y));
            cx.keyed(
                "np-compare-scalar-levels",
                &[("b", b), ("h", 0), ("x", xi), ("y", yi)],
            );
            0
        }
        // ScalarCompare.wrapper, ScalarCompare.wrapperRev
        ScalarCompare::Wrapper(c, _, _, l, value, r)
        | ScalarCompare::WrapperRev(c, _, _, l, value, r)
        | ScalarCompare::WrapperAlias(c, _, _, l, value, _, r)
        | ScalarCompare::WrapperAliasRev(c, _, _, l, value, _, r) => {
            let rev = matches!(
                t,
                ScalarCompare::WrapperRev(..) | ScalarCompare::WrapperAliasRev(..)
            );
            let (ty, wrapped) = if rev { (y, x) } else { (x, y) };
            assert!(*wrapped == wrapper_app(*c, l, ty, value));
            let (lvl, cv, cvalue) = view::defn(cx, *c);
            let alias = match t {
                ScalarCompare::WrapperAlias(_, _, _, _, _, body, _)
                | ScalarCompare::WrapperAliasRev(_, _, _, _, _, body, _) => {
                    let Expr::Const(slot, _) = ty else {
                        unreachable!()
                    };
                    let (lvl, cv, _) = view::defn(cx, *slot);
                    let Expr::Sort(u) = &cv.ty else {
                        unreachable!()
                    };
                    infer::rigid(cx, s, p, body, r);
                    Some([
                        ("alias", cx.slot(*slot)),
                        ("alias_lvl", lvl),
                        ("alias_type", cx.e_in(&cv.ty, &[])),
                        ("alias_sort", cx.l_in(u, &[])),
                        ("body", cx.e(body)),
                    ])
                }
                _ => {
                    infer::rigid(cx, s, p, ty, r);
                    None
                }
            };
            let ps_c = cv.level_params.clone();
            let (Expr::ForallE(ca, pb), Expr::Lam(su, inner)) = (&cv.ty, &cvalue) else {
                panic!("a wrapper of another shape");
            };
            let (Expr::ForallE(bb, sv), Expr::Sort(_), Expr::Lam(second, b1)) =
                (&**pb, &**su, &**inner)
            else {
                panic!("a wrapper of another shape");
            };
            let Expr::Sort(v) = &**sv else {
                panic!("a wrapper of another shape");
            };
            let raw = [
                &cv.ty, &cvalue, &**ca, &**pb, &**bb, &**sv, &**su, &**inner, &**second, &**b1,
            ]
            .map(|z| cx.e_in(z, &ps_c));
            let (vi, pu) = (cx.l_in(v, &ps_c), cx.param(0));
            let (slot, li) = (cx.slot(*c), cx.l(l));
            let (us, nil) = (cx.la(&[li]), cx.la(&[]));
            let head = cx.cnst(slot, us);
            let (tyi, vali) = (cx.e(ty), cx.e(value));
            let partial = cx.app(head, tyi);
            let wrappedi = cx.app(partial, vali);
            let mut fields = vec![
                ("b", b),
                ("ps", p),
                ("h", 0),
                ("type", tyi),
                ("value", vali),
                ("c", slot),
                ("us", us),
                ("nil", nil),
                ("level", li),
                ("head", head),
                ("partial", partial),
                ("wrapped", wrappedi),
                ("lvl", lvl),
                ("ctype", raw[0]),
                ("cvalue", raw[1]),
                ("a", raw[2]),
                ("pb", raw[3]),
                ("bb", raw[4]),
                ("sv", raw[5]),
                ("v", vi),
                ("su", raw[6]),
                ("pu", pu),
                ("inner", raw[7]),
                ("second", raw[8]),
                ("b1", raw[9]),
            ];
            let rule = match (alias, rev) {
                (Some(_), true) => "np-compare-scalar-wrapper-alias-rev",
                (Some(_), false) => "np-compare-scalar-wrapper-alias",
                (None, true) => "np-compare-scalar-wrapper-rev",
                (None, false) => "np-compare-scalar-wrapper",
            };
            if let Some(extra) = alias {
                fields.extend(extra);
            }
            cx.keyed(rule, &fields);
            0
        }
        // ScalarCompare.alias, ScalarCompare.aliasRev
        ScalarCompare::Alias(c, r) | ScalarCompare::AliasRev(c, r) => {
            let rev = matches!(t, ScalarCompare::AliasRev(..));
            let ty = if rev { x } else { y };
            let (lvl, cv, _) = view::defn(cx, *c);
            infer::rigid(cx, s, p, ty, r);
            let Expr::Sort(u) = &cv.ty else {
                panic!("an alias whose type is not a sort");
            };
            let (slot, nil) = (cx.slot(*c), cx.la(&[]));
            let cnst = cx.cnst(slot, nil);
            let (tyi, ctype, ui) = (cx.e(ty), cx.e_in(&cv.ty, &[]), cx.l_in(u, &[]));
            cx.keyed(
                if rev {
                    "np-compare-scalar-alias-rev"
                } else {
                    "np-compare-scalar-alias"
                },
                &[
                    ("b", b),
                    ("ps", p),
                    ("h", 0),
                    ("type", tyi),
                    ("c", slot),
                    ("nil", nil),
                    ("cnst", cnst),
                    ("lvl", lvl),
                    ("ctype", ctype),
                    ("u", ui),
                ],
            );
            0
        }
        // ScalarCompare.head
        ScalarCompare::Head(ty, r, left, right) => {
            infer::rigid(cx, s, p, ty, r);
            let h_x = infer::hr(cx, x, ty, left);
            let h_y = infer::hr(cx, y, ty, right);
            // The arms of `Bool.or`: `true || _` (left), `false || nonProofHead view y` (right).
            let right = !infer::non_proof(cx, b, x);
            if right {
                assert!(
                    infer::non_proof(cx, b, y),
                    "nonProofHead is false on both sides"
                );
            }
            let h = next(&[h_x, h_y]);
            let ids = [x, y, ty].map(|z| cx.e(z));
            cx.keyed(
                if right {
                    "np-compare-scalar-head-right"
                } else {
                    "np-compare-scalar-head-left"
                },
                &[
                    ("b", b),
                    ("ps", p),
                    ("h", h),
                    ("x", ids[0]),
                    ("y", ids[1]),
                    ("type", ids[2]),
                    ("h_x", h_x),
                    ("h_y", h_y),
                ],
            );
            h
        }
    }
}

/// `NpLS(x, y)`: `LevelShape x y`.
pub fn level_shape(cx: &mut Cx, x: &Expr, y: &Expr, t: &LevelShape) {
    let (xi, yi) = (cx.e(x), cx.e(y));
    match (t, x, y) {
        // NestedPublicComparison.lean LevelShape.refl
        (LevelShape::Refl, _, _) => cx.row("np-compare-ls-refl", &[("e", xi)]),
        // LevelShape.sort
        (LevelShape::Sort, Expr::Sort(u), Expr::Sort(v)) => {
            level::cl_eq(cx, u, v);
            let (ui, vi) = (cx.l(u), cx.l(v));
            cx.row(
                "np-compare-ls-sort",
                &[("x", xi), ("y", yi), ("u", ui), ("v", vi)],
            );
        }
        // LevelShape.pi
        (LevelShape::Pi(dt, bt), Expr::ForallE(a, bx), Expr::ForallE(a2, by)) => {
            level_shape(cx, a, a2, dt);
            level_shape(cx, bx, by, bt);
            let ids = [&**a, &**bx, &**a2, &**by].map(|z| cx.e(z));
            cx.row(
                "np-compare-ls-pi",
                &[
                    ("x", xi),
                    ("y", yi),
                    ("a", ids[0]),
                    ("bx", ids[1]),
                    ("a2", ids[2]),
                    ("by", ids[3]),
                ],
            );
        }
        _ => panic!("a LevelShape tree that does not match its terms"),
    }
}

/// `NpStream(K, b, h, d, x, y)`: `StreamCompareAt d x y` at bundle `b`; returns `h`.
pub fn stream(cx: &mut Cx, b: B, d: Nat, x: &Expr, y: &Expr, t: &StreamCompareAt) -> u64 {
    let (xi, yi) = (cx.e(x), cx.e(y));
    cx.memo("NpStreamCmp", vec![b, d, xi, yi], |cx| {
        stream_at(cx, b, d, x, y, t)
    })
}

fn stream_at(cx: &mut Cx, b: B, d: Nat, x: &Expr, y: &Expr, t: &StreamCompareAt) -> u64 {
    let (xi, yi) = (cx.e(x), cx.e(y));
    match (t, x, y) {
        // NestedPublicStreamComparison.lean StreamCompareAt, first disjunct
        (StreamCompareAt::Compare(c), _, _) => {
            compare_at(cx, b, d, x, y, c);
            cx.keyed(
                "np-compare-stream-cmp",
                &[("b", b), ("h", 0), ("d", d), ("x", xi), ("y", yi)],
            );
            0
        }
        // StreamCompareAt, second disjunct
        (StreamCompareAt::Lambda(n, tele), Expr::Lam(t1, xb), Expr::Lam(t2, yb)) => {
            let h_l = lambda_tele(cx, b, *n, d, &[], t1, xb, t2, yb, tele);
            let ids = [&**t1, &**xb, &**t2, &**yb].map(|z| cx.e(z));
            let nil = cx.ea(&[]);
            cx.keyed(
                "np-compare-stream-lam",
                &[
                    ("b", b),
                    ("h", h_l + 1),
                    ("d", d),
                    ("x", xi),
                    ("y", yi),
                    ("n", *n),
                    ("t", ids[0]),
                    ("xb", ids[1]),
                    ("t2", ids[2]),
                    ("yb", ids[3]),
                    ("nil", nil),
                    ("h_l", h_l),
                ],
            );
            h_l + 1
        }
        _ => panic!("a StreamCompareAt tree that does not match its terms"),
    }
}

/// `NpLamTele(K, b, h, n, d, fvs, t1, x, t2, y)`: `LambdaTeleAt n d fvs t1 x t2 y`; returns `h`.
#[allow(clippy::too_many_arguments)]
pub fn lambda_tele(
    cx: &mut Cx,
    b: B,
    n: Nat,
    d: Nat,
    fvs: &[Expr],
    t1: &Expr,
    x: &Expr,
    t2: &Expr,
    y: &Expr,
    t: &LambdaTeleAt,
) -> u64 {
    let left = shift::inst_l(cx, t1, fvs, 0);
    let right = expr::instantiate_list(t2, fvs, 0);
    let (opening, fvs2) = open_cons(cx, d, t2, fvs);
    let fvsi = cx.es(fvs);
    let ids = [t1, x, t2, y, &left].map(|z| cx.e(z));
    let mut fields = vec![
        ("b", b),
        ("h", 0),
        ("n", n),
        ("d", d),
        ("fvs", fvsi),
        ("t1", ids[0]),
        ("x", ids[1]),
        ("t2", ids[2]),
        ("y", ids[3]),
    ];
    match (t, x, y) {
        // NestedPublicStreamComparison.lean LambdaTeleAt.peel
        (LambdaTeleAt::Peel(domain, rest), Expr::Lam(a, cxb), Expr::Lam(a2, cy)) => {
            compare_at(cx, b, d, &left, &right, domain);
            let h_r = lambda_tele(cx, b, n - 1, d + 1, &fvs2, a, cxb, a2, cy, rest);
            let z = [&**a, &**cxb, &**a2, &**cy].map(|z| cx.e(z));
            fields[1].1 = h_r + 1;
            fields.extend([("a", z[0]), ("cx", z[1]), ("a2", z[2]), ("cy", z[3])]);
            fields.push(("left", ids[4]));
            fields.extend(opening);
            fields.push(("h_r", h_r));
            cx.keyed("np-compare-lam-peel", &fields);
            h_r + 1
        }
        // LambdaTeleAt.stop
        (LambdaTeleAt::Stop(domain, ty, typed), _, _) => {
            compare_at(cx, b, d, &left, &right, domain);
            let body = shift::inst_l(cx, x, &fvs2, 0);
            shift::inst_l(cx, y, &fvs2, 0);
            let h_i = infer::infer(cx, b, d + 1, &body, ty, typed);
            fields[1].1 = h_i + 1;
            fields.remove(2);
            let (bi, tyi) = (cx.e(&body), cx.e(ty));
            fields.extend([("body", bi), ("ty", tyi), ("left", ids[4])]);
            fields.extend(opening);
            fields.push(("h_i", h_i));
            cx.keyed("np-compare-lam-stop", &fields);
            h_i + 1
        }
        _ => panic!("a LambdaTeleAt tree that does not match its terms"),
    }
}
