//! The `tele` rows (`docs/nested-public/tele.json`, `docs/nested-public/contract.md` §1.4): list
//! prefixes and suffixes and the telescope functions, one row per equation of the function, a list
//! `a :: as` being the array `Concat([a], as)`. Functions on lists take the entries' store ids;
//! functions returning an `Option` emit rows only for `some` (the buses hold only `some`).

use vlean_conleche::expr::{self, Expr};
use vlean_conleche::{add, len, Nat};

use super::cx::Cx;
use super::sink::Id;
use super::{main, shift};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

/// The fields `nil`, `single` of `a :: tail = out`, emitting `Concat([a], tail) = out`.
fn cons(cx: &mut Cx, a: Id, tail: &[Id]) -> (Id, Id, Id) {
    let out = main::concat(cx, &[a], tail);
    (cx.ea(&[]), cx.ea(&[a]), out)
}

/// `NpTake(xs, m, p)`: `p = xs.take m` (core `List.take`); returns `p`.
pub fn take(cx: &mut Cx, xs: &[Id], m: Nat) -> Id {
    let xsi = cx.ea(xs);
    match (m, xs.split_first()) {
        // `| 0, _ => []`
        (0, _) => {
            let p = cx.ea(&[]);
            cx.row("np-tele-take-zero", &[("p", p), ("xs", xsi)]);
            p
        }
        // `| _+1, [] => []`
        (_, None) => {
            cx.row("np-tele-take-nil", &[("p", xsi), ("xs", xsi), ("n", m - 1)]);
            xsi
        }
        // `| n+1, a::as => a :: take n as`
        (_, Some((&a, tail))) => {
            let q = take(cx, tail, m - 1);
            let qs: Vec<Id> = tail[..tail.len().min((m - 1) as usize)].to_vec();
            let (nil, single, _) = cons(cx, a, tail);
            let (_, _, p) = cons(cx, a, &qs);
            let ti = cx.ea(tail);
            cx.row(
                "np-tele-take-cons",
                &[
                    ("a", a),
                    ("nil", nil),
                    ("p", p),
                    ("q", q),
                    ("single", single),
                    ("tail", ti),
                    ("xs", xsi),
                    ("n", m - 1),
                ],
            );
            p
        }
    }
}

/// `NpDropL(xs, m, ys)`: `ys = xs.drop m` (core `List.drop`); returns `ys`.
pub fn drop_l(cx: &mut Cx, xs: &[Id], m: Nat) -> Id {
    let xsi = cx.ea(xs);
    match (m, xs.split_first()) {
        // `| 0, as => as`
        (0, _) => {
            cx.row("np-tele-dropl-zero", &[("xs", xsi)]);
            xsi
        }
        // `| _+1, [] => []`
        (_, None) => {
            cx.row(
                "np-tele-dropl-nil",
                &[("xs", xsi), ("ys", xsi), ("n", m - 1)],
            );
            xsi
        }
        // `| n+1, _::as => drop n as`
        (_, Some((&a, tail))) => {
            let ys = drop_l(cx, tail, m - 1);
            let (nil, single, _) = cons(cx, a, tail);
            let ti = cx.ea(tail);
            cx.row(
                "np-tele-dropl-cons",
                &[
                    ("a", a),
                    ("nil", nil),
                    ("single", single),
                    ("tail", ti),
                    ("xs", xsi),
                    ("ys", ys),
                    ("n", m - 1),
                ],
            );
            ys
        }
    }
}

/// `NpStrip(e, n, ds, body)`: `stripPis n e = some (ds, body)` (`Kernel/ExprOps.lean:881`), or
/// `NpStripL`, `stripLams` (`:873`), when `lams`.
pub fn strip(cx: &mut Cx, lams: bool, e: &Expr, n: Nat) -> Option<(Vec<Expr>, Expr)> {
    let name = if lams { "stripl" } else { "strip" };
    let ei = cx.e(e);
    // Recursor checks repeatedly strip the same long telescopes. Once their
    // rows exist, just return the requested domains in the caller's representation.
    if !cx.first(if lams { "NpStripL" } else { "NpStrip" }, &[ei, n]) {
        return if lams {
            expr::strip_lams(n, e)
        } else {
            expr::strip_pis(n, e)
        };
    }
    match (n, e) {
        // `| 0, e => some ([], e)`
        (0, _) => {
            let ds = cx.ea(&[]);
            cx.row(&format!("np-tele-{name}-zero"), &[("e", ei), ("ds", ds)]);
            Some((vec![], e.clone()))
        }
        // `| k + 1, .forallE ty b => (stripPis k b).map fun (bs, e) => (ty :: bs, e)` (`.lam`
        // for `stripLams`)
        (_, Expr::ForallE(ty, b)) if !lams => strip_step(cx, lams, e, ty, b, n),
        (_, Expr::Lam(ty, b)) if lams => strip_step(cx, lams, e, ty, b, n),
        // `| _, _ => none`
        _ => None,
    }
}

fn strip_step(
    cx: &mut Cx,
    lams: bool,
    e: &Expr,
    ty: &Expr,
    b: &Expr,
    n: Nat,
) -> Option<(Vec<Expr>, Expr)> {
    let (bs, body) = strip(cx, lams, b, n - 1)?;
    let bsi: Vec<Id> = bs.iter().map(|x| cx.e(x)).collect();
    let (ei, tyi, bi, bodyi) = (cx.e(e), cx.e(ty), cx.e(b), cx.e(&body));
    let (nil, single, ds) = cons(cx, tyi, &bsi);
    let bsa = cx.ea(&bsi);
    let name = if lams { "stripl" } else { "strip" };
    cx.row(
        &format!("np-tele-{name}-step"),
        &[
            ("b", bi),
            ("body", bodyi),
            ("e", ei),
            ("ty", tyi),
            ("bs", bsa),
            ("ds", ds),
            ("nil", nil),
            ("single", single),
            ("k", n - 1),
        ],
    );
    let mut ds = vec![ty.clone()];
    ds.extend(bs);
    Some((ds, body))
}

/// `NpPiAll(e, n, ds, res)`: `piBinders e = (ds, res)`, `n = |ds|`
/// (`Kernel/Inductives/FieldTele.lean:47`).
pub fn pi_all(cx: &mut Cx, e: &Expr) -> (Vec<Expr>, Expr) {
    let ei = cx.e(e);
    if !cx.first("NpPiAll", &[ei]) {
        return expr::pi_binders(e);
    }
    match e {
        // `| .forallE ty b => let (bs, e) := piBinders b; (ty :: bs, e)`
        Expr::ForallE(ty, b) => {
            let (bs, res) = pi_all(cx, b);
            let bsi: Vec<Id> = bs.iter().map(|x| cx.e(x)).collect();
            let (tyi, bi, resi) = (cx.e(ty), cx.e(b), cx.e(&res));
            let (nil, single, ds) = cons(cx, tyi, &bsi);
            let bsa = cx.ea(&bsi);
            cx.row(
                "np-tele-piall-step",
                &[
                    ("b", bi),
                    ("e", ei),
                    ("res", resi),
                    ("ty", tyi),
                    ("bs", bsa),
                    ("ds", ds),
                    ("nil", nil),
                    ("single", single),
                    ("k", len(bs.len())),
                ],
            );
            let mut ds = vec![(**ty).clone()];
            ds.extend(bs);
            (ds, res)
        }
        // `| e => ([], e)`
        _ => {
            let ds = cx.ea(&[]);
            cx.row("np-tele-piall-stop", &[("e", ei), ("ds", ds)]);
            (vec![], e.clone())
        }
    }
}

/// [`pi_all`] of a view entry's raw term `e` over its universe names `ps` (`NpPiAll` reads the
/// term structurally, in either representation).
pub fn pi_all_in(cx: &mut Cx, ps: &[vlean_conleche::Name], e: &Expr) -> (Vec<Expr>, Expr) {
    cx.raw_in(ps, |cx| pi_all(cx, e))
}

/// `NpOpen(e, n, i, fvs, body)`: `openPisAtFvars n e i = some (fvs, body)`
/// (`Kernel/CoreDefs.lean:849`).
pub fn open(cx: &mut Cx, e: &Expr, n: Nat, i: Nat) -> Option<(Vec<Expr>, Expr)> {
    let ei = cx.e(e);
    match (n, e) {
        // `| 0, e, _ => some ([], e)`
        (0, _) => {
            let fvs = cx.ea(&[]);
            cx.row("np-tele-open-zero", &[("e", ei), ("fvs", fvs), ("i", i)]);
            Some((vec![], e.clone()))
        }
        // `| n + 1, .forallE dom body, i => let fv := .fvar i dom; match openPisAtFvars n
        // (body.instantiate1 fv) (i + 1) with | some (fvs, e) => some (fv :: fvs, e) | none => none`
        (_, Expr::ForallE(dom, b)) => {
            let fv = expr::fvar(i, (**dom).clone());
            let b2 = shift::inst1(cx, b, &fv, 0);
            let (rest, body) = open(cx, &b2, n - 1, add(i, 1))?;
            let resti: Vec<Id> = rest.iter().map(|x| cx.e(x)).collect();
            let (fvi, b2i, bi, domi, bodyi) =
                (cx.e(&fv), cx.e(&b2), cx.e(b), cx.e(dom), cx.e(&body));
            let (nil, single, fvs) = cons(cx, fvi, &resti);
            let resta = cx.ea(&resti);
            cx.row(
                "np-tele-open-step",
                &[
                    ("b", bi),
                    ("b_prime", b2i),
                    ("body", bodyi),
                    ("dom", domi),
                    ("e", ei),
                    ("fv", fvi),
                    ("fvs", fvs),
                    ("nil", nil),
                    ("rest", resta),
                    ("single", single),
                    ("i", i),
                    ("k", n - 1),
                ],
            );
            let mut fvs = vec![fv];
            fvs.extend(rest);
            Some((fvs, body))
        }
        // `| _, _, _ => none`
        _ => None,
    }
}

/// `NpInstPis(xs, e, out)`: `instPisWith xs e = some out` (`Kernel/Inductives/Positivity.lean:274`).
pub fn inst_pis(cx: &mut Cx, xs: &[Expr], e: &Expr) -> Option<Expr> {
    let (xsi, ei) = (cx.es(xs), cx.e(e));
    match (xs.split_first(), e) {
        // `| [], e => some e`
        (None, _) => {
            cx.row("np-tele-instpis-nil", &[("e", ei), ("xs", xsi)]);
            Some(e.clone())
        }
        // `| a :: as, .forallE _ body => instPisWith as (body.instantiate1 a)`
        (Some((a, tail)), Expr::ForallE(_, b)) => {
            let b2 = shift::inst1(cx, b, a, 0);
            let out = inst_pis(cx, tail, &b2)?;
            let tl: Vec<Id> = tail.iter().map(|x| cx.e(x)).collect();
            let (ai, bi, b2i, oi) = (cx.e(a), cx.e(b), cx.e(&b2), cx.e(&out));
            let (nil, single, _) = cons(cx, ai, &tl);
            let ti = cx.ea(&tl);
            cx.row(
                "np-tele-instpis-step",
                &[
                    ("a", ai),
                    ("b", bi),
                    ("b_prime", b2i),
                    ("e", ei),
                    ("out", oi),
                    ("nil", nil),
                    ("single", single),
                    ("tail", ti),
                    ("xs", xsi),
                ],
            );
            Some(out)
        }
        // `| _ :: _, _ => none`
        _ => None,
    }
}

/// `NpPiDomsWith(xs, e, ds, rest)`: `targetPiDomsWith xs e = some ds`, `rest` the term the list
/// runs out on (`Kernel/Inductives/RecCheck.lean:412`).
pub fn pi_doms_with(cx: &mut Cx, xs: &[Expr], e: &Expr) -> Option<(Vec<Expr>, Expr)> {
    let (xsi, ei) = (cx.es(xs), cx.e(e));
    match (xs.split_first(), e) {
        // `| [], _ => some []`
        (None, _) => {
            let ds = cx.ea(&[]);
            cx.row("np-tele-pdw-nil", &[("e", ei), ("ds", ds), ("xs", xsi)]);
            Some((vec![], e.clone()))
        }
        // `| x :: xs, .forallE d b => (d :: ·) <$> targetPiDomsWith xs (b.instantiate1 x)`
        (Some((x, tail)), Expr::ForallE(d, b)) => {
            let b2 = shift::inst1(cx, b, x, 0);
            let (ws, rest) = pi_doms_with(cx, tail, &b2)?;
            let tl: Vec<Id> = tail.iter().map(|y| cx.e(y)).collect();
            let wsi: Vec<Id> = ws.iter().map(|y| cx.e(y)).collect();
            let (xi, di, bi, b2i, resti) = (cx.e(x), cx.e(d), cx.e(b), cx.e(&b2), cx.e(&rest));
            let (nil, single, _) = cons(cx, xi, &tl);
            let (_, d_single, ds) = cons(cx, di, &wsi);
            let (ti, wa) = (cx.ea(&tl), cx.ea(&wsi));
            cx.row(
                "np-tele-pdw-step",
                &[
                    ("b", bi),
                    ("b_prime", b2i),
                    ("d", di),
                    ("e", ei),
                    ("rest", resti),
                    ("x", xi),
                    ("d_single", d_single),
                    ("ds", ds),
                    ("nil", nil),
                    ("single", single),
                    ("tail", ti),
                    ("ws", wa),
                    ("xs", xsi),
                ],
            );
            let mut ds = vec![(**d).clone()];
            ds.extend(ws);
            Some((ds, rest))
        }
        // `| _ :: _, _ => none`
        _ => None,
    }
}

/// `NpBvarSeq(xs, top)` for `xs = [bvar(top-1), …, bvar(top-n)]` (`docs/nested-public/contract.md`
/// §1.4), entry by entry; returns `xs`.
pub fn bvar_seq(cx: &mut Cx, n: Nat, top: Nat) -> Vec<Expr> {
    assert!(n <= top, "NpBvarSeq past its top");
    let xs: Vec<Expr> = (1..=n).map(|j| expr::bvar(top - j)).collect();
    let ids: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
    let nil = cx.ea(&[]);
    cx.row("np-tele-bvarseq-nil", &[("xs", nil), ("top", top)]);
    for j in 1..=ids.len() {
        let (p, a) = (cx.ea(&ids[..j - 1]), cx.ea(&ids[..j]));
        cx.row(
            "np-tele-bvarseq-snoc",
            &[("x", ids[j - 1]), ("p", p), ("xs", a), ("top", top)],
        );
    }
    xs
}

/// `NpFvarSeq(xs, base)` for `xs = [fvar(base, sort zero), …, fvar(base+n-1, sort zero)]`
/// (`docs/nested-public/contract.md` §1.4), entry by entry; returns `xs`.
pub fn fvar_seq(cx: &mut Cx, n: Nat, base: Nat) -> Vec<Expr> {
    let xs: Vec<Expr> = (0..n)
        .map(|j| expr::fvar(add(base, j), expr::sort0()))
        .collect();
    let ids: Vec<Id> = xs.iter().map(|x| cx.e(x)).collect();
    let s = cx.e(&expr::sort0());
    let l = cx.l(&vlean_conleche::level::Level::Zero);
    let nil = cx.ea(&[]);
    cx.row("np-tele-fvarseq-nil", &[("xs", nil), ("base", base)]);
    for j in 1..=ids.len() {
        let (p, a) = (cx.ea(&ids[..j - 1]), cx.ea(&ids[..j]));
        cx.row(
            "np-tele-fvarseq-snoc",
            &[
                ("s", s),
                ("x", ids[j - 1]),
                ("l", l),
                ("p", p),
                ("xs", a),
                ("base", base),
            ],
        );
    }
    xs
}
