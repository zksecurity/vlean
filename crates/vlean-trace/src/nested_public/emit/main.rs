//! Rows of the main catalog's list relations that nested public rules read
//! (`docs/nested-public/contract.md` §0 "Existing relations"): `Concat`, `Get`, `Spine`, `Apps`
//! (`docs/rules.md` §1, lines 128–129, 219–220, 324–327). Each function emits the whole chain that
//! derives its fact and returns the result.

use vlean_conleche::expr::Expr;

use super::cx::Cx;
use super::sink::Id;

/// `Concat(a, b) = a ++ b`: `concat-nil` at `b = nil`, then one `concat-snoc` per entry of `b`.
pub fn concat(cx: &mut Cx, a: &[Id], b: &[Id]) -> Id {
    let (aa, bb) = (cx.ea(a), cx.ea(b));
    cx.memo("Concat", vec![aa, bb], |cx| concat_chain(cx, a, b))
}

fn concat_chain(cx: &mut Cx, a: &[Id], b: &[Id]) -> Id {
    let aa = cx.ea(a);
    let nil = cx.ea(&[]);
    cx.row("concat-nil", &[("a", aa), ("b", nil)]);
    let mut q = aa;
    for (j, &x) in b.iter().enumerate() {
        let bp = cx.ea(&b[..j]);
        let bb = cx.ea(&b[..=j]);
        let mut whole = a.to_vec();
        whole.extend_from_slice(&b[..=j]);
        let out = cx.ea(&whole);
        cx.row(
            "concat-snoc",
            &[
                ("a", aa),
                ("b", bb),
                ("p", bp),
                ("out", out),
                ("q", q),
                ("x", x),
            ],
        );
        q = out;
    }
    q
}

/// `Get(xs, i) = xs[i]`: `get-last` at the prefix ending in `xs[i]`, then one `get-prev` per
/// later entry.
pub fn get(cx: &mut Cx, xs: &[Id], i: usize) -> Id {
    let all = cx.ea(xs);
    cx.memo("Get", vec![all, i as u64], |cx| get_chain(cx, xs, i))
}

fn get_chain(cx: &mut Cx, xs: &[Id], i: usize) -> Id {
    let e = xs[i];
    let p = cx.ea(&xs[..i]);
    let a = cx.ea(&xs[..=i]);
    cx.row("get-last", &[("a", a), ("p", p), ("e", e), ("i", i as u64)]);
    for j in i + 1..xs.len() {
        let p = cx.ea(&xs[..j]);
        let a = cx.ea(&xs[..=j]);
        cx.row(
            "get-prev",
            &[
                ("a", a),
                ("p", p),
                ("e", e),
                ("tail", xs[j]),
                ("i", i as u64),
            ],
        );
    }
    e
}

/// `Spine(e) = (head, args)` of a judged term: `spine-head` at the head, one `spine-app` per
/// application. Returns the ids of the head and of the argument array.
pub fn spine(cx: &mut Cx, e: &Expr) -> (Id, Id) {
    match e {
        Expr::App(f, a) => {
            let (h, args) = spine(cx, f);
            let (ei, fi, ai) = (cx.e(e), cx.e(f), cx.e(a));
            let mut ids = array_ids(cx, f);
            ids.push(ai);
            let args2 = cx.ea(&ids);
            cx.row(
                "spine-app",
                &[
                    ("e", ei),
                    ("f", fi),
                    ("a", ai),
                    ("h", h),
                    ("as", args),
                    ("as_prime", args2),
                ],
            );
            (h, args2)
        }
        _ => {
            let ei = cx.e(e);
            let nil = cx.ea(&[]);
            cx.row("spine-head", &[("e", ei), ("as", nil)]);
            (ei, nil)
        }
    }
}

/// The ids of the arguments of the spine of `e`.
fn array_ids(cx: &mut Cx, e: &Expr) -> Vec<Id> {
    match e {
        Expr::App(f, a) => {
            let mut ids = array_ids(cx, f);
            ids.push(cx.e(a));
            ids
        }
        _ => vec![],
    }
}

/// `Apps(f, xs) = f xs₀ … xsₙ₋₁`: `apps-nil`, then one `apps-snoc` per argument.
pub fn apps(cx: &mut Cx, f: Id, xs: &[Id]) -> Id {
    let nil = cx.ea(&[]);
    cx.row("apps-nil", &[("f", f), ("xs", nil)]);
    let mut g = f;
    for j in 0..xs.len() {
        let p = cx.ea(&xs[..j]);
        let xa = cx.ea(&xs[..=j]);
        let out = cx.app(g, xs[j]);
        cx.row(
            "apps-snoc",
            &[
                ("f", f),
                ("xs", xa),
                ("p", p),
                ("x", xs[j]),
                ("g", g),
                ("out", out),
            ],
        );
        g = out;
    }
    g
}

/// `ArrayReverse(xs, out)`: `reverse-nil` at the empty prefix, then one `reverse-snoc` per entry
/// (`docs/rules.md` §1). Returns the id of `out`.
pub fn reverse(cx: &mut Cx, xs: &[Id]) -> Id {
    let nil = cx.ea(&[]);
    cx.row("reverse-nil", &[("xs", nil)]);
    let mut prev = nil;
    for j in 0..xs.len() {
        let (p, a) = (cx.ea(&xs[..j]), cx.ea(&xs[..=j]));
        let args = cx.ea(&[xs[j]]);
        let mut rev: Vec<Id> = xs[..=j].to_vec();
        rev.reverse();
        let out = concat(cx, &[xs[j]], &rev[1..]);
        cx.row(
            "reverse-snoc",
            &[
                ("x", xs[j]),
                ("args", args),
                ("nil", nil),
                ("out", out),
                ("p", p),
                ("prev", prev),
                ("xs", a),
            ],
        );
        prev = out;
    }
    prev
}

/// `LevelParams(us, start)` for `us = [param start, …, param (start + n - 1)]`: `lparams-nil`,
/// then one `lparams-snoc` per entry (`docs/rules.md` §1). Returns the id of `us`.
pub fn level_params(cx: &mut Cx, start: u64, n: u64) -> Id {
    let ps: Vec<Id> = (0..n).map(|i| cx.param(start + i)).collect();
    let nil = cx.la(&[]);
    cx.row("lparams-nil", &[("us", nil), ("start", start)]);
    for j in 0..ps.len() {
        let (p, us) = (cx.la(&ps[..j]), cx.la(&ps[..=j]));
        cx.row(
            "lparams-snoc",
            &[("u", ps[j]), ("p", p), ("us", us), ("start", start)],
        );
    }
    cx.la(&ps)
}
