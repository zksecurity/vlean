//! Rows of the main catalog's list relations that nested public rules read (N2 §0 "Existing
//! relations"): `Concat`, `Get`, `Spine`, `Apps` (`docs/rules.md` §1, lines 128–129, 219–220,
//! 324–327). Each function emits the whole chain that derives its fact and returns the result.

use vlean_conleche::expr::Expr;

use super::cx::Cx;
use super::sink::Id;

/// `Concat(a, b) = a ++ b`: `concat-nil` at `b = nil`, then one `concat-snoc` per entry of `b`.
pub fn concat(cx: &mut Cx, a: &[Id], b: &[Id]) -> Id {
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
