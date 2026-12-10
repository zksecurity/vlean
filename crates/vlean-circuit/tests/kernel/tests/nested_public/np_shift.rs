//! Controls of the `shift` rules (`docs/nested-public/shift.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.
use std::rc::Rc;

use vlean_cert::{ArrayNode, LevelNode};
use vlean_circuit::air::Bus;
use vlean_conleche::expr::{self as cl, Expr as Cl};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/shift.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-shift-inst1-skip",
    "np-shift-inst1-eq",
    "np-shift-inst1-gt",
    "np-shift-inst1-app",
    "np-shift-inst1-lam",
    "np-shift-inst1-pi",
    "np-shift-inst1-let",
    "np-shift-inst1-proj",
    "np-shift-instl-skip",
    "np-shift-instl-hit",
    "np-shift-instl-high",
    "np-shift-instl-app",
    "np-shift-instl-lam",
    "np-shift-instl-pi",
    "np-shift-instl-let",
    "np-shift-instl-proj",
    "np-shift-lift-skip",
    "np-shift-lift-var",
    "np-shift-lift-app",
    "np-shift-lift-lam",
    "np-shift-lift-pi",
    "np-shift-lift-let",
    "np-shift-lift-proj",
    "np-shift-instlift-skip",
    "np-shift-instlift-hit",
    "np-shift-instlift-high",
    "np-shift-instlift-app",
    "np-shift-instlift-lam",
    "np-shift-instlift-pi",
    "np-shift-instlift-let",
    "np-shift-instlift-proj",
    "np-shift-drop-zero",
    "np-shift-drop-step",
    "np-shift-abs1-skip",
    "np-shift-abs1-hit",
    "np-shift-abs1-keep",
    "np-shift-abs1-app",
    "np-shift-abs1-lam",
    "np-shift-abs1-pi",
    "np-shift-abs1-let",
    "np-shift-abs1-proj",
    "np-shift-abspre-zero",
    "np-shift-abspre-step",
    "np-shift-linst-skip",
    "np-shift-linst-fvar",
    "np-shift-linst-sort",
    "np-shift-linst-const",
    "np-shift-linst-app",
    "np-shift-linst-lam",
    "np-shift-linst-pi",
    "np-shift-linst-let",
    "np-shift-linst-proj",
    "np-shift-map-nil",
    "np-shift-map-inst1",
    "np-shift-map-lift",
    "np-shift-map-liftj",
    "np-shift-map-drop",
    "np-shift-map-droplift",
    "np-shift-map-abspre",
    "np-shift-map-repf",
    "np-shift-map-linst",
    "np-shift-map-fvtype-fvar",
    "np-shift-map-fvtype-other",
    "np-shift-map-instlift",
    "np-shift-map-erase",
    "np-shift-closet-nil",
    "np-shift-closet-cons",
    "np-shift-closel-nil",
    "np-shift-closel-cons",
];

/// Add the rows deriving `NpInst1(e, v, d) = out` and return `out`. The rule is chosen by the
/// shape of `e`, preferring `skip` whenever it applies.
fn inst1(rows: &mut Rows, e: u64, v: u64, d: u64) -> u64 {
    let base = [("e", e), ("v", v), ("d", d)];
    if rows.expr(e).lbr <= d {
        rows.row("np-shift-inst1-skip", &base);
        return e;
    }
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index } if index == d => {
            rows.row("np-shift-inst1-eq", &base);
            v
        }
        ExprNode::Bvar { index } => {
            let out = rows.bvar(index - 1);
            let fields = [base.as_slice(), &[("i", index), ("out", out)]].concat();
            rows.row("np-shift-inst1-gt", &fields);
            out
        }
        ExprNode::App { function, argument } => {
            let (f2, a2) = (inst1(rows, function, v, d), inst1(rows, argument, v, d));
            let out = rows.app(f2, a2);
            let children = [("f", function), ("a", argument), ("f_prime", f2)];
            let fields = [&base[..], &children, &[("a_prime", a2), ("out", out)]].concat();
            rows.row("np-shift-inst1-app", &fields);
            out
        }
        ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
            let lam = matches!(rows.expr(e).node, ExprNode::Lam { .. });
            let (t2, b2) = (inst1(rows, domain, v, d), inst1(rows, body, v, d + 1));
            let out = if lam {
                rows.lam(t2, b2)
            } else {
                rows.pi(t2, b2)
            };
            let children = [("t", domain), ("b", body), ("t_prime", t2), ("b_prime", b2)];
            let fields = [&base[..], &children, &[("out", out)]].concat();
            let rule = if lam {
                "np-shift-inst1-lam"
            } else {
                "np-shift-inst1-pi"
            };
            rows.row(rule, &fields);
            out
        }
        ExprNode::Let { ty, value, body } => {
            let t2 = inst1(rows, ty, v, d);
            let x2 = inst1(rows, value, v, d);
            let b2 = inst1(rows, body, v, d + 1);
            let out = rows.let_(t2, x2, b2);
            let children = [("t", ty), ("x", value), ("b", body)];
            let images = [
                ("t_prime", t2),
                ("x_prime", x2),
                ("b_prime", b2),
                ("out", out),
            ];
            let fields = [&base[..], &children, &images].concat();
            rows.row("np-shift-inst1-let", &fields);
            out
        }
        ExprNode::Proj {
            structure,
            index,
            target,
        } => {
            let t2 = inst1(rows, target, v, d);
            let out = rows.proj(structure, index, t2);
            let images = [("t", target), ("t_prime", t2), ("out", out)];
            rows.row("np-shift-inst1-proj", &[&base[..], &images].concat());
            out
        }
        node => unreachable!("lbr(e) > d excludes {node:?}"),
    }
}

/// A row set over a certificate with an inductive slot (for `proj`), and that slot.
fn with_inductive() -> (Rows, u64) {
    let cert = emit(INDUCTIVES, &["Nat"]);
    let nat = nested::slot_named(&cert, "Nat") as u64;
    (Rows::from_certificate(cert), nat)
}

const MISSING_INST1: &str = "missing structural premise NestedPublic(NpInst1";

#[test]
fn inst1_skip() {
    let m = Mutations::new();
    // Accepted: `instantiate1 (λ _ : Sort 0. bvar 0) v 0` is its input.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let one = rows.bvar(0);
    let e = rows.lam(ty, one);
    let v = rows.fvar(0, ty);
    assert_eq!(inst1(&mut rows, e, v, 0), e);
    rows.accept(&m);
    // Rejected: `bvar 1` has a loose bound variable at `d = 1`.
    let mut rows = Rows::new();
    let (e, ty) = (rows.bvar(1), rows.sort_zero());
    let v = rows.fvar(0, ty);
    rows.row("np-shift-inst1-skip", &[("e", e), ("v", v), ("d", 1)]);
    rows.reject(
        &m,
        "at or above d",
        Expect::Bus(Bus::Range12),
        "skip below lbr",
    );
}

#[test]
fn inst1_eq() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (e, ty) = (rows.bvar(1), rows.sort_zero());
    let v = rows.fvar(0, ty);
    assert_eq!(inst1(&mut rows, e, v, 1), v);
    rows.accept(&m);
    // Rejected: `bvar 1` replaced at `d = 2`.
    let mut rows = Rows::new();
    let (e, ty) = (rows.bvar(1), rows.sort_zero());
    let v = rows.fvar(0, ty);
    rows.row("np-shift-inst1-eq", &[("e", e), ("v", v), ("d", 2)]);
    let air = air_of(&m, "np-shift-inst1-eq");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "eq at another depth",
    );
}

#[test]
fn inst1_gt() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (e, ty) = (rows.bvar(3), rows.sort_zero());
    let v = rows.fvar(0, ty);
    let out = inst1(&mut rows, e, v, 1);
    assert_eq!(out, rows.bvar(2));
    rows.accept(&m);
    // Rejected: `bvar 1` lowered at `d = 1`, where `eq` applies.
    let mut rows = Rows::new();
    let (e, out, ty) = (rows.bvar(1), rows.bvar(0), rows.sort_zero());
    let v = rows.fvar(0, ty);
    let fields = [("e", e), ("v", v), ("d", 1), ("i", 1), ("out", out)];
    rows.row("np-shift-inst1-gt", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "gt at i = d",
    );
}

#[test]
fn inst1_app() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (f, a) = (rows.fvar(0, ty), rows.bvar(0));
    let e = rows.app(f, a);
    let v = rows.fvar(1, ty);
    assert_eq!(inst1(&mut rows, e, v, 0), rows.app(f, v));
    rows.accept(&m);
    // Rejected: the argument's image is claimed to be itself, which no row derives.
    let fields = [("e", e), ("v", v), ("d", 0), ("f", f), ("a", a)];
    let images = [("f_prime", f), ("a_prime", a), ("out", e)];
    rows.row("np-shift-inst1-app", &[&fields[..], &images].concat());
    rows.reject(
        &m,
        MISSING_INST1,
        Expect::Bus(Bus::NpInst1),
        "app keeps bvar 0",
    );
}

fn binder(lam: bool) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (b, v) = (rows.bvar(1), rows.fvar(0, ty));
    let e = if lam { rows.lam(ty, b) } else { rows.pi(ty, b) };
    let expected = if lam { rows.lam(ty, v) } else { rows.pi(ty, v) };
    assert_eq!(inst1(&mut rows, e, v, 0), expected);
    rows.accept(&m);
    // Rejected: the body is instantiated at `d` instead of `d + 1` (`bvar 0` under the binder).
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (b, v) = (rows.bvar(0), rows.fvar(0, ty));
    let (e, out) = if lam {
        (rows.lam(ty, b), rows.lam(ty, v))
    } else {
        (rows.pi(ty, b), rows.pi(ty, v))
    };
    inst1(&mut rows, ty, v, 0);
    inst1(&mut rows, b, v, 0);
    let fields = [
        ("e", e),
        ("v", v),
        ("d", 0),
        ("t", ty),
        ("b", b),
        ("t_prime", ty),
    ];
    let rule = if lam {
        "np-shift-inst1-lam"
    } else {
        "np-shift-inst1-pi"
    };
    rows.row(
        rule,
        &[&fields[..], &[("b_prime", v), ("out", out)]].concat(),
    );
    rows.reject(&m, MISSING_INST1, Expect::Bus(Bus::NpInst1), "body at d");
}

#[test]
fn inst1_lam() {
    binder(true);
}

#[test]
fn inst1_pi() {
    binder(false);
}

#[test]
fn inst1_let() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (x, b, v) = (rows.bvar(0), rows.bvar(1), rows.fvar(0, ty));
    let e = rows.let_(ty, x, b);
    assert_eq!(inst1(&mut rows, e, v, 0), rows.let_(ty, v, v));
    rows.accept(&m);
    // Rejected: the value keeps its `bvar 0`.
    let out = rows.let_(ty, x, v);
    let fields = [("e", e), ("v", v), ("d", 0), ("t", ty), ("x", x), ("b", b)];
    let images = [
        ("t_prime", ty),
        ("x_prime", x),
        ("b_prime", v),
        ("out", out),
    ];
    rows.row("np-shift-inst1-let", &[&fields[..], &images].concat());
    rows.reject(
        &m,
        MISSING_INST1,
        Expect::Bus(Bus::NpInst1),
        "let keeps its value",
    );
}

#[test]
fn inst1_proj() {
    let m = Mutations::new();
    let (mut rows, nat) = with_inductive();
    let (t, ty) = (rows.bvar(0), rows.sort_zero());
    let v = rows.fvar(0, ty);
    let e = rows.proj(nat, 0, t);
    assert_eq!(inst1(&mut rows, e, v, 0), rows.proj(nat, 0, v));
    rows.accept(&m);
    // Rejected: the image projects another field.
    let out = rows.proj(nat, 1, v);
    let fields = [
        ("e", e),
        ("v", v),
        ("d", 0),
        ("t", t),
        ("t_prime", v),
        ("out", out),
    ];
    rows.row("np-shift-inst1-proj", &fields);
    let air = air_of(&m, "np-shift-inst1-proj");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "proj changes its field",
    );
}

/// Store a con-leche level (`zero`, `succ` and `param` only) in `rows`.
fn store_level(rows: &mut Rows, l: &ClLevel) -> u64 {
    match l {
        ClLevel::Zero => rows.zero(),
        ClLevel::Succ(l) => {
            let l = store_level(rows, l);
            rows.succ(l)
        }
        ClLevel::Param(i) => rows.param(*i),
        _ => unreachable!("only zero, succ and param are generated"),
    }
}

/// Store a con-leche term (no constants, projections or literals) in `rows`.
fn store(rows: &mut Rows, e: &Cl) -> u64 {
    match e {
        Cl::BVar(i) => rows.bvar(*i),
        Cl::FVar(i, ty) => {
            let ty = store(rows, ty);
            rows.fvar(*i, ty)
        }
        Cl::Sort(l) => {
            let l = store_level(rows, l);
            rows.sort(l)
        }
        Cl::App(f, a) => {
            let (f, a) = (store(rows, f), store(rows, a));
            rows.app(f, a)
        }
        Cl::Lam(t, b) => {
            let (t, b) = (store(rows, t), store(rows, b));
            rows.lam(t, b)
        }
        Cl::ForallE(t, b) => {
            let (t, b) = (store(rows, t), store(rows, b));
            rows.pi(t, b)
        }
        Cl::LetE(t, x, b) => {
            let (t, x, b) = (store(rows, t), store(rows, x), store(rows, b));
            rows.let_(t, x, b)
        }
        _ => unreachable!("only bvar, fvar, sort, app, lam, pi and let are generated"),
    }
}

/// A small term of depth at most `depth` from the seed (a linear congruential generator).
fn term(seed: &mut u64, depth: u32) -> Cl {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let pick = (*seed >> 33) % if depth == 0 { 4 } else { 8 };
    let child = |seed: &mut u64| Rc::new(term(seed, depth - 1));
    match pick {
        0 => cl::bvar((*seed >> 40) % 4),
        1 => cl::fvar((*seed >> 40) % 3, cl::sort0()),
        2 => cl::sort0(),
        3 => cl::sort(vlean_conleche::level::succ(ClLevel::Param(1))),
        4 => Cl::App(child(seed), child(seed)),
        5 => Cl::Lam(child(seed), child(seed)),
        6 => Cl::ForallE(child(seed), child(seed)),
        _ => Cl::LetE(child(seed), child(seed), child(seed)),
    }
}

/// On 48 small terms, the circuit derives `NpInst1(e, v, d) = out` exactly for con-leche's
/// `instantiate1 e v d`, and both checkers accept the derivations.
#[test]
fn inst1_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 7;
    let values = [cl::fvar(3, cl::sort0()), cl::sort0()];
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let v = &values[case % 2];
        let d = (case / 2 % 3) as u64;
        let expected = cl::instantiate1(&e, v, d);
        let (e, v) = (store(&mut rows, &e), store(&mut rows, v));
        let out = inst1(&mut rows, e, v, d);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Add the rows deriving `Get([xs…], i) = xs[i]` (`get-last`, `get-prev`) and return `xs[i]`.
fn get(rows: &mut Rows, xs: &[u64], i: usize) -> u64 {
    let (a, p) = (rows.exprs(xs), rows.exprs(&xs[..xs.len() - 1]));
    let fields = [("a", a), ("p", p), ("e", xs[i]), ("i", i as u64)];
    if i + 1 == xs.len() {
        rows.row("get-last", &fields);
    } else {
        get(rows, &xs[..xs.len() - 1], i);
        let tail = [("tail", xs[xs.len() - 1])];
        rows.row("get-prev", &[&fields[..], &tail].concat());
    }
    xs[i]
}

/// Add the congruence row `<prefix>-<kind>` for the compound term `e` with the fields `base`, the
/// image of each child `x` under `under` more binders being `go(rows, x, under)`; return the
/// image of `e`.
fn congruence(
    rows: &mut Rows,
    prefix: &str,
    base: &[(&str, u64)],
    e: u64,
    go: &mut dyn FnMut(&mut Rows, u64, u64) -> u64,
) -> u64 {
    let (kind, children, out) = match rows.expr(e).node.clone() {
        ExprNode::App { function, argument } => {
            let (f2, a2) = (go(rows, function, 0), go(rows, argument, 0));
            let children = vec![
                ("f", function),
                ("a", argument),
                ("f_prime", f2),
                ("a_prime", a2),
            ];
            ("app", children, rows.app(f2, a2))
        }
        ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
            let lam = matches!(rows.expr(e).node, ExprNode::Lam { .. });
            let (t2, b2) = (go(rows, domain, 0), go(rows, body, 1));
            let children = vec![("t", domain), ("b", body), ("t_prime", t2), ("b_prime", b2)];
            if lam {
                ("lam", children, rows.lam(t2, b2))
            } else {
                ("pi", children, rows.pi(t2, b2))
            }
        }
        ExprNode::Let { ty, value, body } => {
            let t2 = go(rows, ty, 0);
            let x2 = go(rows, value, 0);
            let b2 = go(rows, body, 1);
            let children = vec![
                ("t", ty),
                ("x", value),
                ("b", body),
                ("t_prime", t2),
                ("x_prime", x2),
                ("b_prime", b2),
            ];
            ("let", children, rows.let_(t2, x2, b2))
        }
        ExprNode::Proj {
            structure,
            index,
            target,
        } => {
            let t2 = go(rows, target, 0);
            let children = vec![("t", target), ("t_prime", t2)];
            ("proj", children, rows.proj(structure, index, t2))
        }
        node => unreachable!("{node:?} is not compound"),
    };
    let fields = [base, &children, &[("out", out)]].concat();
    rows.row(&format!("{prefix}-{kind}"), &fields);
    out
}

/// Controls of the five congruence rules `<prefix>-{app,lam,pi,let,proj}` of a walk. For each
/// kind, a term of that kind whose one changed child is `leaf(rows, under)` (under `under` more
/// binders) is derived with `walk` and accepted; removing the `leaf_rule` row that changes the
/// child leaves the congruence row's premise on `bus` unprovided.
fn congruence_controls(
    prefix: &str,
    bus: Bus,
    leaf_rule: &str,
    leaf: impl Fn(&mut Rows, u64) -> u64,
    walk: impl Fn(&mut Rows, u64) -> u64,
) {
    let m = Mutations::new();
    for kind in ["app", "lam", "pi", "let", "proj"] {
        let (mut rows, nat) = with_inductive();
        let s = rows.sort_zero();
        let e = match kind {
            "app" => {
                let x = leaf(&mut rows, 0);
                rows.app(s, x)
            }
            "lam" => {
                let x = leaf(&mut rows, 1);
                rows.lam(s, x)
            }
            "pi" => {
                let x = leaf(&mut rows, 1);
                rows.pi(s, x)
            }
            "let" => {
                let x = leaf(&mut rows, 1);
                rows.let_(s, s, x)
            }
            _ => {
                let x = leaf(&mut rows, 0);
                rows.proj(nat, 0, x)
            }
        };
        let out = walk(&mut rows, e);
        assert_ne!(out, e, "{prefix}-{kind}: the control changes its child");
        rows.nth(&format!("{prefix}-{kind}"), 0);
        rows.accept(&m);
        rows.remove(leaf_rule, 0);
        let missing = format!("missing structural premise NestedPublic({bus:?}");
        rows.reject(&m, &missing, Expect::Bus(bus), &format!("{prefix}-{kind}"));
    }
}

/// Add the rows deriving `NpInstL(e, [vs…], d) = out` and return `out`; the `NpTake` facts
/// (family `tele`) are stated by hand. The rule is chosen by the shape of `e`, preferring `skip`.
fn instl(rows: &mut Rows, e: u64, vs: &[u64], d: u64) -> u64 {
    let a = rows.exprs(vs);
    let base = [("e", e), ("vs", a), ("d", d)];
    if rows.expr(e).lbr <= d {
        rows.row("np-shift-instl-skip", &base);
        return e;
    }
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index: j } if ((j - d) as usize) < vs.len() => {
            let k = (j - d) as usize;
            let x = get(rows, vs, k);
            let p = rows.exprs(&vs[..k]);
            rows.assume(Bus::NpTake, &[a, k as u64, p]);
            let out = instl(rows, x, &vs[..k], d);
            let fields = [("j", j), ("x", x), ("p", p), ("out", out)];
            rows.row("np-shift-instl-hit", &[&base[..], &fields].concat());
            out
        }
        ExprNode::Bvar { index: j } => {
            let out = rows.bvar(j - vs.len() as u64);
            let fields = [("j", j), ("out", out)];
            rows.row("np-shift-instl-high", &[&base[..], &fields].concat());
            out
        }
        _ => congruence(rows, "np-shift-instl", &base, e, &mut |rows, x, under| {
            instl(rows, x, vs, d + under)
        }),
    }
}

#[test]
fn instl_skip() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, v) = (rows.bvar(0), rows.fvar(0, ty));
    assert_eq!(instl(&mut rows, e, &[v], 1), e);
    rows.accept(&m);
    // Rejected: `bvar 1` at `d = 1` is replaced, not kept.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, v) = (rows.bvar(1), rows.fvar(0, ty));
    let vs = rows.exprs(&[v]);
    rows.row("np-shift-instl-skip", &[("e", e), ("vs", vs), ("d", 1)]);
    rows.reject(
        &m,
        "at or above d",
        Expect::Bus(Bus::Range12),
        "skip at bvar d",
    );
}

#[test]
fn instl_hit() {
    let m = Mutations::new();
    // Accepted: `bvar 1` at `[fvar 0, bvar 0]` is `instantiateList (bvar 0) [fvar 0] 0 = fvar 0`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, x, v) = (rows.bvar(1), rows.bvar(0), rows.fvar(0, ty));
    assert_eq!(instl(&mut rows, e, &[v, x], 0), v);
    rows.accept(&m);
    // Rejected: the entry is not instantiated at the earlier entries.
    let (a, p) = (rows.exprs(&[v, x]), rows.exprs(&[v]));
    let fields = [("e", e), ("vs", a), ("d", 0), ("j", 1), ("x", x), ("p", p)];
    rows.row("np-shift-instl-hit", &[&fields[..], &[("out", x)]].concat());
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpInstL",
        Expect::Bus(Bus::NpInstL),
        "hit keeps the entry",
    );
    // Rejected: the entry is instantiated at a list that is not `vs.take (j - d)`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, x, v) = (rows.bvar(1), rows.bvar(0), rows.fvar(0, ty));
    get(&mut rows, &[v, x], 1);
    let (a, nil) = (rows.exprs(&[v, x]), rows.exprs(&[]));
    assert_eq!(instl(&mut rows, x, &[], 0), x);
    let fields = [
        ("e", e),
        ("vs", a),
        ("d", 0),
        ("j", 1),
        ("x", x),
        ("p", nil),
    ];
    rows.row("np-shift-instl-hit", &[&fields[..], &[("out", x)]].concat());
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpTake",
        Expect::Bus(Bus::NpTake),
        "hit at a wrong prefix",
    );
}

#[test]
fn instl_high() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, v) = (rows.bvar(3), rows.fvar(0, ty));
    let out = instl(&mut rows, e, &[v], 1);
    assert_eq!(out, rows.bvar(2));
    rows.accept(&m);
    // Rejected: `bvar 2` at `d = 1` is in the range of a two-entry list.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, out, v) = (rows.bvar(2), rows.bvar(0), rows.fvar(0, ty));
    let vs = rows.exprs(&[v, v]);
    let fields = [("e", e), ("vs", vs), ("d", 1), ("j", 2), ("out", out)];
    rows.row("np-shift-instl-high", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "high in range",
    );
}

/// The changed leaf of the `NpInstL` congruence controls: `bvar under` at `[fvar 0]`, `d = 0`.
fn instl_walk(rows: &mut Rows, e: u64) -> u64 {
    let ty = rows.sort_zero();
    let v = rows.fvar(0, ty);
    instl(rows, e, &[v], 0)
}

#[test]
fn instl_congruence() {
    congruence_controls(
        "np-shift-instl",
        Bus::NpInstL,
        "np-shift-instl-hit",
        |rows, under| rows.bvar(under),
        instl_walk,
    );
}

/// A small, possibly open, replacement list from the seed.
fn values(seed: &mut u64) -> Vec<Cl> {
    let count = (*seed >> 20) % 4;
    (0..count).map(|_| term(seed, 1)).collect()
}

/// On 48 small terms and lists, the circuit derives `NpInstL(e, vs, d) = out` exactly for
/// con-leche's `instantiateList e vs d`, and both checkers accept the derivations.
#[test]
fn instl_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 11;
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let vs = values(&mut seed);
        let d = (case % 3) as u64;
        let expected = cl::instantiate_list(&e, &vs, d);
        let e = store(&mut rows, &e);
        let vs: Vec<_> = vs.iter().map(|v| store(&mut rows, v)).collect();
        let out = instl(&mut rows, e, &vs, d);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Add the rows deriving `NpLift(e, n, c) = out` and return `out`, preferring `skip`.
fn lift(rows: &mut Rows, e: u64, n: u64, cutoff: u64) -> u64 {
    let base = [("e", e), ("n", n), ("c", cutoff)];
    if rows.expr(e).lbr <= cutoff {
        rows.row("np-shift-lift-skip", &base);
        return e;
    }
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index } => {
            let out = rows.bvar(index + n);
            let fields = [("i", index), ("out", out)];
            rows.row("np-shift-lift-var", &[&base[..], &fields].concat());
            out
        }
        _ => congruence(rows, "np-shift-lift", &base, e, &mut |rows, x, under| {
            lift(rows, x, n, cutoff + under)
        }),
    }
}

#[test]
fn lift_skip() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let b = rows.bvar(1);
    let e = rows.lam(ty, b);
    assert_eq!(lift(&mut rows, e, 2, 1), e);
    rows.accept(&m);
    // Rejected: `bvar 1` is at the cutoff `1`.
    let mut rows = Rows::new();
    let e = rows.bvar(1);
    rows.row("np-shift-lift-skip", &[("e", e), ("n", 2), ("c", 1)]);
    rows.reject(
        &m,
        "at or above c",
        Expect::Bus(Bus::Range12),
        "skip at the cutoff",
    );
}

#[test]
fn lift_var() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = rows.bvar(1);
    let out = lift(&mut rows, e, 2, 1);
    assert_eq!(out, rows.bvar(3));
    rows.accept(&m);
    // Rejected: `bvar 0` is below the cutoff `1`.
    let mut rows = Rows::new();
    let (e, out) = (rows.bvar(0), rows.bvar(2));
    let fields = [("e", e), ("n", 2), ("c", 1), ("i", 0), ("out", out)];
    rows.row("np-shift-lift-var", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "var below the cutoff",
    );
}

#[test]
fn lift_congruence() {
    congruence_controls(
        "np-shift-lift",
        Bus::NpLift,
        "np-shift-lift-var",
        |rows, under| rows.bvar(under),
        |rows, e| lift(rows, e, 2, 0),
    );
}

/// On 48 small terms, the circuit derives `NpLift(e, n, c) = out` exactly for con-leche's
/// `liftLooseBVars n c e`, and both checkers accept the derivations.
#[test]
fn lift_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 13;
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let (n, cutoff) = ((case % 3) as u64, (case / 3 % 3) as u64);
        let expected = cl::lift_loose_bvars(n, cutoff, &e);
        let e = store(&mut rows, &e);
        let out = lift(&mut rows, e, n, cutoff);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Add the rows deriving `NpInstLift(e, [vs…], d) = out` and return `out`, preferring `skip`.
fn instlift(rows: &mut Rows, e: u64, vs: &[u64], d: u64) -> u64 {
    let a = rows.exprs(vs);
    let base = [("e", e), ("vs", a), ("d", d)];
    if rows.expr(e).lbr <= d {
        rows.row("np-shift-instlift-skip", &base);
        return e;
    }
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index: j } if ((j - d) as usize) < vs.len() => {
            let x = get(rows, vs, (j - d) as usize);
            let out = lift(rows, x, d, 0);
            let fields = [("j", j), ("x", x), ("out", out)];
            rows.row("np-shift-instlift-hit", &[&base[..], &fields].concat());
            out
        }
        ExprNode::Bvar { index: j } => {
            let out = rows.bvar(j - vs.len() as u64);
            let fields = [("j", j), ("out", out)];
            rows.row("np-shift-instlift-high", &[&base[..], &fields].concat());
            out
        }
        _ => congruence(
            rows,
            "np-shift-instlift",
            &base,
            e,
            &mut |rows, x, under| instlift(rows, x, vs, d + under),
        ),
    }
}

#[test]
fn instlift_skip() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (e, v) = (rows.bvar(0), rows.bvar(0));
    assert_eq!(instlift(&mut rows, e, &[v], 1), e);
    rows.accept(&m);
    // Rejected: `bvar 1` at `d = 1` is replaced, not kept.
    let mut rows = Rows::new();
    let (e, v) = (rows.bvar(1), rows.bvar(0));
    let vs = rows.exprs(&[v]);
    rows.row("np-shift-instlift-skip", &[("e", e), ("vs", vs), ("d", 1)]);
    rows.reject(
        &m,
        "at or above d",
        Expect::Bus(Bus::Range12),
        "skip at bvar d",
    );
}

#[test]
fn instlift_hit() {
    let m = Mutations::new();
    // Accepted: `bvar 3` at `[bvar 0, bvar 1]`, `d = 2`, is `bvar 1` lifted by 2.
    let mut rows = Rows::new();
    let (e, x, y) = (rows.bvar(3), rows.bvar(0), rows.bvar(1));
    let out = instlift(&mut rows, e, &[x, y], 2);
    assert_eq!(out, rows.bvar(3));
    rows.accept(&m);
    // Rejected: the value is not lifted past the binders crossed.
    let a = rows.exprs(&[x, y]);
    let fields = [
        ("e", e),
        ("vs", a),
        ("d", 2),
        ("j", 3),
        ("x", y),
        ("out", y),
    ];
    rows.row("np-shift-instlift-hit", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpLift",
        Expect::Bus(Bus::NpLift),
        "hit without the lift",
    );
}

#[test]
fn instlift_high() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (e, v) = (rows.bvar(3), rows.bvar(0));
    let out = instlift(&mut rows, e, &[v], 1);
    assert_eq!(out, rows.bvar(2));
    rows.accept(&m);
    // Rejected: `bvar 2` at `d = 1` is in the range of a two-entry list.
    let mut rows = Rows::new();
    let (e, out, v) = (rows.bvar(2), rows.bvar(0), rows.bvar(0));
    let vs = rows.exprs(&[v, v]);
    let fields = [("e", e), ("vs", vs), ("d", 1), ("j", 2), ("out", out)];
    rows.row("np-shift-instlift-high", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "high in range",
    );
}

#[test]
fn instlift_congruence() {
    congruence_controls(
        "np-shift-instlift",
        Bus::NpInstLift,
        "np-shift-instlift-hit",
        |rows, under| rows.bvar(under),
        |rows, e| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            instlift(rows, e, &[v], 0)
        },
    );
}

/// On 48 small terms and open value lists, the circuit derives `NpInstLift(e, vs, d) = out`
/// exactly for con-leche's `instantiateLift e vs d`, and both checkers accept the derivations.
#[test]
fn instlift_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 17;
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let vs = values(&mut seed);
        let d = (case % 3) as u64;
        let expected = cl::instantiate_lift(&e, &vs, d);
        let e = store(&mut rows, &e);
        let vs: Vec<_> = vs.iter().map(|v| store(&mut rows, v)).collect();
        let out = instlift(&mut rows, e, &vs, d);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Add the rows deriving `NpDrop(e, n) = out` and return `out`.
fn drop(rows: &mut Rows, e: u64, n: u64) -> u64 {
    if n == 0 {
        rows.row("np-shift-drop-zero", &[("e", e)]);
        return e;
    }
    let z = rows.sort_zero();
    let e2 = inst1(rows, e, z, 0);
    let out = drop(rows, e2, n - 1);
    let fields = [("e", e), ("n", n), ("z", z), ("e_prime", e2), ("out", out)];
    rows.row("np-shift-drop-step", &fields);
    out
}

#[test]
fn drop_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = rows.bvar(2);
    assert_eq!(drop(&mut rows, e, 0), e);
    rows.accept(&m);
    // Rejected: `dropVars 0` is claimed to change its input; no `zero` row gives that.
    let (out, z) = (rows.bvar(0), rows.sort_zero());
    let e2 = inst1(&mut rows, e, z, 0);
    let fields = [("e", e), ("n", 1), ("z", z), ("e_prime", e2), ("out", out)];
    rows.row("np-shift-drop-step", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpDrop",
        Expect::Bus(Bus::NpDrop),
        "zero changes its input",
    );
}

#[test]
fn drop_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = rows.bvar(2);
    let out = drop(&mut rows, e, 2);
    assert_eq!(out, rows.bvar(0));
    rows.accept(&m);
    // Rejected: the dropped variable is replaced by a sort other than `Sort 0`.
    let mut rows = Rows::new();
    let (zero, e) = (rows.zero(), rows.bvar(1));
    let one = rows.succ(zero);
    let z = rows.sort(one);
    let e2 = inst1(&mut rows, e, z, 0);
    let out = drop(&mut rows, e2, 0);
    let fields = [("e", e), ("n", 1), ("z", z), ("e_prime", e2), ("out", out)];
    rows.row("np-shift-drop-step", &fields);
    let air = air_of(&m, "np-shift-drop-step");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "drop at Sort 1");
}

/// On 48 small terms, the circuit derives `NpDrop(e, n) = out` exactly for con-leche's
/// `dropVars n e`, and both checkers accept the derivations.
#[test]
fn drop_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 19;
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let n = (case % 4) as u64;
        let expected = cl::drop_vars(n, &e);
        let e = store(&mut rows, &e);
        let out = drop(&mut rows, e, n);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Add the rows deriving `NpAbs1(e, i, k) = out` and return `out`, preferring `skip`.
fn abs1(rows: &mut Rows, e: u64, i: u64, k: u64) -> u64 {
    let base = [("e", e), ("i", i), ("k", k)];
    if rows.expr(e).fvb <= i {
        rows.row("np-shift-abs1-skip", &base);
        return e;
    }
    match rows.expr(e).node.clone() {
        ExprNode::Fvar { level, .. } if level == i => {
            let out = rows.bvar(k);
            rows.row("np-shift-abs1-hit", &[&base[..], &[("out", out)]].concat());
            out
        }
        ExprNode::Fvar { level, .. } => {
            rows.row(
                "np-shift-abs1-keep",
                &[&base[..], &[("idx", level)]].concat(),
            );
            e
        }
        _ => congruence(rows, "np-shift-abs1", &base, e, &mut |rows, x, under| {
            abs1(rows, x, i, k + under)
        }),
    }
}

#[test]
fn abs1_skip() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let x = rows.fvar(0, ty);
    let e = rows.lam(ty, x);
    assert_eq!(abs1(&mut rows, e, 1, 0), e);
    rows.accept(&m);
    // Rejected: `fvar 1` is the variable abstracted at `i = 1`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(1, ty);
    rows.row("np-shift-abs1-skip", &[("e", e), ("i", 1), ("k", 0)]);
    rows.reject(
        &m,
        "free variable at or above i",
        Expect::Bus(Bus::Range12),
        "skip at fvar i",
    );
}

#[test]
fn abs1_hit() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(2, ty);
    let out = abs1(&mut rows, e, 2, 1);
    assert_eq!(out, rows.bvar(1));
    rows.accept(&m);
    // Rejected: `fvar 1` is not the variable abstracted at `i = 2`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (e, out) = (rows.fvar(1, ty), rows.bvar(0));
    rows.row(
        "np-shift-abs1-hit",
        &[("e", e), ("i", 2), ("k", 0), ("out", out)],
    );
    let air = air_of(&m, "np-shift-abs1-hit");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "hit at another fvar",
    );
}

#[test]
fn abs1_keep() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(3, ty);
    assert_eq!(abs1(&mut rows, e, 1, 0), e);
    rows.accept(&m);
    // Rejected: `fvar 1` is kept at `i = 1`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(1, ty);
    rows.row(
        "np-shift-abs1-keep",
        &[("e", e), ("i", 1), ("k", 0), ("idx", 1)],
    );
    let air = air_of(&m, "np-shift-abs1-keep");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "keep at fvar i");
}

#[test]
fn abs1_congruence() {
    congruence_controls(
        "np-shift-abs1",
        Bus::NpAbs1,
        "np-shift-abs1-hit",
        |rows, _| {
            let ty = rows.sort_zero();
            rows.fvar(0, ty)
        },
        |rows, e| abs1(rows, e, 0, 0),
    );
}

/// On 48 small terms, the circuit derives `NpAbs1(e, i, k) = out` exactly for con-leche's
/// `abstract1 e i k`, and both checkers accept the derivations.
#[test]
fn abs1_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 23;
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let (i, k) = ((case % 3) as u64, (case / 3 % 2) as u64);
        let expected = cl::abstract1(&e, i, k);
        let e = store(&mut rows, &e);
        let out = abs1(&mut rows, e, i, k);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Add the rows deriving `NpAbsPre(n, c, e) = out` and return `out`.
fn abspre(rows: &mut Rows, n: u64, cursor: u64, e: u64) -> u64 {
    if n == 0 {
        rows.row("np-shift-abspre-zero", &[("c", cursor), ("e", e)]);
        return e;
    }
    let e2 = abs1(rows, e, n - 1, cursor);
    let out = abspre(rows, n - 1, cursor + 1, e2);
    let fields = [
        ("n", n),
        ("c", cursor),
        ("e", e),
        ("e_prime", e2),
        ("out", out),
    ];
    rows.row("np-shift-abspre-step", &fields);
    out
}

#[test]
fn abspre_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(0, ty);
    assert_eq!(abspre(&mut rows, 0, 0, e), e);
    rows.accept(&m);
    // Rejected: `abstractPrefix 0` is claimed to change its input; no `zero` row gives that.
    let e2 = abs1(&mut rows, e, 0, 0);
    let fields = [("n", 1), ("c", 0), ("e", e), ("e_prime", e2), ("out", e)];
    rows.row("np-shift-abspre-step", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpAbsPre",
        Expect::Bus(Bus::NpAbsPre),
        "zero changes its input",
    );
}

#[test]
fn abspre_step() {
    let m = Mutations::new();
    // Accepted: closing `fvar 0` and `fvar 1` at cursor 0 gives `bvar 1` and `bvar 0`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (x, y) = (rows.fvar(0, ty), rows.fvar(1, ty));
    let e = rows.app(x, y);
    let out = abspre(&mut rows, 2, 0, e);
    let (b1, b0) = (rows.bvar(1), rows.bvar(0));
    assert_eq!(out, rows.app(b1, b0));
    rows.accept(&m);
    // Rejected: the next step is read at the same cursor.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(0, ty);
    let e2 = abs1(&mut rows, e, 0, 0);
    let out = abspre(&mut rows, 0, 0, e2);
    let fields = [("n", 1), ("c", 0), ("e", e), ("e_prime", e2), ("out", out)];
    rows.row("np-shift-abspre-step", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpAbsPre",
        Expect::Bus(Bus::NpAbsPre),
        "step without the cursor bump",
    );
}

/// On 48 small terms, the circuit derives `NpAbsPre(n, c, e) = out` exactly for con-leche's
/// `Expr.abstractPrefix n c e`, and both checkers accept the derivations.
#[test]
fn abspre_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 29;
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let (n, cursor) = ((case % 4) as u64, (case / 4 % 2) as u64);
        let expected = cl::abstract_prefix(n, cursor, &e);
        let e = store(&mut rows, &e);
        let out = abspre(&mut rows, n, cursor, e);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// The stored node of level `id`.
fn level_of(rows: &Rows, id: u64) -> LevelNode {
    let store = &rows.certificate().stores.levels;
    let row = store
        .rows
        .iter()
        .find(|row| row.id(store.providers) == Some(id));
    row.expect("a stored level").node.node.clone()
}

/// The entries of the stored level array `id`.
fn level_entries(rows: &Rows, id: u64) -> Vec<u64> {
    let store = &rows.certificate().stores.level_arrays;
    let row = store
        .rows
        .iter()
        .find(|row| row.id(store.providers) == Some(id));
    match row.expect("a stored level array").node.node {
        ArrayNode::Nil => Vec::new(),
        ArrayNode::Snoc { prefix, entry } => {
            let mut entries = level_entries(rows, prefix);
            entries.push(entry);
            entries
        }
    }
}

/// The positional `Level.subst [0, …] us l` on stored levels (the facts of family `level`).
fn lsubst(rows: &mut Rows, l: u64, us: &[u64]) -> u64 {
    match level_of(rows, l) {
        LevelNode::Zero => l,
        LevelNode::Succ { level } => {
            let level = lsubst(rows, level, us);
            rows.succ(level)
        }
        LevelNode::Max { left, right } => {
            let (left, right) = (lsubst(rows, left, us), lsubst(rows, right, us));
            rows.max(left, right)
        }
        LevelNode::Imax { left, right } => {
            let (left, right) = (lsubst(rows, left, us), lsubst(rows, right, us));
            rows.imax(left, right)
        }
        LevelNode::Param { index } => us.get(index as usize).copied().unwrap_or(l),
    }
}

/// Add the rows deriving `NpLInst(e, [us…]) = out` and return `out`, preferring `skip`; the
/// `NpLSubst` and `NpLSubstA` facts (family `level`) are stated by hand.
fn linst(rows: &mut Rows, e: u64, us: &[u64]) -> u64 {
    let a = rows.levels(us);
    let base = [("e", e), ("us", a)];
    if rows.expr(e).lpb == 0 {
        rows.row("np-shift-linst-skip", &base);
        return e;
    }
    match rows.expr(e).node.clone() {
        ExprNode::Fvar { level, ty } => {
            let t2 = linst(rows, ty, us);
            let out = rows.fvar(level, t2);
            let fields = [("t", ty), ("t_prime", t2), ("out", out)];
            rows.row("np-shift-linst-fvar", &[&base[..], &fields].concat());
            out
        }
        ExprNode::Sort { level } => {
            let u2 = lsubst(rows, level, us);
            rows.assume(Bus::NpLSubst, &[level, a, u2]);
            let out = rows.sort(u2);
            let fields = [("u", level), ("u_prime", u2), ("out", out)];
            rows.row("np-shift-linst-sort", &[&base[..], &fields].concat());
            out
        }
        ExprNode::Const { slot, levels } => {
            let ls2: Vec<_> = level_entries(rows, levels)
                .into_iter()
                .map(|l| lsubst(rows, l, us))
                .collect();
            let ls2 = rows.levels(&ls2);
            rows.assume(Bus::NpLSubstA, &[levels, a, ls2]);
            let out = rows.cnst(slot, ls2);
            let fields = [("ls", levels), ("ls_prime", ls2), ("out", out)];
            rows.row("np-shift-linst-const", &[&base[..], &fields].concat());
            out
        }
        _ => congruence(rows, "np-shift-linst", &base, e, &mut |rows, x, _| {
            linst(rows, x, us)
        }),
    }
}

#[test]
fn linst_skip() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (zero, e) = (rows.zero(), rows.sort_zero());
    let one = rows.succ(zero);
    assert_eq!(linst(&mut rows, e, &[one]), e);
    rows.accept(&m);
    // Rejected: `Sort u` with a level parameter is not kept.
    let mut rows = Rows::new();
    let (zero, u) = (rows.zero(), rows.param(0));
    let (one, e) = (rows.succ(zero), rows.sort(u));
    let us = rows.levels(&[one]);
    rows.row("np-shift-linst-skip", &[("e", e), ("us", us)]);
    let air = air_of(&m, "np-shift-linst-skip");
    rows.reject(
        &m,
        "has a level parameter",
        Expect::Air(air),
        "skip at a parameter",
    );
}

#[test]
fn linst_fvar() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (zero, u) = (rows.zero(), rows.param(0));
    let (one, ty) = (rows.succ(zero), rows.sort(u));
    let e = rows.fvar(0, ty);
    let out = linst(&mut rows, e, &[one]);
    let ty2 = rows.sort(one);
    assert_eq!(out, rows.fvar(0, ty2));
    rows.accept(&m);
    // Rejected: the annotation keeps its parameter.
    let us = rows.levels(&[one]);
    let fields = [("e", e), ("us", us), ("t", ty), ("t_prime", ty), ("out", e)];
    rows.row("np-shift-linst-fvar", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpLInst",
        Expect::Bus(Bus::NpLInst),
        "fvar keeps its annotation",
    );
}

#[test]
fn linst_sort() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (zero, u) = (rows.zero(), rows.param(0));
    let (one, e) = (rows.succ(zero), rows.sort(u));
    let out = linst(&mut rows, e, &[one]);
    assert_eq!(out, rows.sort(one));
    rows.accept(&m);
    // Rejected: the level is substituted by another level than `Level.subst` gives.
    let mut rows = Rows::new();
    let (zero, u) = (rows.zero(), rows.param(0));
    let (one, e, out) = (rows.succ(zero), rows.sort(u), rows.sort(zero));
    let us = rows.levels(&[one]);
    let fields = [
        ("e", e),
        ("us", us),
        ("u", u),
        ("u_prime", zero),
        ("out", out),
    ];
    rows.row("np-shift-linst-sort", &fields);
    rows.assume(Bus::NpLSubst, &[u, us, one]);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpLSubst",
        Expect::Bus(Bus::NpLSubst),
        "sort at a wrong level",
    );
}

#[test]
fn linst_const() {
    let m = Mutations::new();
    let (mut rows, nat) = with_inductive();
    let (zero, u) = (rows.zero(), rows.param(0));
    let one = rows.succ(zero);
    let ls = rows.levels(&[u]);
    let e = rows.cnst(nat, ls);
    let out = linst(&mut rows, e, &[one]);
    let ls2 = rows.levels(&[one]);
    assert_eq!(out, rows.cnst(nat, ls2));
    rows.accept(&m);
    // Rejected: the constant's levels are kept.
    let us = rows.levels(&[one]);
    let fields = [
        ("e", e),
        ("us", us),
        ("ls", ls),
        ("ls_prime", ls),
        ("out", e),
    ];
    rows.row("np-shift-linst-const", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpLSubstA",
        Expect::Bus(Bus::NpLSubstA),
        "const keeps its levels",
    );
}

#[test]
fn linst_congruence() {
    congruence_controls(
        "np-shift-linst",
        Bus::NpLInst,
        "np-shift-linst-sort",
        |rows, _| {
            let u = rows.param(0);
            rows.sort(u)
        },
        |rows, e| {
            let zero = rows.zero();
            let one = rows.succ(zero);
            linst(rows, e, &[one])
        },
    );
}

/// On 48 small terms and level lists, the circuit derives `NpLInst(e, us) = out` exactly for
/// con-leche's `instantiateLevelParams [0, …] us e`, and both checkers accept the derivations.
#[test]
fn linst_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 31;
    let choices = [
        ClLevel::Zero,
        vlean_conleche::level::succ(ClLevel::Zero),
        ClLevel::Param(0),
    ];
    for case in 0..48 {
        let e = term(&mut seed, 3);
        let us: Vec<_> = (0..case % 3)
            .map(|i| choices[(case + i) % 3].clone())
            .collect();
        let ks: Vec<u64> = (0..us.len() as u64).collect();
        let expected = cl::instantiate_level_params(&ks, &us, &e);
        let e = store(&mut rows, &e);
        let us: Vec<_> = us.iter().map(|u| store_level(&mut rows, u)).collect();
        let out = linst(&mut rows, e, &us);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// The operation and arguments of an `NpMap` fact: `ea` and `la` as entry lists.
#[derive(Clone)]
struct MapArgs {
    op: u64,
    n: [u64; 3],
    ea: Vec<u64>,
    la: Vec<u64>,
}

/// The snoc rules of `NpMap`, by operation (operation 9 has one per case of `fvarTypeD`).
const MAP_RULES: [(u64, &str); 12] = [
    (1, "inst1"),
    (2, "lift"),
    (3, "liftj"),
    (4, "drop"),
    (5, "droplift"),
    (6, "abspre"),
    (7, "repf"),
    (8, "linst"),
    (9, "fvtype-fvar"),
    (9, "fvtype-other"),
    (10, "instlift"),
    (11, "erase"),
];

/// The stored term `x` with every `fvar` leaf replaced where `f(rows, level)` gives a term
/// (con-leche `Expr.replaceFVars`; annotations are not descended into).
fn replace_fvars(rows: &mut Rows, x: u64, f: &dyn Fn(&mut Rows, u64) -> Option<u64>) -> u64 {
    match rows.expr(x).node.clone() {
        ExprNode::Fvar { level, .. } => f(rows, level).unwrap_or(x),
        ExprNode::App { function, argument } => {
            let (f2, a2) = (
                replace_fvars(rows, function, f),
                replace_fvars(rows, argument, f),
            );
            rows.app(f2, a2)
        }
        ExprNode::Lam { domain, body } => {
            let (t2, b2) = (replace_fvars(rows, domain, f), replace_fvars(rows, body, f));
            rows.lam(t2, b2)
        }
        ExprNode::Pi { domain, body } => {
            let (t2, b2) = (replace_fvars(rows, domain, f), replace_fvars(rows, body, f));
            rows.pi(t2, b2)
        }
        ExprNode::Let { ty, value, body } => {
            let t2 = replace_fvars(rows, ty, f);
            let x2 = replace_fvars(rows, value, f);
            let b2 = replace_fvars(rows, body, f);
            rows.let_(t2, x2, b2)
        }
        ExprNode::Proj {
            structure,
            index,
            target,
        } => {
            let t2 = replace_fvars(rows, target, f);
            rows.proj(structure, index, t2)
        }
        _ => x,
    }
}

/// Add the rows deriving the image of entry `j`, `x`, under the operation of `a`; return the
/// image, the snoc rule's name and its operation-specific fields. The `NpRepF` and `NpErase`
/// facts (family `apps`) are stated by hand.
fn map_entry(
    rows: &mut Rows,
    a: &MapArgs,
    x: u64,
    j: u64,
) -> (u64, &'static str, Vec<(&'static str, u64)>) {
    let [n1, n2, n3] = a.n;
    let ea = rows.exprs(&a.ea);
    match a.op {
        1 => {
            let v = get(rows, &a.ea, 0);
            (inst1(rows, x, v, n1), "inst1", vec![("v", v)])
        }
        2 => (lift(rows, x, n1, n2), "lift", vec![]),
        3 => (lift(rows, x, n1, n2 + j), "liftj", vec![]),
        4 => (drop(rows, x, n1), "drop", vec![]),
        5 => {
            let z = drop(rows, x, n1);
            (lift(rows, z, n2, n3), "droplift", vec![("z", z)])
        }
        6 => (abspre(rows, n1, n2, x), "abspre", vec![]),
        7 => {
            let entries = a.ea.clone();
            let y = replace_fvars(rows, x, &|rows, level| {
                let v = *entries.get(level as usize)?;
                (rows.expr(v).node != ExprNode::Bvar { index: 0 }).then_some(v)
            });
            rows.assume(Bus::NpRepF, &[x, ea, y]);
            (y, "repf", vec![])
        }
        8 => (linst(rows, x, &a.la), "linst", vec![]),
        9 => match rows.expr(x).node {
            ExprNode::Fvar { ty, .. } => (ty, "fvtype-fvar", vec![]),
            _ => (x, "fvtype-other", vec![]),
        },
        10 => (instlift(rows, x, &a.ea, n1), "instlift", vec![]),
        _ => {
            let y = replace_fvars(rows, x, &|rows, level| {
                let ty = rows.sort_zero();
                Some(rows.fvar(level, ty))
            });
            rows.assume(Bus::NpErase, &[x, y]);
            (y, "erase", vec![])
        }
    }
}

/// The fields every `NpMap` row has besides its arrays' entries.
fn map_base(rows: &mut Rows, a: &MapArgs) -> Vec<(&'static str, u64)> {
    let (ea, la) = (rows.exprs(&a.ea), rows.levels(&a.la));
    let [n1, n2, n3] = a.n;
    vec![("n1", n1), ("n2", n2), ("n3", n3), ("ea", ea), ("la", la)]
}

/// Add the rows deriving `NpMap(a, [xs…]) = ys` and return the entries of `ys`.
fn map(rows: &mut Rows, a: &MapArgs, xs: &[u64]) -> Vec<u64> {
    let base = map_base(rows, a);
    let xs_id = rows.exprs(xs);
    let Some((&x, xp)) = xs.split_last() else {
        let fields = [("op", a.op), ("xs", xs_id), ("ys", xs_id)];
        rows.row("np-shift-map-nil", &[&base[..], &fields].concat());
        return Vec::new();
    };
    let mut ys = map(rows, a, xp);
    let (y, rule, extra) = map_entry(rows, a, x, xp.len() as u64);
    let (xp, yp) = (rows.exprs(xp), rows.exprs(&ys));
    ys.push(y);
    let ys_id = rows.exprs(&ys);
    let arrays = [
        ("xs", xs_id),
        ("ys", ys_id),
        ("xp", xp),
        ("yp", yp),
        ("x", x),
        ("y", y),
    ];
    let fields = [&base[..], &arrays, &extra].concat();
    rows.row(&format!("np-shift-map-{rule}"), &fields);
    ys
}

/// The arguments of the map controls at operation `op`.
fn map_args(rows: &mut Rows, op: u64) -> MapArgs {
    let ty = rows.sort_zero();
    let v = rows.fvar(0, ty);
    let zero = rows.zero();
    let one = rows.succ(zero);
    MapArgs {
        op,
        n: [1, 2, 0],
        ea: vec![v],
        la: vec![one],
    }
}

#[test]
fn map_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let a = map_args(&mut rows, 2);
    assert_eq!(map(&mut rows, &a, &[]), Vec::<u64>::new());
    rows.accept(&m);
    // Rejected: a one-entry list mapped to itself by the `nil` rule.
    let mut rows = Rows::new();
    let a = map_args(&mut rows, 2);
    let base = map_base(&mut rows, &a);
    let x = rows.bvar(0);
    let xs = rows.exprs(&[x]);
    let fields = [("op", 2), ("xs", xs), ("ys", xs)];
    rows.row("np-shift-map-nil", &[&base[..], &fields].concat());
    let air = air_of(&m, "np-shift-map-nil");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "nil at a snoc");
}

/// The entry of the map controls of `rule`: a term its operation changes.
fn map_control_entry(rows: &mut Rows, rule: &str) -> u64 {
    let ty = rows.sort_zero();
    match rule {
        "abspre" | "repf" | "erase" | "fvtype-fvar" => {
            let u = rows.param(0);
            let ty = rows.sort(u);
            rows.fvar(0, ty)
        }
        "linst" => {
            let u = rows.param(0);
            rows.sort(u)
        }
        "fvtype-other" => rows.lam(ty, ty),
        _ => rows.bvar(3),
    }
}

/// Per snoc rule: a two-entry map accepted, and a one-entry row claiming the entry is its own
/// image rejected at the operation's premise (or, for `fvarTypeD`, at the row's equations: its
/// first case at a free variable whose annotation differs from it, its second at a free
/// variable).
#[test]
fn map_snoc() {
    let m = Mutations::new();
    for (op, rule) in MAP_RULES {
        let mut rows = Rows::new();
        let a = map_args(&mut rows, op);
        let x = map_control_entry(&mut rows, rule);
        let ty = rows.sort_zero();
        let other = rows.lam(ty, x);
        let ys = map(&mut rows, &a, &[other, x]);
        assert!(
            ys[1] != x || rule == "fvtype-other",
            "{rule}: the control changes its entry"
        );
        rows.nth(&format!("np-shift-map-{rule}"), 0);
        rows.accept(&m);
        let mut rows = Rows::new();
        let a = map_args(&mut rows, op);
        // `fvarTypeD`'s second case is rejected at a free variable.
        let x = map_control_entry(&mut rows, rule.replace("other", "fvar").as_str());
        map(&mut rows, &a, &[]);
        let (_, _, extra) = map_entry(&mut rows, &a, x, 0);
        let base = map_base(&mut rows, &a);
        let (xs, nil) = (rows.exprs(&[x]), rows.exprs(&[]));
        let arrays = [
            ("xs", xs),
            ("ys", xs),
            ("xp", nil),
            ("yp", nil),
            ("x", x),
            ("y", x),
        ];
        let name = format!("np-shift-map-{rule}");
        rows.row(&name, &[&base[..], &arrays, &extra].concat());
        let (reason, expected) = match rule {
            "inst1" => ("NpInst1", Expect::Bus(Bus::NpInst1)),
            "lift" | "liftj" | "droplift" => ("NpLift", Expect::Bus(Bus::NpLift)),
            "drop" => ("NpDrop", Expect::Bus(Bus::NpDrop)),
            "abspre" => ("NpAbsPre", Expect::Bus(Bus::NpAbsPre)),
            "repf" => ("NpRepF", Expect::Bus(Bus::NpRepF)),
            "linst" => ("NpLInst", Expect::Bus(Bus::NpLInst)),
            "instlift" => ("NpInstLift", Expect::Bus(Bus::NpInstLift)),
            "erase" => ("NpErase", Expect::Bus(Bus::NpErase)),
            _ => ("shape mismatch", Expect::Air(air_of(&m, &name))),
        };
        rows.reject(&m, reason, expected, &name);
    }
}

/// Per operation, on 4 lists of small terms, the circuit derives `NpMap(op, …, xs) = ys`
/// exactly for `xs.map f` with con-leche's `f`, and both checkers accept the derivations.
#[test]
fn map_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 37;
    let levels = [
        vlean_conleche::level::succ(ClLevel::Zero),
        ClLevel::Param(0),
    ];
    for op in 1..=11 {
        for case in 0..4 {
            let count = (seed >> 24) % 4;
            let xs: Vec<_> = (0..count).map(|_| term(&mut seed, 2)).collect();
            let mut ea = values(&mut seed);
            if op == 1 {
                ea.insert(0, cl::fvar(2, cl::sort0()));
            }
            if op == 7 && case % 2 == 0 {
                ea.push(cl::bvar(0));
            }
            let la = &levels[..case % 3];
            let n: [u64; 3] = [case as u64 % 3, (case as u64 + 1) % 3, case as u64 / 2];
            let ks: Vec<u64> = (0..la.len() as u64).collect();
            let f = |j: usize, x: &Cl| -> Cl {
                match op {
                    1 => cl::instantiate1(x, &ea[0], n[0]),
                    2 => cl::lift_loose_bvars(n[0], n[1], x),
                    3 => cl::lift_loose_bvars(n[0], n[1] + j as u64, x),
                    4 => cl::drop_vars(n[0], x),
                    5 => cl::lift_loose_bvars(n[1], n[2], &cl::drop_vars(n[0], x)),
                    6 => cl::abstract_prefix(n[0], n[1], x),
                    7 => cl::replace_fvars(
                        &|i| ea.get(i as usize).filter(|v| **v != cl::bvar(0)).cloned(),
                        x,
                    ),
                    8 => cl::instantiate_level_params(&ks, la, x),
                    9 => cl::fvar_type_d(x),
                    10 => cl::instantiate_lift(x, &ea, n[0]),
                    _ => cl::erase_fvar_tys(x),
                }
            };
            let expected: Vec<_> = xs.iter().enumerate().map(|(j, x)| f(j, x)).collect();
            let a = MapArgs {
                op,
                n,
                ea: ea.iter().map(|v| store(&mut rows, v)).collect(),
                la: la.iter().map(|l| store_level(&mut rows, l)).collect(),
            };
            let xs: Vec<_> = xs.iter().map(|x| store(&mut rows, x)).collect();
            let ys = map(&mut rows, &a, &xs);
            let expected: Vec<_> = expected.iter().map(|y| store(&mut rows, y)).collect();
            assert_eq!(ys, expected, "op {op} case {case}");
        }
    }
    rows.accept(&m);
}

/// Add the rows deriving `<bus>([ds…], j, i, body) = out` for `rel` (`closet`: `NpCloseT`, Π
/// binders; `closel`: `NpCloseL`, λ binders) and return `out`.
fn close(rows: &mut Rows, rel: &str, ds: &[u64], j: u64, i: u64, body: u64) -> u64 {
    let a = rows.exprs(ds);
    let base = [("ds", a), ("j", j), ("i", i), ("body", body)];
    if j as usize >= ds.len() {
        rows.row(&format!("np-shift-{rel}-nil"), &base);
        return body;
    }
    let dom = get(rows, ds, j as usize);
    let inner = close(rows, rel, ds, j + 1, i, body);
    let abs = abs1(rows, inner, i + j, 0);
    let out = if rel == "closet" {
        rows.pi(dom, abs)
    } else {
        rows.lam(dom, abs)
    };
    let fields = [("dom", dom), ("inner", inner), ("abs", abs), ("out", out)];
    rows.row(
        &format!("np-shift-{rel}-cons"),
        &[&base[..], &fields].concat(),
    );
    out
}

/// Controls of `np-shift-<rel>-nil` and `-cons`.
fn close_controls(rel: &str) {
    let m = Mutations::new();
    let binder = |rows: &mut Rows, dom, body| {
        if rel == "closet" {
            rows.pi(dom, body)
        } else {
            rows.lam(dom, body)
        }
    };
    // Accepted: closing `fvar 0 (fvar 1)` over two `Sort 0` domains at `i = 0`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (x, y) = (rows.fvar(0, ty), rows.fvar(1, ty));
    let body = rows.app(x, y);
    let out = close(&mut rows, rel, &[ty, ty], 0, 0, body);
    let (b1, b0) = (rows.bvar(1), rows.bvar(0));
    let inner = rows.app(b1, b0);
    let inner = binder(&mut rows, ty, inner);
    assert_eq!(out, binder(&mut rows, ty, inner));
    rows.nth(&format!("np-shift-{rel}-nil"), 0);
    rows.accept(&m);
    // Rejected: `nil` while an entry remains at `j`.
    let mut rows = Rows::new();
    let (ty, body) = (rows.sort_zero(), rows.bvar(0));
    let ds = rows.exprs(&[ty]);
    let fields = [("ds", ds), ("j", 0), ("i", 0), ("body", body)];
    rows.row(&format!("np-shift-{rel}-nil"), &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        &format!("{rel} nil before the end"),
    );
    // Rejected: `cons` without abstracting the binder's variable.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let body = rows.fvar(0, ty);
    let dom = get(&mut rows, &[ty], 0);
    let inner = close(&mut rows, rel, &[ty], 1, 0, body);
    let out = binder(&mut rows, dom, inner);
    let ds = rows.exprs(&[ty]);
    let fields = [
        ("ds", ds),
        ("j", 0),
        ("i", 0),
        ("body", body),
        ("dom", dom),
        ("inner", inner),
        ("abs", inner),
        ("out", out),
    ];
    rows.row(&format!("np-shift-{rel}-cons"), &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpAbs1",
        Expect::Bus(Bus::NpAbs1),
        &format!("{rel} cons without abstraction"),
    );
}

#[test]
fn closet() {
    close_controls("closet");
}

/// A telescope of small domains, a body and an index from the seed: `(doms, body, i)`.
fn telescope(seed: &mut u64) -> (Vec<Cl>, Cl, u64) {
    let count = (*seed >> 28) % 4;
    let doms = (0..count).map(|_| term(seed, 1)).collect();
    (doms, term(seed, 3), (*seed >> 36) % 2)
}

/// On 48 small telescopes, the circuit derives `NpCloseT(ds, j, i, body) = out` exactly for
/// con-leche's `closeTelescope (ds.drop j) (i + j) body`, and both checkers accept the
/// derivations.
#[test]
fn closet_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 41;
    for case in 0..48 {
        let (doms, body, i) = telescope(&mut seed);
        let j = (case % (doms.len() + 1)) as u64;
        let expected = cl::close_telescope(&doms[j as usize..], i + j, &body);
        let ds: Vec<_> = doms.iter().map(|d| store(&mut rows, d)).collect();
        let body = store(&mut rows, &body);
        let out = close(&mut rows, "closet", &ds, j, i, body);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

#[test]
fn closel() {
    close_controls("closel");
}

/// On 48 small telescopes, the circuit derives `NpCloseL(ds, j, i, body) = out` exactly for
/// con-leche's `closeLams (ds.drop j) (i + j) body`, and both checkers accept the derivations.
#[test]
fn closel_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 43;
    for case in 0..48 {
        let (doms, body, i) = telescope(&mut seed);
        let j = (case % (doms.len() + 1)) as u64;
        let expected = cl::close_lams(&doms[j as usize..], i + j, &body);
        let ds: Vec<_> = doms.iter().map(|d| store(&mut rows, d)).collect();
        let body = store(&mut rows, &body);
        let out = close(&mut rows, "closel", &ds, j, i, body);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}
