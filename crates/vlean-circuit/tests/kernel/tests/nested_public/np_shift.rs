//! Controls of the `shift` rules (`docs/nested-public/shift.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.
use std::rc::Rc;

use vlean_cert::{ArrayNode, LevelNode};
use vlean_circuit::air::Bus;
use vlean_conleche::expr::{self as cl, Expr as Cl, Literal, NatLit};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/shift.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-shift-range-skip",
    "np-shift-range-zero",
    "np-shift-range-keep",
    "np-shift-range-hit",
    "np-shift-range-app",
    "np-shift-range-lam",
    "np-shift-range-pi",
    "np-shift-range-let",
    "np-shift-range-proj",
    "np-shift-abspre-range",
    "np-shift-instl-fvhit",
    "np-shift-inst1-eq",
    "np-shift-inst1-gt",
    "np-shift-inst1-below",
    "np-shift-inst1-fvar",
    "np-shift-inst1-skip",
    "np-shift-inst1-sort",
    "np-shift-inst1-const",
    "np-shift-inst1-lit",
    "np-shift-inst1-app",
    "np-shift-inst1-lam",
    "np-shift-inst1-pi",
    "np-shift-inst1-let",
    "np-shift-inst1-proj",
    "np-shift-instl-below",
    "np-shift-instl-hit",
    "np-shift-instl-high",
    "np-shift-instl-fvar",
    "np-shift-instl-skip",
    "np-shift-instl-sort",
    "np-shift-instl-const",
    "np-shift-instl-lit",
    "np-shift-instl-app",
    "np-shift-instl-lam",
    "np-shift-instl-pi",
    "np-shift-instl-let",
    "np-shift-instl-proj",
    "np-shift-lift-var",
    "np-shift-lift-below",
    "np-shift-lift-fvar",
    "np-shift-lift-skip",
    "np-shift-lift-sort",
    "np-shift-lift-const",
    "np-shift-lift-lit",
    "np-shift-lift-app",
    "np-shift-lift-lam",
    "np-shift-lift-pi",
    "np-shift-lift-let",
    "np-shift-lift-proj",
    "np-shift-instlift-below",
    "np-shift-instlift-hit",
    "np-shift-instlift-high",
    "np-shift-instlift-fvar",
    "np-shift-instlift-skip",
    "np-shift-instlift-sort",
    "np-shift-instlift-const",
    "np-shift-instlift-lit",
    "np-shift-instlift-app",
    "np-shift-instlift-lam",
    "np-shift-instlift-pi",
    "np-shift-instlift-let",
    "np-shift-instlift-proj",
    "np-shift-drop-zero",
    "np-shift-drop-step",
    "np-shift-abs1-bvar",
    "np-shift-abs1-hit",
    "np-shift-abs1-keep",
    "np-shift-abs1-skip",
    "np-shift-abs1-sort",
    "np-shift-abs1-const",
    "np-shift-abs1-lit",
    "np-shift-abs1-app",
    "np-shift-abs1-lam",
    "np-shift-abs1-pi",
    "np-shift-abs1-let",
    "np-shift-abs1-proj",
    "np-shift-abspre-zero",
    "np-shift-abspre-step",
    "np-shift-linst-skip",
    "np-shift-linst-bvar",
    "np-shift-linst-fvar",
    "np-shift-linst-sort",
    "np-shift-linst-const",
    "np-shift-linst-lit",
    "np-shift-linst-app",
    "np-shift-linst-lam",
    "np-shift-linst-pi",
    "np-shift-linst-let",
    "np-shift-linst-proj",
    "np-shift-map-nil",
    "np-shift-map-inst1",
    "np-shift-map-lift",
    "np-shift-map-go-nil",
    "np-shift-map-go-cons",
    "np-shift-map-drop",
    "np-shift-map-droplift",
    "np-shift-map-abspre",
    "np-shift-map-repf",
    "np-shift-map-linst",
    "np-shift-map-fvtype-fvar",
    "np-shift-map-fvtype-other",
    "np-shift-map-instlift",
    "np-shift-map-erase",
    "np-shift-map-hole-go-nil",
    "np-shift-map-hole-go-cons",
    "np-shift-closet-nil",
    "np-shift-closet-cons",
    "np-shift-closel-nil",
    "np-shift-closel-cons",
];

/// The case of the walk `prefix` that returns the leaf `e` unchanged (`fvar`, `sort`, `const`,
/// `lit`): add its row and return `e`, or `None` if `e` is not such a leaf.
fn leaf(rows: &mut Rows, prefix: &str, base: &[(&str, u64)], e: u64) -> Option<u64> {
    let kind = match rows.expr(e).node {
        ExprNode::Fvar { .. } => "fvar",
        ExprNode::Sort { .. } => "sort",
        ExprNode::Const { .. } => "const",
        ExprNode::Nat { .. } | ExprNode::Str { .. } => "lit",
        _ => return None,
    };
    rows.row(&format!("{prefix}-{kind}"), base);
    Some(e)
}

/// Add the rows deriving `NpInst1(e, v, d) = out` and return `out`, one rule per case of
/// `instantiate1` chosen by the shape of `e`.
fn inst1(rows: &mut Rows, e: u64, v: u64, d: u64) -> u64 {
    let base = [("e", e), ("v", v), ("d", d)];
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index } if index == d => {
            rows.row("np-shift-inst1-eq", &base);
            v
        }
        ExprNode::Bvar { index } if index > d => {
            let out = rows.bvar(index - 1);
            let fields = [base.as_slice(), &[("i", index), ("out", out)]].concat();
            rows.row("np-shift-inst1-gt", &fields);
            out
        }
        ExprNode::Bvar { index } => {
            let fields = [base.as_slice(), &[("i", index)]].concat();
            rows.row("np-shift-inst1-below", &fields);
            e
        }
        _ => leaf(rows, "np-shift-inst1", &base, e).unwrap_or_else(|| {
            congruence(rows, "np-shift-inst1", &base, e, &mut |rows, x, under| {
                inst1(rows, x, v, d + under)
            })
        }),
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
fn inst1_below() {
    below_controls(
        "np-shift-inst1",
        "i",
        |rows, e, d| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            vec![("e", e), ("v", v), ("d", d)]
        },
        |rows, e, d| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            inst1(rows, e, v, d)
        },
    );
}

#[test]
fn inst1_leaves() {
    leaf_controls(
        "np-shift-inst1",
        &["fvar", "sort", "const", "lit"],
        |rows, e| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            vec![("e", e), ("v", v), ("d", 0)]
        },
        |rows, e| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            inst1(rows, e, v, 0)
        },
    );
}

#[test]
fn inst1_depth() {
    depth_controls(
        "np-shift-inst1",
        Bus::NpInst1,
        |rows| rows.bvar(0),
        |rows, e| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            vec![("e", e), ("v", v), ("d", 0)]
        },
        |rows, e, under| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            inst1(rows, e, v, under)
        },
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

/// Store a con-leche term in `rows`; constants and projections name `Nat` (name 0), so the rows
/// come from [`with_inductive`].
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
        Cl::Const(name, us) => {
            assert_eq!(*name, 0, "the generated constant is `Nat`");
            let us: Vec<_> = us.iter().map(|u| store_level(rows, u)).collect();
            let us = rows.levels(&us);
            let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
            rows.cnst(nat, us)
        }
        Cl::Proj(name, i, target) => {
            assert_eq!(*name, 0, "the generated structure is `Nat`");
            let target = store(rows, target);
            let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
            rows.proj(nat, *i, target)
        }
        Cl::Lit(Literal::NatVal(n)) => rows.nat(n.limbs().first().copied().unwrap_or(0)),
        Cl::Lit(Literal::StrVal(value)) => rows.node(ExprNode::Str {
            value: value.clone(),
        }),
    }
}

/// A small term of depth at most `depth` from the seed (a linear congruential generator).
fn term(seed: &mut u64, depth: u32) -> Cl {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let pick = (*seed >> 33) % if depth == 0 { 7 } else { 12 };
    let child = |seed: &mut u64| Rc::new(term(seed, depth - 1));
    let small = (*seed >> 40) % 4;
    let nat = |us| Cl::Const(0, us);
    match pick {
        0 => cl::bvar(small),
        1 => cl::fvar(small % 3, cl::sort0()),
        2 => cl::sort0(),
        3 => cl::sort(vlean_conleche::level::succ(ClLevel::Param(1))),
        // A free variable whose annotation is not `Sort 0` (closed, as the store requires).
        4 => cl::fvar(
            small % 3,
            if small.is_multiple_of(2) {
                cl::sort(ClLevel::Param(0))
            } else {
                nat(vec![ClLevel::Param(0)])
            },
        ),
        5 => nat(if small.is_multiple_of(2) {
            Vec::new()
        } else {
            vec![ClLevel::Param(1)]
        }),
        6 => Cl::Lit(if small.is_multiple_of(2) {
            Literal::NatVal(NatLit::from_u128(u128::from(small)))
        } else {
            Literal::StrVal("s".repeat(small as usize))
        }),
        7 => Cl::App(child(seed), child(seed)),
        8 => Cl::Lam(child(seed), child(seed)),
        9 => Cl::ForallE(child(seed), child(seed)),
        10 => Cl::LetE(child(seed), child(seed), child(seed)),
        _ => Cl::Proj(0, small % 2, child(seed)),
    }
}

/// On 48 small terms, the circuit derives `NpInst1(e, v, d) = out` exactly for con-leche's
/// `instantiate1 e v d`, and both checkers accept the derivations.
#[test]
fn inst1_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductive();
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
        let changed = leaf(&mut rows, u64::from(matches!(kind, "lam" | "pi" | "let")));
        let e = match kind {
            "app" => rows.app(s, changed),
            "lam" => rows.lam(s, changed),
            "pi" => rows.pi(s, changed),
            "let" => rows.let_(s, s, changed),
            _ => rows.proj(nat, 0, changed),
        };
        let out = walk(&mut rows, e);
        assert_ne!(out, e, "{prefix}-{kind}: the control changes its child");
        rows.nth(&format!("{prefix}-{kind}"), 0);
        rows.accept(&m);
        // Remove every `leaf_rule` row at the changed child (and none at the other children).
        while let Some(nth) = rows
            .certificate()
            .rules
            .iter()
            .filter(|row| row.rule == leaf_rule)
            .position(|row| row.fields["e"] == Field::Integer(changed))
        {
            rows.remove(leaf_rule, nth);
        }
        let missing = format!("missing structural premise NestedPublic({bus:?}");
        rows.reject(&m, &missing, Expect::Bus(bus), &format!("{prefix}-{kind}"));
    }
}

/// Controls of the cases `<prefix>-<kind>` that return a leaf unchanged: each `kind` (`bvar`,
/// `fvar`, `sort`, `const`, `lit`) derived with `walk` and accepted; the rule at an application,
/// with the row fields `base(rows, e)`, rejected at the row's equations.
fn leaf_controls(
    prefix: &str,
    kinds: &[&str],
    base: impl Fn(&mut Rows, u64) -> Vec<(&'static str, u64)>,
    walk: impl Fn(&mut Rows, u64) -> u64,
) {
    let m = Mutations::new();
    for kind in kinds {
        let (mut rows, nat) = with_inductive();
        let ty = rows.sort_zero();
        let es = match *kind {
            "bvar" => vec![rows.bvar(0)],
            "fvar" => vec![rows.fvar(0, ty)],
            "sort" => vec![ty],
            "const" => {
                let nil = rows.levels(&[]);
                vec![rows.cnst(nat, nil)]
            }
            // Both literal kinds: a natural and a string.
            _ => vec![rows.nat(3), rows.node(ExprNode::Str { value: "s".into() })],
        };
        for e in es {
            assert_eq!(walk(&mut rows, e), e, "{prefix}-{kind}");
        }
        let rule = format!("{prefix}-{kind}");
        rows.nth(&rule, 0);
        rows.accept(&m);
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let e = rows.app(ty, ty);
        let fields = base(&mut rows, e);
        rows.row(&rule, &fields);
        let air = air_of(&m, &rule);
        rows.reject(&m, "shape mismatch", Expect::Air(air), &rule);
    }
}

/// Controls of `<prefix>-below` (`.bvar i` with `i` below the cutoff, the field `index`):
/// `bvar 0` at cutoff 1 derived with `walk(rows, e, cutoff)` and accepted; `bvar 1` at cutoff 1,
/// with the row fields `base(rows, e, cutoff)`, rejected at the comparison.
fn below_controls(
    prefix: &str,
    index: &str,
    base: impl Fn(&mut Rows, u64, u64) -> Vec<(&'static str, u64)>,
    walk: impl Fn(&mut Rows, u64, u64) -> u64,
) {
    let m = Mutations::new();
    let rule = format!("{prefix}-below");
    let mut rows = Rows::new();
    let e = rows.bvar(0);
    assert_eq!(walk(&mut rows, e, 1), e, "{rule}");
    rows.nth(&rule, 0);
    rows.accept(&m);
    let mut rows = Rows::new();
    let e = rows.bvar(1);
    let fields = [base(&mut rows, e, 1), vec![(index, 1)]].concat();
    rows.row(&rule, &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        &format!("{rule} at the cutoff"),
    );
}

/// For each binder kind (`lam`, `pi`, `let`) of the walk `prefix`, a congruence row whose body
/// image `body(rows)` is taken at the binder's own depth instead of one more, rejected at the
/// body's premise on `bus`. `base(rows, e)` gives the row's fixed fields at depth 0, and
/// `walk(rows, e, under)` derives the walk `under` binders deeper.
fn depth_controls(
    prefix: &str,
    bus: Bus,
    body: impl Fn(&mut Rows) -> u64,
    base: impl Fn(&mut Rows, u64) -> Vec<(&'static str, u64)>,
    walk: impl Fn(&mut Rows, u64, u64) -> u64,
) {
    let m = Mutations::new();
    for kind in ["lam", "pi", "let"] {
        let mut rows = Rows::new();
        let (s, b) = (rows.sort_zero(), body(&mut rows));
        let t2 = walk(&mut rows, s, 0);
        let b2 = walk(&mut rows, b, 0);
        let (e, out, children) = match kind {
            "lam" => (rows.lam(s, b), rows.lam(t2, b2), vec![("t", s), ("b", b)]),
            "pi" => (rows.pi(s, b), rows.pi(t2, b2), vec![("t", s), ("b", b)]),
            _ => (
                rows.let_(s, s, b),
                rows.let_(t2, t2, b2),
                vec![("t", s), ("x", s), ("b", b), ("x_prime", t2)],
            ),
        };
        let images = [("t_prime", t2), ("b_prime", b2), ("out", out)];
        let fields = [base(&mut rows, e), children, images.to_vec()].concat();
        let rule = format!("{prefix}-{kind}");
        rows.row(&rule, &fields);
        let missing = format!("missing structural premise NestedPublic({bus:?}");
        rows.reject(&m, &missing, Expect::Bus(bus), &format!("{rule} body at d"));
    }
}

/// Reject `rows` in both checkers when the failure shows on several buses: the replay fails with
/// `reason`, and exactly `buses` are unbalanced (no AIR equation fails).
fn reject_on(rows: &Rows, m: &Mutations, reason: &str, buses: &[Bus], label: &str) {
    reject_on_airs(rows, m, reason, &[], buses, label);
}

/// [`reject_on`] with failing AIR equations `airs` as well.
fn reject_on_airs(
    rows: &Rows,
    m: &Mutations,
    reason: &str,
    airs: &[&str],
    buses: &[Bus],
    label: &str,
) {
    let error = vlean_refcheck::check_assuming(rows.certificate(), &[])
        .expect_err(label)
        .to_string();
    assert!(error.contains(reason), "{label}: {error}");
    super::harness::reject_exact(m, &rows.traces(m), airs, buses, label);
}

/// Add the rows deriving `NpInstL(e, [vs…], d) = out` and return `out`; the `NpTake` facts
/// (family `tele`) are stated by hand. The rule is chosen by the shape of `e`.
fn instl(rows: &mut Rows, e: u64, vs: &[u64], d: u64) -> u64 {
    let a = rows.exprs(vs);
    let base = [("e", e), ("vs", a), ("d", d)];
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index: j } if j < d => {
            rows.row("np-shift-instl-below", &[&base[..], &[("j", j)]].concat());
            e
        }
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
        _ => leaf(rows, "np-shift-instl", &base, e).unwrap_or_else(|| {
            congruence(rows, "np-shift-instl", &base, e, &mut |rows, x, under| {
                instl(rows, x, vs, d + under)
            })
        }),
    }
}

fn instl_base(rows: &mut Rows, e: u64, d: u64) -> Vec<(&'static str, u64)> {
    let ty = rows.sort_zero();
    let v = rows.fvar(0, ty);
    let vs = rows.exprs(&[v]);
    vec![("e", e), ("vs", vs), ("d", d)]
}

fn instl_at(rows: &mut Rows, e: u64, d: u64) -> u64 {
    let ty = rows.sort_zero();
    let v = rows.fvar(0, ty);
    instl(rows, e, &[v], d)
}

#[test]
fn instl_below() {
    below_controls("np-shift-instl", "j", instl_base, instl_at);
}

#[test]
fn instl_leaves() {
    leaf_controls(
        "np-shift-instl",
        &["fvar", "sort", "const", "lit"],
        |rows, e| instl_base(rows, e, 0),
        |rows, e| instl_at(rows, e, 0),
    );
}

#[test]
fn instl_depth() {
    depth_controls(
        "np-shift-instl",
        Bus::NpInstL,
        |rows| rows.bvar(0),
        |rows, e| instl_base(rows, e, 0),
        instl_at,
    );
}

/// `instl-hit` and `instlift-hit` at `bvar j` with `j < d`, where `j - d` wraps: refused at
/// `d <= j` and by the missing lookups at the wrapped index.
#[test]
fn list_hit_below_d() {
    let m = Mutations::new();
    for rule in ["np-shift-instl-hit", "np-shift-instlift-hit"] {
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let (e, v) = (rows.bvar(0), rows.fvar(0, ty));
        let (vs, nil) = (rows.exprs(&[v]), rows.exprs(&[]));
        get(&mut rows, &[v], 0);
        let base = [
            ("e", e),
            ("vs", vs),
            ("d", 1),
            ("j", 0),
            ("x", v),
            ("out", v),
        ];
        let buses: &[Bus] = if rule == "np-shift-instl-hit" {
            assert_eq!(instl(&mut rows, v, &[], 1), v);
            rows.row(rule, &[&base[..], &[("p", nil)]].concat());
            &[Bus::Range12, Bus::Get, Bus::NpTake]
        } else {
            assert_eq!(lift(&mut rows, v, 1, 0), v);
            rows.row(rule, &base);
            &[Bus::Range12, Bus::Get]
        };
        reject_on(
            &rows,
            &m,
            "shape mismatch",
            buses,
            &format!("{rule} at j < d"),
        );
    }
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
    let (mut rows, _) = with_inductive();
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

/// Add the rows deriving `NpLift(e, n, c) = out` and return `out`.
fn lift(rows: &mut Rows, e: u64, n: u64, cutoff: u64) -> u64 {
    let base = [("e", e), ("n", n), ("c", cutoff)];
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index } if index < cutoff => {
            rows.row(
                "np-shift-lift-below",
                &[&base[..], &[("i", index)]].concat(),
            );
            e
        }
        ExprNode::Bvar { index } => {
            let out = rows.bvar(index + n);
            let fields = [("i", index), ("out", out)];
            rows.row("np-shift-lift-var", &[&base[..], &fields].concat());
            out
        }
        _ => leaf(rows, "np-shift-lift", &base, e).unwrap_or_else(|| {
            congruence(rows, "np-shift-lift", &base, e, &mut |rows, x, under| {
                lift(rows, x, n, cutoff + under)
            })
        }),
    }
}

fn lift_base(_: &mut Rows, e: u64, cutoff: u64) -> Vec<(&'static str, u64)> {
    vec![("e", e), ("n", 2), ("c", cutoff)]
}

#[test]
fn lift_below() {
    below_controls("np-shift-lift", "i", lift_base, |rows, e, cutoff| {
        lift(rows, e, 2, cutoff)
    });
}

#[test]
fn lift_leaves() {
    leaf_controls(
        "np-shift-lift",
        &["fvar", "sort", "const", "lit"],
        |rows, e| lift_base(rows, e, 0),
        |rows, e| lift(rows, e, 2, 0),
    );
}

#[test]
fn lift_depth() {
    depth_controls(
        "np-shift-lift",
        Bus::NpLift,
        |rows| rows.bvar(0),
        |rows, e| lift_base(rows, e, 0),
        |rows, e, under| lift(rows, e, 2, under),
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
    let (mut rows, _) = with_inductive();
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

/// Add the rows deriving `NpInstLift(e, [vs…], d) = out` and return `out`.
fn instlift(rows: &mut Rows, e: u64, vs: &[u64], d: u64) -> u64 {
    let a = rows.exprs(vs);
    let base = [("e", e), ("vs", a), ("d", d)];
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index: j } if j < d => {
            rows.row(
                "np-shift-instlift-below",
                &[&base[..], &[("j", j)]].concat(),
            );
            e
        }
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
        _ => leaf(rows, "np-shift-instlift", &base, e).unwrap_or_else(|| {
            congruence(
                rows,
                "np-shift-instlift",
                &base,
                e,
                &mut |rows, x, under| instlift(rows, x, vs, d + under),
            )
        }),
    }
}

fn instlift_at(rows: &mut Rows, e: u64, d: u64) -> u64 {
    let ty = rows.sort_zero();
    let v = rows.fvar(0, ty);
    instlift(rows, e, &[v], d)
}

#[test]
fn instlift_below() {
    below_controls("np-shift-instlift", "j", instl_base, instlift_at);
}

#[test]
fn instlift_leaves() {
    leaf_controls(
        "np-shift-instlift",
        &["fvar", "sort", "const", "lit"],
        |rows, e| instl_base(rows, e, 0),
        |rows, e| instlift_at(rows, e, 0),
    );
}

#[test]
fn instlift_depth() {
    depth_controls(
        "np-shift-instlift",
        Bus::NpInstLift,
        |rows| rows.bvar(0),
        |rows, e| instl_base(rows, e, 0),
        instlift_at,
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
    let (mut rows, _) = with_inductive();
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
    let (mut rows, _) = with_inductive();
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

/// Add the rows deriving `NpAbs1(e, i, k) = out` and return `out`.
fn abs1(rows: &mut Rows, e: u64, i: u64, k: u64) -> u64 {
    let base = [("e", e), ("i", i), ("k", k)];
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { .. } => {
            rows.row("np-shift-abs1-bvar", &base);
            e
        }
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
        _ => leaf(rows, "np-shift-abs1", &base, e).unwrap_or_else(|| {
            congruence(rows, "np-shift-abs1", &base, e, &mut |rows, x, under| {
                abs1(rows, x, i, k + under)
            })
        }),
    }
}

#[test]
fn abs1_leaves() {
    leaf_controls(
        "np-shift-abs1",
        &["bvar", "sort", "const", "lit"],
        |_, e| vec![("e", e), ("i", 0), ("k", 0)],
        |rows, e| abs1(rows, e, 0, 0),
    );
}

#[test]
fn abs1_depth() {
    depth_controls(
        "np-shift-abs1",
        Bus::NpAbs1,
        |rows| {
            let ty = rows.sort_zero();
            rows.fvar(0, ty)
        },
        |_, e| vec![("e", e), ("i", 0), ("k", 0)],
        |rows, e, under| abs1(rows, e, 0, under),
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
    let (mut rows, _) = with_inductive();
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
    let (mut rows, _) = with_inductive();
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

/// Add the rows deriving `NpLInst(e, [us…]) = out` and return `out`; the
/// `NpLSubst` and `NpLSubstA` facts (family `level`) are stated by hand.
fn linst(rows: &mut Rows, e: u64, us: &[u64]) -> u64 {
    let a = rows.levels(us);
    let base = [("e", e), ("us", a)];
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { .. } => {
            rows.row("np-shift-linst-bvar", &base);
            e
        }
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
        _ => leaf(rows, "np-shift-linst", &base, e).unwrap_or_else(|| {
            congruence(rows, "np-shift-linst", &base, e, &mut |rows, x, _| {
                linst(rows, x, us)
            })
        }),
    }
}

#[test]
fn linst_leaves() {
    leaf_controls(
        "np-shift-linst",
        &["bvar", "lit"],
        |rows, e| {
            let zero = rows.zero();
            let one = rows.succ(zero);
            let us = rows.levels(&[one]);
            vec![("e", e), ("us", us)]
        },
        |rows, e| {
            let zero = rows.zero();
            let one = rows.succ(zero);
            linst(rows, e, &[one])
        },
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
    let (mut rows, _) = with_inductive();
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

/// The cons rules of `NpMap`, by operation (operation 9 has one per case of `fvarTypeD`).
const MAP_RULES: [(u64, &str); 11] = [
    (1, "inst1"),
    (2, "lift"),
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

/// Add the rows deriving the image of the entry `x` under the operation of `a`; return the
/// image, the cons rule's name and its operation-specific fields. The `NpRepF` and `NpErase`
/// facts (family `apps`) are stated by hand.
fn map_entry(
    rows: &mut Rows,
    a: &MapArgs,
    x: u64,
) -> (u64, &'static str, Vec<(&'static str, u64)>) {
    let [n1, n2, n3] = a.n;
    let ea = rows.exprs(&a.ea);
    match a.op {
        1 => {
            let v = get(rows, &a.ea, 0);
            (inst1(rows, x, v, n1), "inst1", vec![("v", v)])
        }
        2 => (lift(rows, x, n1, n2), "lift", vec![]),
        3 => unreachable!("operation 3 is derived by `map_go`"),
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
    if a.op == 3 {
        return map_go(rows, a.n[0], &a.la, xs, 0, &[]);
    }
    let base = map_base(rows, a);
    let Some((&x, xt)) = xs.split_first() else {
        let nil = rows.exprs(&[]);
        let fields = [("op", a.op), ("xs", nil), ("ys", nil)];
        rows.row("np-shift-map-nil", &[&base[..], &fields].concat());
        return Vec::new();
    };
    let yt = map(rows, a, xt);
    let (y, rule, extra) = map_entry(rows, a, x);
    let arrays = map_cons(rows, x, y, xt, &yt);
    let fields = [&base[..], &arrays, &extra].concat();
    rows.row(&format!("np-shift-map-{rule}"), &fields);
    [&[y][..], &yt].concat()
}

/// The array fields of a `cons` row of `NpMap`: `xs = [x] ++ xt`, `ys = [y] ++ yt` (with the
/// `Concat` rows).
fn map_cons(rows: &mut Rows, x: u64, y: u64, xt: &[u64], yt: &[u64]) -> Vec<(&'static str, u64)> {
    let xs = super::np_tele::concat(rows, &[x], xt);
    let ys = super::np_tele::concat(rows, &[y], yt);
    let (nil, xh, yh) = (rows.exprs(&[]), rows.exprs(&[x]), rows.exprs(&[y]));
    let (xt, yt) = (rows.exprs(xt), rows.exprs(yt));
    vec![
        ("xs", xs),
        ("ys", ys),
        ("x", x),
        ("y", y),
        ("xt", xt),
        ("yt", yt),
        ("nil", nil),
        ("xh", xh),
        ("yh", yh),
    ]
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
    rows.reject(&m, "shape mismatch", Expect::Air(air), "nil at a cons");
    // Rejected: the generic `nil` at operation 3, which is `mapIdx.go`'s.
    let mut rows = Rows::new();
    let a = map_args(&mut rows, 3);
    let base = map_base(&mut rows, &a);
    let nil = rows.exprs(&[]);
    let fields = [("op", 3), ("xs", nil), ("ys", nil)];
    rows.row("np-shift-map-nil", &[&base[..], &fields].concat());
    let air = air_of(&m, "np-shift-map-nil");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "nil at operation 3");
}

/// Add the rows deriving `NpMap(3, n1, 0, j, [acc…], la, [xs…]) = ys`, that is core's
/// `mapIdx.go (fun i d => d.liftLooseBVars n1 i) (xs.drop j) acc`, and return the entries of `ys`.
fn map_go(rows: &mut Rows, n1: u64, la: &[u64], xs: &[u64], j: u64, acc: &[u64]) -> Vec<u64> {
    let (ea, la_id, xs_id) = (rows.exprs(acc), rows.levels(la), rows.exprs(xs));
    let base = [
        ("n1", n1),
        ("n3", j),
        ("ea", ea),
        ("la", la_id),
        ("xs", xs_id),
    ];
    if j as usize >= xs.len() {
        rows.row("np-shift-map-go-nil", &base);
        return acc.to_vec();
    }
    let x = get(rows, xs, j as usize);
    let y = lift(rows, x, n1, acc.len() as u64);
    let acc2 = [acc, &[y]].concat();
    let ys = map_go(rows, n1, la, xs, j + 1, &acc2);
    let (ys_id, ea2) = (rows.exprs(&ys), rows.exprs(&acc2));
    let fields = [("ys", ys_id), ("x", x), ("y", y), ("ea_prime", ea2)];
    rows.row("np-shift-map-go-cons", &[&base[..], &fields].concat());
    ys
}

#[test]
fn map_go_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(map_go(&mut rows, 1, &[], &[], 0, &[]), Vec::<u64>::new());
    rows.accept(&m);
    // Rejected: `go` ends while an entry remains at `j`.
    let mut rows = Rows::new();
    let x = rows.bvar(0);
    let (xs, nil, la) = (rows.exprs(&[x]), rows.exprs(&[]), rows.levels(&[]));
    let fields = [("n1", 1), ("n3", 0), ("ea", nil), ("la", la), ("xs", xs)];
    rows.row("np-shift-map-go-nil", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "go-nil before the end",
    );
}

#[test]
fn map_go_cons() {
    let m = Mutations::new();
    // Accepted: `[bvar 0, bvar 0].mapIdx (fun i d => d.liftLooseBVars 1 i)`.
    let mut rows = Rows::new();
    let b0 = rows.bvar(0);
    let ys = map_go(&mut rows, 1, &[], &[b0, b0], 0, &[]);
    assert_eq!(ys, vec![rows.bvar(1), b0]);
    rows.accept(&m);
    // Rejected: entry 1 lifted at cutoff 0 instead of the accumulator's size 1.
    let mut rows = Rows::new();
    let b0 = rows.bvar(0);
    let b1 = rows.bvar(1);
    get(&mut rows, &[b0, b0], 1);
    assert_eq!(lift(&mut rows, b0, 1, 0), b1);
    let ys = map_go(&mut rows, 1, &[], &[b0, b0], 2, &[b1, b1]);
    let (xs, ea, la) = (rows.exprs(&[b0, b0]), rows.exprs(&[b1]), rows.levels(&[]));
    let (ys, ea2) = (rows.exprs(&ys), rows.exprs(&[b1, b1]));
    let fields = [
        ("n1", 1),
        ("n3", 1),
        ("ea", ea),
        ("la", la),
        ("xs", xs),
        ("ys", ys),
        ("x", b0),
        ("y", b1),
        ("ea_prime", ea2),
    ];
    rows.row("np-shift-map-go-cons", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpLift",
        Expect::Bus(Bus::NpLift),
        "go-cons at cutoff 0",
    );
    // Rejected: the rest of the walk is dropped.
    let mut rows = Rows::new();
    let b0 = rows.bvar(0);
    map_go(&mut rows, 1, &[], &[b0], 0, &[]);
    rows.remove("np-shift-map-go-nil", 0);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpMap",
        Expect::Bus(Bus::NpMap),
        "go-cons without the rest",
    );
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

/// Per cons rule: a two-entry map accepted, and a one-entry row claiming the entry is its own
/// image rejected at the operation's premise (or, for `fvarTypeD`, at the row's equations: its
/// first case at a free variable whose annotation differs from it, its second at a free
/// variable).
#[test]
fn map_cons_rules() {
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
        let (_, _, extra) = map_entry(&mut rows, &a, x);
        let base = map_base(&mut rows, &a);
        let arrays = map_cons(&mut rows, x, x, &[], &[]);
        let name = format!("np-shift-map-{rule}");
        rows.row(&name, &[&base[..], &arrays, &extra].concat());
        let (reason, expected) = match rule {
            "inst1" => ("NpInst1", Expect::Bus(Bus::NpInst1)),
            "lift" | "droplift" => ("NpLift", Expect::Bus(Bus::NpLift)),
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

/// Per cons rule, the recursive premise `NpMap(op, …, xt) = yt`: a one-entry map whose tail row
/// is dropped, one whose tail row has another operation, and a row whose `yt` is not the image
/// of `xt`, each rejected at `NpMap`.
#[test]
fn map_prefix() {
    let m = Mutations::new();
    for (op, rule) in MAP_RULES {
        let name = format!("np-shift-map-{rule}");
        for forgery in ["dropped", "other op", "forged"] {
            let mut rows = Rows::new();
            let a = map_args(&mut rows, op);
            let x = map_control_entry(&mut rows, rule);
            match forgery {
                "dropped" => {
                    map(&mut rows, &a, &[x]);
                    rows.remove("np-shift-map-nil", 0);
                }
                "other op" => {
                    map(&mut rows, &a, &[x]);
                    rows.set("np-shift-map-nil", 0, "op", if op == 1 { 2 } else { 1 });
                }
                _ => {
                    map(&mut rows, &a, &[]);
                    let (y, _, extra) = map_entry(&mut rows, &a, x);
                    let base = map_base(&mut rows, &a);
                    let arrays = map_cons(&mut rows, x, y, &[], &[x]);
                    rows.row(&name, &[&base[..], &arrays, &extra].concat());
                }
            }
            rows.reject(
                &m,
                "missing structural premise NestedPublic(NpMap",
                Expect::Bus(Bus::NpMap),
                &format!("{name} {forgery}"),
            );
        }
    }
}

/// Per operation, on 4 lists of small terms, the circuit derives `NpMap(op, …, xs) = ys`
/// exactly for `xs.map f` with con-leche's `f`, and both checkers accept the derivations.
#[test]
fn map_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductive();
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
                    3 => cl::lift_loose_bvars(n[0], j as u64, x),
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

fn range(rows: &mut Rows, e: u64, i: u64, n: u64, c: u64) -> u64 {
    let base = [("e", e), ("i", i), ("n", n), ("c", c)];
    if n == 0 {
        rows.row("np-shift-range-zero", &base);
        return e;
    }
    if rows.expr(e).fvb <= i {
        rows.row("np-shift-range-skip", &base);
        return e;
    }
    if let ExprNode::Fvar { level, .. } = rows.expr(e).node {
        if level >= i + n {
            rows.row(
                "np-shift-range-keep",
                &[&base[..], &[("idx", level)]].concat(),
            );
            return e;
        }
        let out = rows.bvar(c + i + n - 1 - level);
        rows.row(
            "np-shift-range-hit",
            &[&base[..], &[("idx", level), ("out", out)]].concat(),
        );
        return out;
    }
    congruence(rows, "np-shift-range", &base, e, &mut |rows, x, under| {
        range(rows, x, i, n, c + under)
    })
}

#[test]
fn range_subterms() {
    congruence_controls(
        "np-shift-range",
        Bus::NpRange,
        "np-shift-range-hit",
        |rows, _| {
            let ty = rows.sort_zero();
            rows.fvar(2, ty)
        },
        |rows, e| range(rows, e, 1, 3, 2),
    );
    depth_controls(
        "np-shift-range",
        Bus::NpRange,
        |rows| {
            let ty = rows.sort_zero();
            rows.fvar(2, ty)
        },
        |_, e| vec![("e", e), ("i", 1), ("n", 3), ("c", 0)],
        |rows, e, u| range(rows, e, 1, 3, u),
    );
}

/// Check the range function and the independently built circuit derivation against
/// repeated single abstraction, including nonzero base indices and binder cursors.
#[test]
fn range_agrees_with_single_abstractions() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductive();
    let mut seed = 41;
    for case in 0..96 {
        let term = term(&mut seed, 3);
        let (i, n, c) = (case % 3, (case / 3) % 4, (case / 12) % 4);
        let mut expected = term.clone();
        for k in (0..n).rev() {
            expected = cl::abstract1(&expected, i + k, c + n - 1 - k);
        }
        assert_eq!(cl::abstract_range(&term, i, n, c), expected, "case {case}");
        let e = store(&mut rows, &term);
        let out = range(&mut rows, e, i, n, c);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

#[test]
fn range_boundaries() {
    let m = Mutations::new();
    for (level, rule) in [(0, "skip"), (1, "hit"), (3, "keep")] {
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let e = rows.fvar(level, ty);
        let out = range(&mut rows, e, 1, 2, 4);
        assert_eq!(out, if level == 1 { rows.bvar(5) } else { e });
        rows.accept(&m);
        let name = format!("np-shift-range-{rule}");
        match rule {
            "hit" => {
                let wrong = rows.bvar(4);
                rows.set(&name, 0, "out", wrong);
                rows.reject(
                    &m,
                    "shape mismatch",
                    Expect::Air(air_of(&m, &name)),
                    "wrong cursor",
                );
            }
            "skip" => {
                rows.set(&name, 0, "i", 0);
                rows.reject(
                    &m,
                    "shift bound",
                    Expect::Bus(Bus::Range12),
                    "skip a live variable",
                );
            }
            _ => {
                rows.set(&name, 0, "n", 3);
                rows.reject(
                    &m,
                    "shape mismatch",
                    Expect::Bus(Bus::Range12),
                    "keep a live variable",
                );
            }
        }
    }
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(1, ty);
    let out = range(&mut rows, e, 0, 2, 3);
    rows.row(
        "np-shift-abspre-range",
        &[("e", e), ("out", out), ("n", 2), ("c", 3)],
    );
    rows.accept(&m);
    rows.set("np-shift-abspre-range", 0, "n", 1);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpRange",
        Expect::Bus(Bus::NpRange),
        "prefix length",
    );
}

fn reverse(rows: &mut Rows, vs: &[u64]) -> u64 {
    let Some((&x, rest)) = vs.split_first() else {
        let nil = rows.exprs(&[]);
        rows.row("reverse-nil", &[("xs", nil)]);
        return nil;
    };
    let p = reverse(rows, rest);
    let tail = rows.exprs(rest);
    let xs = rows.exprs(&vs.iter().copied().rev().collect::<Vec<_>>());
    let ([(_, nil), (_, args)], vs) = super::np_tele::cons(rows, x, rest);
    rows.row(
        "reverse-snoc",
        &[
            ("x", x),
            ("args", args),
            ("nil", nil),
            ("out", vs),
            ("p", p),
            ("prev", tail),
            ("xs", xs),
        ],
    );
    xs
}

#[test]
fn empty_range() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(1, ty);
    assert_eq!(range(&mut rows, e, 1, 0, 4), e);
    rows.accept(&m);
    let rule = "np-shift-range-zero";
    rows.set(rule, 0, "n", 1);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, rule)),
        "nonempty range",
    );
}

#[test]
fn instl_rejects_an_unreversed_substitution_array() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (x, y) = (rows.fvar(0, ty), rows.fvar(1, ty));
    let e = rows.bvar(0);
    let vs = rows.exprs(&[x, y]);
    let xs = reverse(&mut rows, &[x, y]);
    get(&mut rows, &[y, x], 1);
    get(&mut rows, &[x, y], 1);
    let rule = "np-shift-instl-fvhit";
    rows.row(
        rule,
        &[
            ("e", e),
            ("j", 0),
            ("d", 0),
            ("vs", vs),
            ("xs", xs),
            ("out", x),
        ],
    );
    rows.accept(&m);
    // Both lookups return fvars. Only the reversal premise distinguishes them.
    rows.set(rule, 0, "xs", vs);
    rows.set(rule, 0, "out", y);
    rows.reject(
        &m,
        "missing structural premise ArrayReverse",
        Expect::Bus(Bus::ArrayReverse),
        "wrong substitution order",
    );
}

#[test]
fn instl_selected_entry_must_be_a_free_variable() {
    let m = Mutations::new();
    for bad in [false, true] {
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let x = if bad { rows.bvar(0) } else { rows.fvar(0, ty) };
        let e = rows.bvar(3);
        let vs = rows.exprs(&[ty, x]);
        let xs = reverse(&mut rows, &[ty, x]);
        get(&mut rows, &[x, ty], 0);
        let rule = "np-shift-instl-fvhit";
        rows.row(
            rule,
            &[
                ("e", e),
                ("j", 3),
                ("d", 2),
                ("vs", vs),
                ("xs", xs),
                ("out", x),
            ],
        );
        if bad {
            rows.reject(
                &m,
                "shape mismatch",
                Expect::Air(air_of(&m, rule)),
                "bvar needs the prefix",
            );
        } else {
            rows.accept(&m);
        }
    }
}

/// Add the rows deriving `<bus>([ds…], j, i, body) = out` for `rel` (`closet`: `NpCloseT`, Π
/// binders; `closel`: `NpCloseL`, λ binders) and return `out`.
fn close(rows: &mut Rows, rel: &str, ds: &[u64], j: u64, i: u64, body: u64) -> u64 {
    let a = rows.exprs(ds);
    let base = [("ds", a), ("j", j), ("i", i), ("body", body)];
    if j as usize >= ds.len() {
        let out = range(rows, body, i, j, 0);
        rows.row(
            &format!("np-shift-{rel}-nil"),
            &[&base[..], &[("out", out)]].concat(),
        );
        return out;
    }
    let dom = get(rows, ds, j as usize);
    let inner = close(rows, rel, ds, j + 1, i, body);
    let abs = range(rows, dom, i, j, 0);
    let out = if rel == "closet" {
        rows.pi(abs, inner)
    } else {
        rows.lam(abs, inner)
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
    range(&mut rows, body, 0, 0, 0);
    let fields = [
        ("ds", ds),
        ("j", 0),
        ("i", 0),
        ("body", body),
        ("out", body),
    ];
    rows.row(&format!("np-shift-{rel}-nil"), &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        &format!("{rel} nil before the end"),
    );
    // A dependent domain at j=1 must abstract variable i. Abstracting
    // i+1, or leaving the domain open, cannot supply this premise.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let dom = rows.fvar(1, ty);
    let ds = [ty, dom];
    let a = rows.exprs(&ds);
    get(&mut rows, &ds, 1);
    let inner = close(&mut rows, rel, &ds, 2, 1, ty);
    let abs = range(&mut rows, dom, 2, 1, 0);
    let out = binder(&mut rows, abs, inner);
    rows.row(
        &format!("np-shift-{rel}-cons"),
        &[
            ("ds", a),
            ("j", 1),
            ("i", 1),
            ("body", ty),
            ("dom", dom),
            ("inner", inner),
            ("abs", abs),
            ("out", out),
        ],
    );
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpRange",
        Expect::Bus(Bus::NpRange),
        "wrong domain window",
    );
    // The nil case must also abstract the body.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let body = rows.fvar(1, ty);
    close(&mut rows, rel, &[ty], 1, 1, body);
    rows.set(&format!("np-shift-{rel}-nil"), 0, "out", body);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpRange",
        Expect::Bus(Bus::NpRange),
        "unclosed body",
    );
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let body = rows.fvar(3, ty);
    let ds = [ty, ty];
    let a = rows.exprs(&ds);
    get(&mut rows, &ds, 1);
    let inner = close(&mut rows, rel, &ds, 2, 2, body);
    let abs = range(&mut rows, ty, 1, 1, 0);
    let out = binder(&mut rows, abs, inner);
    rows.row(
        &format!("np-shift-{rel}-cons"),
        &[
            ("ds", a),
            ("j", 1),
            ("i", 1),
            ("body", body),
            ("dom", ty),
            ("inner", inner),
            ("abs", abs),
            ("out", out),
        ],
    );
    let bus = if rel == "closet" {
        Bus::NpCloseT
    } else {
        Bus::NpCloseL
    };
    rows.reject(
        &m,
        &format!("missing structural premise NestedPublic({bus:?}"),
        Expect::Bus(bus),
        &format!("{rel} cons with the rest at i + j"),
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
/// con-leche's `closeTelescope` on the suffix followed by j single abstractions, and both checkers accept the
/// derivations.
#[test]
fn closet_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductive();
    let mut seed = 41;
    for case in 0..48 {
        let (doms, body, i) = telescope(&mut seed);
        let j = (case % (doms.len() + 1)) as u64;
        let mut expected = cl::close_telescope(&doms[j as usize..], i + j, &body);
        for k in (0..j).rev() {
            expected = cl::abstract1(&expected, i + k, j - 1 - k);
        }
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
/// con-leche's `closeLams` on the suffix followed by j single abstractions, and both checkers accept the derivations.
#[test]
fn closel_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductive();
    let mut seed = 43;
    for case in 0..48 {
        let (doms, body, i) = telescope(&mut seed);
        let j = (case % (doms.len() + 1)) as u64;
        let mut expected = cl::close_lams(&doms[j as usize..], i + j, &body);
        for k in (0..j).rev() {
            expected = cl::abstract1(&expected, i + k, j - 1 - k);
        }
        let ds: Vec<_> = doms.iter().map(|d| store(&mut rows, d)).collect();
        let body = store(&mut rows, &body);
        let out = close(&mut rows, "closel", &ds, j, i, body);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

/// Over the 48 terms of the `inst1` comparison, the generator reaches every node kind: both
/// literal kinds, constants, projections, and free variables annotated by other than `Sort 0`.
#[test]
fn term_reaches_every_node_kind() {
    fn kinds(e: &Cl, seen: &mut std::collections::BTreeSet<&'static str>) {
        seen.insert(match e {
            Cl::BVar(_) => "bvar",
            Cl::FVar(_, ty) if **ty == cl::sort0() => "fvar",
            Cl::FVar(..) => "fvar-annotated",
            Cl::Sort(_) => "sort",
            Cl::Const(..) => "const",
            Cl::App(..) => "app",
            Cl::Lam(..) => "lam",
            Cl::ForallE(..) => "pi",
            Cl::LetE(..) => "let",
            Cl::Lit(Literal::NatVal(_)) => "nat",
            Cl::Lit(Literal::StrVal(_)) => "str",
            Cl::Proj(..) => "proj",
        });
        match e {
            Cl::App(a, b) | Cl::Lam(a, b) | Cl::ForallE(a, b) => {
                kinds(a, seen);
                kinds(b, seen);
            }
            Cl::LetE(a, b, c) => {
                kinds(a, seen);
                kinds(b, seen);
                kinds(c, seen);
            }
            Cl::Proj(_, _, a) => kinds(a, seen),
            _ => {}
        }
    }
    let (mut seed, mut seen) = (7, std::collections::BTreeSet::new());
    for _ in 0..48 {
        kinds(&term(&mut seed, 3), &mut seen);
    }
    assert_eq!(seen.len(), 12, "{seen:?}");
}

/// `drop-step` and `abspre-step` at `n = 0`, where `n - 1` wraps: refused at `0 < n` and by the
/// premises at the wrapped count.
#[test]
fn steps_at_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (e, z) = (rows.bvar(1), rows.sort_zero());
    let e2 = inst1(&mut rows, e, z, 0);
    let fields = [("e", e), ("n", 0), ("z", z), ("e_prime", e2), ("out", e2)];
    rows.row("np-shift-drop-step", &fields);
    reject_on(
        &rows,
        &m,
        "shape mismatch",
        &[Bus::Range12, Bus::NpDrop],
        "drop-step at 0",
    );
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(0, ty);
    let fields = [("n", 0), ("c", 0), ("e", e), ("e_prime", e), ("out", e)];
    rows.row("np-shift-abspre-step", &fields);
    reject_on(
        &rows,
        &m,
        "shape mismatch",
        &[Bus::Range12, Bus::NpAbs1, Bus::NpAbsPre],
        "abspre-step at 0",
    );
}

/// `abspre-step` with a wrong and with a missing `NpAbs1` premise.
#[test]
fn abspre_step_abstraction() {
    let m = Mutations::new();
    // Wrong: `fvar 0` claimed to abstract to itself.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(0, ty);
    let out = abspre(&mut rows, 0, 1, e);
    let fields = [("n", 1), ("c", 0), ("e", e), ("e_prime", e), ("out", out)];
    rows.row("np-shift-abspre-step", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpAbs1",
        Expect::Bus(Bus::NpAbs1),
        "abspre-step at a wrong abstraction",
    );
    // Missing: the honest derivation without its `abs1-hit` row.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(0, ty);
    abspre(&mut rows, 1, 0, e);
    rows.remove("np-shift-abs1-hit", 0);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpAbs1",
        Expect::Bus(Bus::NpAbs1),
        "abspre-step without its abstraction",
    );
}

/// `instl-high` and `instlift-high` at `j < d` (with an empty list, so only the guard fails) and
/// with the output index `j - d - len` instead of `j - len`.
#[test]
fn list_high_guards() {
    let m = Mutations::new();
    for rule in ["np-shift-instl-high", "np-shift-instlift-high"] {
        let mut rows = Rows::new();
        let (e, vs) = (rows.bvar(0), rows.exprs(&[]));
        let fields = [("e", e), ("vs", vs), ("d", 1), ("j", 0), ("out", e)];
        rows.row(rule, &fields);
        rows.reject(
            &m,
            "shape mismatch",
            Expect::Bus(Bus::Range12),
            &format!("{rule} at j < d"),
        );
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let (e, v, out) = (rows.bvar(3), rows.fvar(0, ty), rows.bvar(1));
        let vs = rows.exprs(&[v]);
        let fields = [("e", e), ("vs", vs), ("d", 1), ("j", 3), ("out", out)];
        rows.row(rule, &fields);
        let air = air_of(&m, rule);
        rows.reject(
            &m,
            "shape mismatch",
            Expect::Air(air),
            &format!("{rule} at j - d - len"),
        );
    }
}

/// Add a `go-cons` row of operation 3 at `n1 = 1` over `[xs…]`, mapping `x` to `y`.
fn go_cons_row(
    rows: &mut Rows,
    xs: &[u64],
    j: u64,
    acc: &[u64],
    ys: &[u64],
    (x, y): (u64, u64),
    acc2: &[u64],
) {
    let (xs, ea, la, ys, ea2) = (
        rows.exprs(xs),
        rows.exprs(acc),
        rows.levels(&[]),
        rows.exprs(ys),
        rows.exprs(acc2),
    );
    let fields = [
        ("n1", 1),
        ("n3", j),
        ("ea", ea),
        ("la", la),
        ("xs", xs),
        ("ys", ys),
        ("x", x),
        ("y", y),
        ("ea_prime", ea2),
    ];
    rows.row("np-shift-map-go-cons", &fields);
}

/// `go-cons` with a wrong `ea'`, a wrong `Get(xs, n3, x)`, and the rest read at `n3` instead of
/// `n3 + 1`.
#[test]
fn map_go_cons_fields() {
    let m = Mutations::new();
    // `ea'` is not `acc.push y`.
    let mut rows = Rows::new();
    let (b0, b1) = (rows.bvar(0), rows.bvar(1));
    get(&mut rows, &[b0], 0);
    assert_eq!(lift(&mut rows, b0, 1, 0), b1);
    let ys = map_go(&mut rows, 1, &[], &[b0], 1, &[b0]);
    go_cons_row(&mut rows, &[b0], 0, &[], &ys, (b0, b1), &[b0]);
    let air = air_of(&m, "np-shift-map-go-cons");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "go-cons at a wrong ea'",
    );
    // `x` is not `xs[n3]`.
    let mut rows = Rows::new();
    let (b0, b1, b2) = (rows.bvar(0), rows.bvar(1), rows.bvar(2));
    assert_eq!(lift(&mut rows, b1, 1, 0), b2);
    let ys = map_go(&mut rows, 1, &[], &[b0], 1, &[b2]);
    go_cons_row(&mut rows, &[b0], 0, &[], &ys, (b1, b2), &[b2]);
    rows.reject(
        &m,
        "missing structural premise Get",
        Expect::Bus(Bus::Get),
        "go-cons at a wrong entry",
    );
    // The rest is provided at `n3`, not at `n3 + 1`.
    let mut rows = Rows::new();
    let (b0, b1) = (rows.bvar(0), rows.bvar(1));
    assert_eq!(lift(&mut rows, b0, 1, 0), b1);
    let ys = map_go(&mut rows, 1, &[], &[b0], 0, &[b1]);
    go_cons_row(&mut rows, &[b0], 0, &[], &ys, (b0, b1), &[b1]);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpMap",
        Expect::Bus(Bus::NpMap),
        "go-cons without incrementing n3",
    );
}

/// Further `map` controls: `nil` with `ys ≠ nil`; `inst1` with `v ≠ ea[0]`; `droplift` with a
/// wrong `NpDrop`; `fvtype-other` with `y ≠ x`.
#[test]
fn map_premises() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let a = map_args(&mut rows, 2);
    let base = map_base(&mut rows, &a);
    let b0 = rows.bvar(0);
    let (nil, one) = (rows.exprs(&[]), rows.exprs(&[b0]));
    let fields = [("op", 2), ("xs", nil), ("ys", one)];
    rows.row("np-shift-map-nil", &[&base[..], &fields].concat());
    let air = air_of(&m, "np-shift-map-nil");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "nil with ys ≠ nil");
    let cases: [(u64, &str, &str, Expect); 3] = [
        (
            1,
            "inst1",
            "missing structural premise Get",
            Expect::Bus(Bus::Get),
        ),
        (
            5,
            "droplift",
            "missing structural premise NestedPublic(NpDrop",
            Expect::Bus(Bus::NpDrop),
        ),
        (
            9,
            "fvtype-other",
            "shape mismatch",
            Expect::Air(air_of(&m, "np-shift-map-fvtype-other")),
        ),
    ];
    for (op, rule, reason, expected) in cases {
        let mut rows = Rows::new();
        let a = map_args(&mut rows, op);
        map(&mut rows, &a, &[]);
        let x = map_control_entry(&mut rows, rule);
        let (y, extra) = match rule {
            // `v = fvar 1`, while `ea = [fvar 0]`.
            "inst1" => {
                let ty = rows.sort_zero();
                let v = rows.fvar(1, ty);
                (inst1(&mut rows, x, v, 1), vec![("v", v)])
            }
            // `z = x`, which is not `dropVars 1 x`.
            "droplift" => (lift(&mut rows, x, 2, 0), vec![("z", x)]),
            _ => (rows.sort_zero(), vec![]),
        };
        let base = map_base(&mut rows, &a);
        let arrays = map_cons(&mut rows, x, y, &[], &[]);
        let name = format!("np-shift-map-{rule}");
        rows.row(&name, &[&base[..], &arrays, &extra].concat());
        rows.reject(&m, reason, expected, &name);
    }
}

/// `abs1-keep` with `idx` other than the variable's level, and at a term that is not a free
/// variable.
#[test]
fn abs1_keep_shape() {
    let m = Mutations::new();
    let air = air_of(&m, "np-shift-abs1-keep");
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let e = rows.fvar(3, ty);
    rows.row(
        "np-shift-abs1-keep",
        &[("e", e), ("i", 1), ("k", 0), ("idx", 2)],
    );
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "keep at idx ≠ level",
    );
    let mut rows = Rows::new();
    let e = rows.bvar(3);
    rows.row(
        "np-shift-abs1-keep",
        &[("e", e), ("i", 1), ("k", 0), ("idx", 3)],
    );
    rows.reject(&m, "shape mismatch", Expect::Air(air), "keep at a bvar");
}

/// A row set over a certificate with the inductive slots `Nat` and `Bool`.
fn with_two_inductives() -> (Rows, u64, u64) {
    let cert = emit(INDUCTIVES, &["Nat", "Bool"]);
    let nat = nested::slot_named(&cert, "Nat") as u64;
    let bool_ = nested::slot_named(&cert, "Bool") as u64;
    (Rows::from_certificate(cert), nat, bool_)
}

/// The fields a rule must carry over: the `fvar` level (`linst-fvar`), the constant's slot
/// (`linst-const`), the binder kind (`closet-cons`, `closel-cons`), and the projection's
/// structure and index (every walk's `proj`). Each mutated output is rejected at the row's
/// equations.
#[test]
fn preserved_fields() {
    let m = Mutations::new();
    // `linst-fvar` at another level.
    let mut rows = Rows::new();
    let (zero, u) = (rows.zero(), rows.param(0));
    let (one, ty) = (rows.succ(zero), rows.sort(u));
    let e = rows.fvar(0, ty);
    let ty2 = linst(&mut rows, ty, &[one]);
    let (us, out) = (rows.levels(&[one]), rows.fvar(1, ty2));
    let fields = [
        ("e", e),
        ("us", us),
        ("t", ty),
        ("t_prime", ty2),
        ("out", out),
    ];
    rows.row("np-shift-linst-fvar", &fields);
    let air = air_of(&m, "np-shift-linst-fvar");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "linst-fvar at another level",
    );
    // `linst-const` at another slot.
    let (mut rows, nat, bool_) = with_two_inductives();
    let (zero, u) = (rows.zero(), rows.param(0));
    let one = rows.succ(zero);
    let (ls, ls2, us) = (rows.levels(&[u]), rows.levels(&[one]), rows.levels(&[one]));
    let (e, out) = (rows.cnst(nat, ls), rows.cnst(bool_, ls2));
    rows.assume(Bus::NpLSubstA, &[ls, us, ls2]);
    let fields = [
        ("e", e),
        ("us", us),
        ("ls", ls),
        ("ls_prime", ls2),
        ("out", out),
    ];
    rows.row("np-shift-linst-const", &fields);
    let air = air_of(&m, "np-shift-linst-const");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "linst-const at another slot",
    );
    // `close*-cons` with the other binder.
    for rel in ["closet", "closel"] {
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let body = rows.fvar(0, ty);
        let dom = get(&mut rows, &[ty], 0);
        let inner = close(&mut rows, rel, &[ty], 1, 0, body);
        let abs = range(&mut rows, dom, 0, 0, 0);
        let out = if rel == "closet" {
            rows.lam(abs, inner)
        } else {
            rows.pi(abs, inner)
        };
        let ds = rows.exprs(&[ty]);
        let fields = [
            ("ds", ds),
            ("j", 0),
            ("i", 0),
            ("body", body),
            ("dom", dom),
            ("inner", inner),
            ("abs", abs),
            ("out", out),
        ];
        let rule = format!("np-shift-{rel}-cons");
        rows.row(&rule, &fields);
        let air = air_of(&m, &rule);
        rows.reject(
            &m,
            "shape mismatch",
            Expect::Air(air),
            &format!("{rule} binder"),
        );
    }
    // Every walk's `proj` with another index and with another structure.
    type Walk = fn(&mut Rows, u64) -> u64;
    let walks: [(&str, Walk); 6] = [
        ("inst1", |rows, e| {
            let ty = rows.sort_zero();
            let v = rows.fvar(0, ty);
            inst1(rows, e, v, 0)
        }),
        ("instl", |rows, e| instl_at(rows, e, 0)),
        ("lift", |rows, e| lift(rows, e, 2, 0)),
        ("instlift", |rows, e| instlift_at(rows, e, 0)),
        ("abs1", |rows, e| abs1(rows, e, 0, 0)),
        ("linst", |rows, e| {
            let zero = rows.zero();
            let one = rows.succ(zero);
            linst(rows, e, &[one])
        }),
    ];
    for (rel, walk) in walks {
        let rule = format!("np-shift-{rel}-proj");
        for mutation in ["index", "structure"] {
            let (mut rows, nat, bool_) = with_two_inductives();
            let t = rows.bvar(0);
            let e = rows.proj(nat, 0, t);
            walk(&mut rows, e);
            let Field::Integer(t2) = rows.nth(&rule, 0).fields["t_prime"] else {
                unreachable!("t_prime is an integer field")
            };
            let out = if mutation == "index" {
                rows.proj(nat, 1, t2)
            } else {
                rows.proj(bool_, 0, t2)
            };
            rows.set(&rule, 0, "out", out);
            let air = air_of(&m, &rule);
            rows.reject(
                &m,
                "shape mismatch",
                Expect::Air(air),
                &format!("{rule} at another {mutation}"),
            );
        }
    }
}

/// Add the rows deriving `NpMap(12, hi, 0, j, [acc…], [], [tys…]) = holes`, that is core's
/// `mapIdx.go (fun i ty => .fvar (hi + i) ty) (tys.drop j) acc` (`grpHoles`), and return the
/// entries of `holes`.
fn hole_go(rows: &mut Rows, hi: u64, tys: &[u64], j: u64, acc: &[u64]) -> Vec<u64> {
    let (ea, la, xs) = (rows.exprs(acc), rows.levels(&[]), rows.exprs(tys));
    let base = [("n1", hi), ("n3", j), ("ea", ea), ("la", la), ("xs", xs)];
    if j as usize >= tys.len() {
        rows.row("np-shift-map-hole-go-nil", &base);
        return acc.to_vec();
    }
    let x = get(rows, tys, j as usize);
    let y = rows.fvar(hi + acc.len() as u64, x);
    let acc2 = [acc, &[y]].concat();
    let ys = hole_go(rows, hi, tys, j + 1, &acc2);
    let (ys_id, ea2) = (rows.exprs(&ys), rows.exprs(&acc2));
    let fields = [("ys", ys_id), ("x", x), ("y", y), ("ea_prime", ea2)];
    rows.row("np-shift-map-hole-go-cons", &[&base[..], &fields].concat());
    ys
}

#[test]
fn map_hole_go_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(hole_go(&mut rows, 2, &[], 0, &[]), Vec::<u64>::new());
    rows.accept(&m);
    // Rejected: `go` ends while a type remains at `j`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (xs, nil, la) = (rows.exprs(&[ty]), rows.exprs(&[]), rows.levels(&[]));
    let fields = [("n1", 2), ("n3", 0), ("ea", nil), ("la", la), ("xs", xs)];
    rows.row("np-shift-map-hole-go-nil", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "hole-go-nil before the end",
    );
    // Rejected: the generic `nil` at operation 12.
    let mut rows = Rows::new();
    let a = map_args(&mut rows, 12);
    let base = map_base(&mut rows, &a);
    let nil = rows.exprs(&[]);
    let fields = [("op", 12), ("xs", nil), ("ys", nil)];
    rows.row("np-shift-map-nil", &[&base[..], &fields].concat());
    let air = air_of(&m, "np-shift-map-nil");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "nil at operation 12",
    );
}

#[test]
fn map_hole_go_cons() {
    let m = Mutations::new();
    // Accepted: `grpHoles 2 [(_, Sort 0), (_, Sort u)] = [fvar 2 (Sort 0), fvar 3 (Sort u)]`.
    let mut rows = Rows::new();
    let (ty, u) = (rows.sort_zero(), rows.param(0));
    let ty2 = rows.sort(u);
    let holes = hole_go(&mut rows, 2, &[ty, ty2], 0, &[]);
    assert_eq!(holes, vec![rows.fvar(2, ty), rows.fvar(3, ty2)]);
    rows.accept(&m);
    // Rejected: the second hole at level `hi` instead of `hi + acc.size`.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (h2, h2b) = (rows.fvar(2, ty), rows.fvar(2, ty));
    get(&mut rows, &[ty, ty], 1);
    let ys = hole_go(&mut rows, 2, &[ty, ty], 2, &[h2, h2b]);
    let (xs, ea, la) = (rows.exprs(&[ty, ty]), rows.exprs(&[h2]), rows.levels(&[]));
    let (ys, ea2) = (rows.exprs(&ys), rows.exprs(&[h2, h2b]));
    let fields = [
        ("n1", 2),
        ("n3", 1),
        ("ea", ea),
        ("la", la),
        ("xs", xs),
        ("ys", ys),
        ("x", ty),
        ("y", h2b),
        ("ea_prime", ea2),
    ];
    rows.row("np-shift-map-hole-go-cons", &fields);
    let air = air_of(&m, "np-shift-map-hole-go-cons");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "hole at level hi");
    // Rejected: the rest of the walk is dropped.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    hole_go(&mut rows, 2, &[ty], 0, &[]);
    rows.remove("np-shift-map-hole-go-nil", 0);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpMap",
        Expect::Bus(Bus::NpMap),
        "hole-go-cons without the rest",
    );
}

/// On 48 generated groups of closed types, the circuit derives `NpMap(12, hi, 0, 0, nil, [],
/// tys) = holes` exactly for con-leche's `grpHoles hi grp`, and both checkers accept the
/// derivations.
#[test]
fn hole_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductive();
    let mut seed = 47;
    for case in 0..48 {
        let hi = (case % 3) as u64 + 1;
        let count = (seed >> 26) % 4;
        // The hole's annotation is closed and scoped below its level, as the store requires.
        let grp: Vec<(u64, Cl)> = (0..count)
            .map(|c| loop {
                let ty = term(&mut seed, 2);
                if cl::bvar_b(&ty) == 0 && cl::fvar_b(&ty) <= hi {
                    break (c, ty);
                }
            })
            .collect();
        let expected = vlean_conleche::positivity::grp_holes(hi, &grp);
        let tys: Vec<_> = grp.iter().map(|(_, ty)| store(&mut rows, ty)).collect();
        let holes = hole_go(&mut rows, hi, &tys, 0, &[]);
        let expected: Vec<_> = expected.iter().map(|h| store(&mut rows, h)).collect();
        assert_eq!(holes, expected, "case {case}");
    }
    rows.accept(&m);
}

/// The six identity rules must read the bound of the whole term. At equality the
/// cutoff applies. One index higher, the same row would suppress a substitution.
#[test]
fn shift_skip_bounds() {
    let m = Mutations::new();
    for op in ["inst1", "instl", "lift", "instlift", "abs1", "linst"] {
        let rule = format!("np-shift-{op}-skip");
        for bad in [false, true] {
            let mut rows = Rows::new();
            let z = rows.sort_zero();
            let i = u64::from(bad);
            let e = match op {
                "abs1" => rows.fvar(i, z),
                "linst" => {
                    let p = rows.param(0);
                    let ty = if bad { rows.sort(p) } else { z };
                    rows.fvar(0, ty)
                }
                _ => {
                    let b = rows.bvar(i + 1);
                    rows.pi(z, b)
                }
            };
            let mut fields = vec![("e", e)];
            match op {
                "inst1" => fields.extend([("v", z), ("d", 1)]),
                "instl" | "instlift" => fields.extend([("vs", rows.exprs(&[z])), ("d", 1)]),
                "lift" => fields.extend([("n", 1), ("c", 1)]),
                "abs1" => fields.extend([("i", 1), ("k", 0)]),
                _ => {
                    let zero = rows.zero();
                    fields.push(("us", rows.levels(&[zero])));
                }
            }
            rows.row(&rule, &fields);
            if bad {
                rows.reject(&m, "shift bound", Expect::Bus(Bus::Range12), &rule);
            } else {
                rows.accept(&m);
            }
        }
    }
}
