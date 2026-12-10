//! Controls of the `shift` rules (`docs/nested-public/shift.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.
use std::rc::Rc;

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

/// Store a con-leche term (no constants, projections or literals) in `rows`.
fn store(rows: &mut Rows, e: &Cl) -> u64 {
    fn level(rows: &mut Rows, l: &ClLevel) -> u64 {
        match l {
            ClLevel::Zero => rows.zero(),
            ClLevel::Succ(l) => {
                let l = level(rows, l);
                rows.succ(l)
            }
            ClLevel::Param(i) => rows.param(*i),
            _ => unreachable!("only zero, succ and param are generated"),
        }
    }
    match e {
        Cl::BVar(i) => rows.bvar(*i),
        Cl::FVar(i, ty) => {
            let ty = store(rows, ty);
            rows.fvar(*i, ty)
        }
        Cl::Sort(l) => {
            let l = level(rows, l);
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
