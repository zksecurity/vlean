//! Controls of the `tele` rules (`docs/nested-public/tele.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! the function it ports.
use std::rc::Rc;

use vlean_circuit::air::Bus;
use vlean_conleche::expr::{self as cl, Expr as Cl};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/tele.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-tele-take-zero",
    "np-tele-take-nil",
    "np-tele-take-cons",
    "np-tele-dropl-zero",
    "np-tele-dropl-nil",
    "np-tele-dropl-cons",
    "np-tele-strip-zero",
    "np-tele-strip-step",
    "np-tele-stripl-zero",
    "np-tele-stripl-step",
    "np-tele-piall-step",
    "np-tele-piall-stop",
];

/// Add the rows deriving `Concat(a, b)` and return the array `a ++ b`.
pub(super) fn concat(rows: &mut Rows, a: &[u64], b: &[u64]) -> u64 {
    let (ia, ib) = (rows.exprs(a), rows.exprs(b));
    let Some((&x, p)) = b.split_last() else {
        rows.row("concat-nil", &[("a", ia), ("b", ib)]);
        return ia;
    };
    let q = concat(rows, a, p);
    let (p, out) = (rows.exprs(p), rows.exprs(&[a, b].concat()));
    let fields = [
        ("a", ia),
        ("b", ib),
        ("out", out),
        ("p", p),
        ("q", q),
        ("x", x),
    ];
    rows.row("concat-snoc", &fields);
    out
}

/// The fields `nil` and `single` of a row reading `x :: tail` (with the `Concat` rows), and the
/// array `x :: tail`.
pub(super) fn cons(rows: &mut Rows, x: u64, tail: &[u64]) -> ([(&'static str, u64); 2], u64) {
    let (nil, single) = (rows.exprs(&[]), rows.exprs(&[x]));
    let out = concat(rows, &[x], tail);
    ([("nil", nil), ("single", single)], out)
}

/// Add the rows deriving `NpTake(xs, m) = p` (`List.take`) and return `p`.
pub(super) fn take(rows: &mut Rows, xs: &[u64], m: u64) -> u64 {
    let id = rows.exprs(xs);
    if m == 0 {
        let p = rows.exprs(&[]);
        rows.row("np-tele-take-zero", &[("xs", id), ("p", p)]);
        return p;
    }
    let Some((&a, tail)) = xs.split_first() else {
        rows.row("np-tele-take-nil", &[("xs", id), ("n", m - 1), ("p", id)]);
        return id;
    };
    let q = take(rows, tail, m - 1);
    let (head, _) = cons(rows, a, tail);
    let kept = &tail[..tail.len().min(m as usize - 1)];
    let (_, p) = cons(rows, a, kept);
    let fields = [
        ("xs", id),
        ("n", m - 1),
        ("a", a),
        ("tail", rows.exprs(tail)),
        ("q", q),
        ("p", p),
    ];
    rows.row("np-tele-take-cons", &[&head[..], &fields].concat());
    p
}

/// Add the rows deriving `NpDropL(xs, m) = ys` (`List.drop`) and return `ys`.
pub(super) fn drop(rows: &mut Rows, xs: &[u64], m: u64) -> u64 {
    let id = rows.exprs(xs);
    if m == 0 {
        rows.row("np-tele-dropl-zero", &[("xs", id)]);
        return id;
    }
    let Some((&a, tail)) = xs.split_first() else {
        rows.row("np-tele-dropl-nil", &[("xs", id), ("n", m - 1), ("ys", id)]);
        return id;
    };
    let ys = drop(rows, tail, m - 1);
    let (head, _) = cons(rows, a, tail);
    let fields = [
        ("xs", id),
        ("n", m - 1),
        ("a", a),
        ("tail", rows.exprs(tail)),
        ("ys", ys),
    ];
    rows.row("np-tele-dropl-cons", &[&head[..], &fields].concat());
    ys
}

/// Three distinct entries.
fn entries(rows: &mut Rows) -> [u64; 3] {
    [rows.bvar(0), rows.bvar(1), rows.bvar(2)]
}

const MISSING_CONCAT: &str = "missing structural premise Concat";
const EMPTY: &str = "expects an empty array";

#[test]
fn take_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let xs = entries(&mut rows);
    assert_eq!(take(&mut rows, &xs, 0), rows.exprs(&[]));
    rows.accept(&m);
    // Rejected: `take 0 xs` claimed to be `xs`.
    let mut rows = Rows::new();
    let xs = entries(&mut rows);
    let xs = rows.exprs(&xs);
    rows.row("np-tele-take-zero", &[("xs", xs), ("p", xs)]);
    let air = air_of(&m, "np-tele-take-zero");
    rows.reject(&m, EMPTY, Expect::Air(air), "take 0 keeps xs");
}

#[test]
fn take_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(take(&mut rows, &[], 3), rows.exprs(&[]));
    rows.accept(&m);
    // Rejected: the `[]` case on a nonempty list.
    let mut rows = Rows::new();
    let [x, ..] = entries(&mut rows);
    let (xs, nil) = (rows.exprs(&[x]), rows.exprs(&[]));
    rows.row("np-tele-take-nil", &[("xs", xs), ("n", 0), ("p", nil)]);
    let air = air_of(&m, "np-tele-take-nil");
    rows.reject(&m, EMPTY, Expect::Air(air), "take nil on [x]");
}

#[test]
fn take_cons() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    assert_eq!(take(&mut rows, &[x, y, z], 2), rows.exprs(&[x, y]));
    assert_eq!(take(&mut rows, &[x, y], 5), rows.exprs(&[x, y]));
    rows.accept(&m);
    // Rejected: the result keeps an entry the recursive call dropped.
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    take(&mut rows, &[x, y, z], 2);
    let xyz = rows.exprs(&[x, y, z]);
    rows.set("np-tele-take-cons", 1, "p", xyz);
    rows.reject(
        &m,
        MISSING_CONCAT,
        Expect::Bus(Bus::Concat),
        "take 2 keeps z",
    );
    // Rejected: the recursive call at the wrong count.
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    take(&mut rows, &[x, y, z], 2);
    take(&mut rows, &[y, z], 2);
    let yz = rows.exprs(&[y, z]);
    let (head, xyz) = cons(&mut rows, x, &[y, z]);
    let (_, p) = cons(&mut rows, x, &[y, z]);
    let fields = [
        ("xs", xyz),
        ("n", 0),
        ("a", x),
        ("tail", yz),
        ("q", yz),
        ("p", p),
    ];
    rows.row("np-tele-take-cons", &[&head[..], &fields].concat());
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpTake",
        Expect::Bus(Bus::NpTake),
        "take 1 reads take 0 tail at 2",
    );
}

#[test]
fn drop_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let xs = entries(&mut rows);
    assert_eq!(drop(&mut rows, &xs, 0), rows.exprs(&xs));
    rows.accept(&m);
    // Rejected: a `cons` step reads `drop 0 [y, z] = []`, which `zero` does not give.
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    let yz = drop(&mut rows, &[y, z], 0);
    let nil = rows.exprs(&[]);
    let (head, xyz) = cons(&mut rows, x, &[y, z]);
    let fields = [("xs", xyz), ("n", 0), ("a", x), ("tail", yz), ("ys", nil)];
    rows.row("np-tele-dropl-cons", &[&head[..], &fields].concat());
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpDropL",
        Expect::Bus(Bus::NpDropL),
        "drop 0 empties",
    );
}

#[test]
fn drop_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(drop(&mut rows, &[], 2), rows.exprs(&[]));
    rows.accept(&m);
    // Rejected: the `[]` case on a nonempty list.
    let mut rows = Rows::new();
    let [x, ..] = entries(&mut rows);
    let (xs, nil) = (rows.exprs(&[x]), rows.exprs(&[]));
    rows.row("np-tele-dropl-nil", &[("xs", xs), ("n", 0), ("ys", nil)]);
    let air = air_of(&m, "np-tele-dropl-nil");
    rows.reject(&m, EMPTY, Expect::Air(air), "drop nil on [x]");
}

#[test]
fn drop_cons() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    assert_eq!(drop(&mut rows, &[x, y, z], 2), rows.exprs(&[z]));
    assert_eq!(drop(&mut rows, &[x], 4), rows.exprs(&[]));
    rows.accept(&m);
    // Rejected: the head read is not the list's head.
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    drop(&mut rows, &[x, y, z], 1);
    let single = rows.exprs(&[z]);
    rows.set("np-tele-dropl-cons", 0, "a", z);
    rows.set("np-tele-dropl-cons", 0, "single", single);
    rows.reject(
        &m,
        MISSING_CONCAT,
        Expect::Bus(Bus::Concat),
        "drop reads z :: [y, z]",
    );
    // Rejected: the result is not the recursive call's.
    let mut rows = Rows::new();
    let [x, y, z] = entries(&mut rows);
    drop(&mut rows, &[x, y, z], 1);
    let z1 = rows.exprs(&[z]);
    rows.set("np-tele-dropl-cons", 0, "ys", z1);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpDropL",
        Expect::Bus(Bus::NpDropL),
        "drop 1 drops two",
    );
}

/// On every list of up to four entries and every count up to five, the rows derive exactly
/// Rust's `take` and `skip` (Lean's `List.take` and `List.drop`), and both checkers accept.
#[test]
fn take_and_drop_agree_with_lists() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let pool = [rows.bvar(0), rows.bvar(1), rows.bvar(2), rows.bvar(3)];
    for len in 0..=4 {
        let xs = &pool[..len];
        for count in 0..=5 {
            let taken: Vec<_> = xs.iter().copied().take(count).collect();
            let dropped: Vec<_> = xs.iter().copied().skip(count).collect();
            assert_eq!(take(&mut rows, xs, count as u64), rows.exprs(&taken));
            assert_eq!(drop(&mut rows, xs, count as u64), rows.exprs(&dropped));
        }
    }
    rows.accept(&m);
}

/// Add the rows deriving `NpStrip(e, k)` (`NpStripL` when `lams`) and return `(ds, body)`, or
/// `None` where `stripPis`/`stripLams` fails (no fact).
pub(super) fn strip(rows: &mut Rows, e: u64, k: u64, lams: bool) -> Option<(Vec<u64>, u64)> {
    let family = if lams { "stripl" } else { "strip" };
    if k == 0 {
        let ds = rows.exprs(&[]);
        rows.row(&format!("np-tele-{family}-zero"), &[("e", e), ("ds", ds)]);
        return Some((vec![], e));
    }
    let (ty, b) = match rows.expr(e).node {
        ExprNode::Lam { domain, body } if lams => (domain, body),
        ExprNode::Pi { domain, body } if !lams => (domain, body),
        _ => return None,
    };
    let (bs, body) = strip(rows, b, k - 1, lams)?;
    let (head, ds) = cons(rows, ty, &bs);
    let bs_id = rows.exprs(&bs);
    let fields = [("e", e), ("k", k - 1), ("ty", ty), ("b", b), ("bs", bs_id)];
    let tail = [("body", body), ("ds", ds)];
    rows.row(
        &format!("np-tele-{family}-step"),
        &[&head[..], &fields, &tail].concat(),
    );
    Some(([&[ty][..], &bs].concat(), body))
}

/// Add the rows deriving `NpPiAll(e)` (`Expr.piBinders`) and return `(ds, res)`.
pub(super) fn piall(rows: &mut Rows, e: u64) -> (Vec<u64>, u64) {
    let ExprNode::Pi { domain, body } = rows.expr(e).node else {
        let ds = rows.exprs(&[]);
        rows.row("np-tele-piall-stop", &[("e", e), ("ds", ds)]);
        return (vec![], e);
    };
    let (bs, res) = piall(rows, body);
    let (head, ds) = cons(rows, domain, &bs);
    let bs_id = rows.exprs(&bs);
    let k = bs.len() as u64;
    let fields = [
        ("e", e),
        ("ty", domain),
        ("b", body),
        ("k", k),
        ("bs", bs_id),
    ];
    let tail = [("res", res), ("ds", ds)];
    rows.row("np-tele-piall-step", &[&head[..], &fields, &tail].concat());
    ([&[domain][..], &bs].concat(), res)
}

/// `∀ (_ : Sort 0) (_ : bvar 0), Sort 1`, or the same with `λ` when `lams`, with its two domains
/// and its body.
fn two_binders(rows: &mut Rows, lams: bool) -> (u64, [u64; 2], u64) {
    let (a, b) = (rows.sort_zero(), rows.bvar(0));
    let zero = rows.zero();
    let one = rows.succ(zero);
    let body = rows.sort(one);
    let bind = |rows: &mut Rows, t, b| if lams { rows.lam(t, b) } else { rows.pi(t, b) };
    let inner = bind(rows, b, body);
    (bind(rows, a, inner), [a, b], body)
}

fn strip_zero_control(lams: bool) {
    let m = Mutations::new();
    let zero = if lams {
        "np-tele-stripl-zero"
    } else {
        "np-tele-strip-zero"
    };
    let mut rows = Rows::new();
    let (e, _, _) = two_binders(&mut rows, lams);
    assert_eq!(strip(&mut rows, e, 0, lams), Some((vec![], e)));
    rows.accept(&m);
    // Rejected: zero binders stripped into a nonempty list.
    let mut rows = Rows::new();
    let (e, [a, _], _) = two_binders(&mut rows, lams);
    let ds = rows.exprs(&[a]);
    rows.row(zero, &[("e", e), ("ds", ds)]);
    rows.reject(
        &m,
        EMPTY,
        Expect::Air(air_of(&m, zero)),
        "strip 0 keeps a binder",
    );
}

fn strip_step_control(lams: bool) {
    let m = Mutations::new();
    let step = if lams {
        "np-tele-stripl-step"
    } else {
        "np-tele-strip-step"
    };
    let mut rows = Rows::new();
    let (e, ds, body) = two_binders(&mut rows, lams);
    assert_eq!(strip(&mut rows, e, 2, lams), Some((ds.to_vec(), body)));
    assert_eq!(strip(&mut rows, e, 3, lams), None);
    rows.accept(&m);
    // Rejected: the binder of the other kind.
    let mut rows = Rows::new();
    let (e, _, _) = two_binders(&mut rows, !lams);
    let (other, _, _) = two_binders(&mut rows, lams);
    strip(&mut rows, other, 2, lams);
    rows.set(step, 1, "e", e);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, step)),
        "strip the other binder",
    );
    // Rejected: a body the recursive call does not give.
    let mut rows = Rows::new();
    let (e, ds, _) = two_binders(&mut rows, lams);
    strip(&mut rows, e, 2, lams);
    rows.set(step, 1, "body", ds[0]);
    let missing = if lams { "NpStripL" } else { "NpStrip(" };
    let bus = if lams { Bus::NpStripL } else { Bus::NpStrip };
    rows.reject(&m, missing, Expect::Bus(bus), "strip changes the body");
}

#[test]
fn strip_zero() {
    strip_zero_control(false);
}

#[test]
fn strip_step() {
    strip_step_control(false);
}

#[test]
fn stripl_zero() {
    strip_zero_control(true);
}

#[test]
fn stripl_step() {
    strip_step_control(true);
}

#[test]
fn piall_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (e, ds, body) = two_binders(&mut rows, false);
    assert_eq!(piall(&mut rows, e), (ds.to_vec(), body));
    rows.accept(&m);
    // Rejected: the domains in the wrong order.
    let mut rows = Rows::new();
    let (e, [a, b], _) = two_binders(&mut rows, false);
    piall(&mut rows, e);
    let ba = concat(&mut rows, &[b], &[a]);
    rows.set("np-tele-piall-step", 1, "ds", ba);
    rows.reject(
        &m,
        MISSING_CONCAT,
        Expect::Bus(Bus::Concat),
        "piall reorders",
    );
}

#[test]
fn piall_stop() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = rows.sort_zero();
    assert_eq!(piall(&mut rows, e), (vec![], e));
    rows.accept(&m);
    // Rejected: `stop` on a `∀`.
    let mut rows = Rows::new();
    let (e, _, _) = two_binders(&mut rows, false);
    let ds = rows.exprs(&[]);
    rows.row("np-tele-piall-stop", &[("e", e), ("ds", ds)]);
    let air = air_of(&m, "np-tele-piall-stop");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "stop on a pi");
}

/// Store a con-leche term (no constants, projections or literals) in `rows`.
pub(super) fn store(rows: &mut Rows, e: &Cl) -> u64 {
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

/// The next value of a linear congruential generator.
pub(super) fn next(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *seed >> 33
}

/// A small term of depth at most `depth`.
pub(super) fn term(seed: &mut u64, depth: u32) -> Cl {
    let pick = next(seed) % if depth == 0 { 4 } else { 8 };
    let child = |seed: &mut u64| Rc::new(term(seed, depth - 1));
    match pick {
        0 => cl::bvar(next(seed) % 4),
        1 => cl::fvar(next(seed) % 3, cl::sort0()),
        2 => cl::sort0(),
        3 => cl::sort(vlean_conleche::level::succ(ClLevel::Param(1))),
        4 => Cl::App(child(seed), child(seed)),
        5 => Cl::Lam(child(seed), child(seed)),
        6 => Cl::ForallE(child(seed), child(seed)),
        _ => Cl::LetE(child(seed), child(seed), child(seed)),
    }
}

/// A telescope: up to `n` leading binders (`∀` or `λ`, mostly `∀`) over a small term.
pub(super) fn telescope(seed: &mut u64, n: u32) -> Cl {
    let mut e = term(seed, 2);
    for _ in 0..next(seed) % u64::from(n + 1) {
        let ty = Rc::new(term(seed, 1));
        e = if next(seed).is_multiple_of(4) {
            Cl::Lam(ty, Rc::new(e))
        } else {
            Cl::ForallE(ty, Rc::new(e))
        };
    }
    e
}

/// On 40 telescopes and counts up to four, the rows derive exactly con-leche's `stripPis`,
/// `stripLams` and `piBinders` (no fact where they fail), and both checkers accept.
#[test]
fn strip_and_piall_agree_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 11;
    let (mut some, mut none) = (0, 0);
    for case in 0..40 {
        let t = telescope(&mut seed, 4);
        let e = store(&mut rows, &t);
        for k in 0..=4 {
            for lams in [false, true] {
                let expected = if lams {
                    cl::strip_lams(k, &t)
                } else {
                    cl::strip_pis(k, &t)
                };
                let expected = expected.map(|(ds, body)| {
                    let ds: Vec<_> = ds.iter().map(|d| store(&mut rows, d)).collect();
                    (ds, store(&mut rows, &body))
                });
                if expected.is_some() {
                    some += 1;
                } else {
                    none += 1;
                }
                assert_eq!(strip(&mut rows, e, k, lams), expected, "case {case} k {k}");
            }
        }
        let (ds, res) = cl::pi_binders(&t);
        let ds: Vec<_> = ds.iter().map(|d| store(&mut rows, d)).collect();
        let res = store(&mut rows, &res);
        assert_eq!(piall(&mut rows, e), (ds, res), "case {case}");
    }
    assert!(some > 40 && none > 40, "{some} some, {none} none");
    rows.accept(&m);
}
