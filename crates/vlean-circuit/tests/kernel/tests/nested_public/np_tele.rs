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
    "np-tele-open-zero",
    "np-tele-open-step",
    "np-tele-instpis-nil",
    "np-tele-instpis-step",
    "np-tele-pdw-nil",
    "np-tele-pdw-step",
    "np-tele-bvarseq-nil",
    "np-tele-bvarseq-snoc",
    "np-tele-fvarseq-nil",
    "np-tele-fvarseq-snoc",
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
    // Rejected: the `[]` case giving a nonempty list.
    let mut rows = Rows::new();
    let [x, ..] = entries(&mut rows);
    let (nil, p) = (rows.exprs(&[]), rows.exprs(&[x]));
    rows.row("np-tele-take-nil", &[("xs", nil), ("n", 0), ("p", p)]);
    rows.reject(&m, EMPTY, Expect::Air(air), "take nil gives [x]");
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
    // Rejected: the `[]` case giving a nonempty list.
    let mut rows = Rows::new();
    let [x, ..] = entries(&mut rows);
    let (nil, ys) = (rows.exprs(&[]), rows.exprs(&[x]));
    rows.row("np-tele-dropl-nil", &[("xs", nil), ("n", 0), ("ys", ys)]);
    rows.reject(&m, EMPTY, Expect::Air(air), "drop nil gives [x]");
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
    // Rejected: the domains in the wrong order.
    let mut rows = Rows::new();
    let (e, [a, b], _) = two_binders(&mut rows, lams);
    strip(&mut rows, e, 2, lams);
    let ba = concat(&mut rows, &[b], &[a]);
    rows.set(step, 1, "ds", ba);
    rows.reject(
        &m,
        MISSING_CONCAT,
        Expect::Bus(Bus::Concat),
        "strip reorders",
    );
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
    // Rejected: the step on a `λ` with the same domain and body.
    let mut rows = Rows::new();
    let (e, [a, _], _) = two_binders(&mut rows, false);
    piall(&mut rows, e);
    let ExprNode::Pi { body, .. } = rows.expr(e).node else {
        unreachable!()
    };
    let lam = rows.lam(a, body);
    rows.set("np-tele-piall-step", 1, "e", lam);
    let air = air_of(&m, "np-tele-piall-step");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "piall through a lambda",
    );
    // Rejected: a result, or a count, the recursive call does not give.
    for (field, label) in [
        ("res", "piall changes the result"),
        ("k", "piall miscounts"),
    ] {
        let mut rows = Rows::new();
        let (e, [a, _], _) = two_binders(&mut rows, false);
        piall(&mut rows, e);
        let value = if field == "res" { a } else { 2 };
        rows.set("np-tele-piall-step", 1, field, value);
        let bus = Expect::Bus(Bus::NpPiAll);
        rows.reject(&m, "NestedPublic(NpPiAll", bus, label);
    }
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
    // Rejected: `stop` giving a domain.
    let mut rows = Rows::new();
    let e = rows.sort_zero();
    let ds = rows.exprs(&[e]);
    rows.row("np-tele-piall-stop", &[("e", e), ("ds", ds)]);
    rows.reject(&m, EMPTY, Expect::Air(air), "stop gives a domain");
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

/// Store `b.instantiate1 v` and state the `NpInst1` fact by hand (family `shift`); return the
/// ids of `b`, `v` and the result.
pub(super) fn inst1(rows: &mut Rows, b: &Cl, v: &Cl) -> [u64; 3] {
    let out = cl::instantiate1(b, v, 0);
    let ids = [store(rows, b), store(rows, v), store(rows, &out)];
    rows.assume(Bus::NpInst1, &[ids[0], ids[1], 0, ids[2]]);
    ids
}

/// Add the rows deriving `NpOpen(e, n, i)` (`openPisAtFvars`) and return `(fvs, body)`, or
/// `None` where it fails (no fact). Every opened domain must be storable as the annotation of
/// `fvar i` (closed, free variables below `i`).
pub(super) fn open(rows: &mut Rows, e: &Cl, n: u64, i: u64) -> Option<(Vec<u64>, u64)> {
    let id = store(rows, e);
    if n == 0 {
        let fvs = rows.exprs(&[]);
        rows.row("np-tele-open-zero", &[("e", id), ("i", i), ("fvs", fvs)]);
        return Some((vec![], id));
    }
    let Cl::ForallE(dom, b) = e else {
        return None;
    };
    let d = store(rows, dom);
    assert!(
        rows.expr(d).lbr == 0 && rows.expr(d).fvb <= i,
        "unstorable fvar {i}"
    );
    let fv = cl::fvar(i, (**dom).clone());
    let b2 = cl::instantiate1(b, &fv, 0);
    let (rest, body) = open(rows, &b2, n - 1, i + 1)?;
    let [b, fv, b2] = inst1(rows, b, &fv);
    let (head, fvs) = cons(rows, fv, &rest);
    let rest_id = rows.exprs(&rest);
    let fields = [
        ("e", id),
        ("k", n - 1),
        ("i", i),
        ("dom", d),
        ("b", b),
        ("fv", fv),
    ];
    let tail = [
        ("b_prime", b2),
        ("rest", rest_id),
        ("body", body),
        ("fvs", fvs),
    ];
    rows.row("np-tele-open-step", &[&head[..], &fields, &tail].concat());
    Some(([&[fv][..], &rest].concat(), body))
}

/// Add the rows deriving `NpInstPis(xs, e)` (`instPisWith`) and return its result, or `None`
/// where it fails (no fact).
pub(super) fn instpis(rows: &mut Rows, xs: &[Cl], e: &Cl) -> Option<u64> {
    let id = store(rows, e);
    let ids: Vec<_> = xs.iter().map(|x| store(rows, x)).collect();
    let Some((a, tail)) = xs.split_first() else {
        let nil = rows.exprs(&[]);
        rows.row("np-tele-instpis-nil", &[("xs", nil), ("e", id)]);
        return Some(id);
    };
    let Cl::ForallE(_, b) = e else {
        return None;
    };
    let b2 = cl::instantiate1(b, a, 0);
    let out = instpis(rows, tail, &b2)?;
    let [b, a, b2] = inst1(rows, b, a);
    let (head, xs) = cons(rows, a, &ids[1..]);
    let tail = rows.exprs(&ids[1..]);
    let fields = [("xs", xs), ("a", a), ("tail", tail), ("e", id), ("b", b)];
    let images = [("b_prime", b2), ("out", out)];
    rows.row(
        "np-tele-instpis-step",
        &[&head[..], &fields, &images].concat(),
    );
    Some(out)
}

/// Add the rows deriving `NpPiDomsWith(xs, e)` (`targetPiDomsWith`) and return `(ds, rest)`, or
/// `None` where it fails (no fact).
pub(super) fn pdw(rows: &mut Rows, xs: &[Cl], e: &Cl) -> Option<(Vec<u64>, u64)> {
    let id = store(rows, e);
    let ids: Vec<_> = xs.iter().map(|x| store(rows, x)).collect();
    let Some((x, tail)) = xs.split_first() else {
        let nil = rows.exprs(&[]);
        rows.row("np-tele-pdw-nil", &[("xs", nil), ("e", id), ("ds", nil)]);
        return Some((vec![], id));
    };
    let Cl::ForallE(d, b) = e else {
        return None;
    };
    let b2 = cl::instantiate1(b, x, 0);
    let (ws, rest) = pdw(rows, tail, &b2)?;
    let [b, x, b2] = inst1(rows, b, x);
    let d = store(rows, d);
    let (head, xs) = cons(rows, x, &ids[1..]);
    let (dhead, ds) = cons(rows, d, &ws);
    let (tail, ws_id) = (rows.exprs(&ids[1..]), rows.exprs(&ws));
    let fields = [
        ("xs", xs),
        ("x", x),
        ("tail", tail),
        ("e", id),
        ("d", d),
        ("b", b),
    ];
    let images = [("b_prime", b2), ("ws", ws_id), ("rest", rest), ("ds", ds)];
    let row = [&head[..], &[("d_single", dhead[1].1)], &fields, &images].concat();
    rows.row("np-tele-pdw-step", &row);
    Some(([&[d][..], &ws].concat(), rest))
}

/// `∀ (_ : Sort 0) (_ : Sort 1), bvar 1`.
fn opened() -> Cl {
    let one = cl::sort(vlean_conleche::level::succ(ClLevel::Zero));
    cl::pi(cl::sort0(), cl::pi(one, cl::bvar(1)))
}

#[test]
fn open_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    assert_eq!(open(&mut rows, &opened(), 0, 5), Some((vec![], e)));
    rows.accept(&m);
    // Rejected: no binder opened into a nonempty list.
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    let fvs = rows.exprs(&[e]);
    rows.row("np-tele-open-zero", &[("e", e), ("i", 0), ("fvs", fvs)]);
    let air = air_of(&m, "np-tele-open-zero");
    rows.reject(&m, EMPTY, Expect::Air(air), "open 0 gives a variable");
}

/// Reject an `open-step` row at `i = 0` that opens `opened()`'s first binder at the variable
/// `fv` (any index and annotation), every other field and premise consistent with `fv`.
fn open_step_at(m: &Mutations, fv: &Cl, label: &str) {
    let mut rows = Rows::new();
    let Cl::ForallE(dom, b) = opened() else {
        unreachable!()
    };
    let (rest, body) = open(&mut rows, &cl::instantiate1(&b, fv, 0), 1, 1).unwrap();
    let (e, d) = (store(&mut rows, &opened()), store(&mut rows, &dom));
    let [b, fv, b2] = inst1(&mut rows, &b, fv);
    let (head, fvs) = cons(&mut rows, fv, &rest);
    let rest = rows.exprs(&rest);
    let fields = [
        ("e", e),
        ("k", 1),
        ("i", 0),
        ("dom", d),
        ("b", b),
        ("fv", fv),
    ];
    let tail = [
        ("b_prime", b2),
        ("rest", rest),
        ("body", body),
        ("fvs", fvs),
    ];
    rows.row("np-tele-open-step", &[&head[..], &fields, &tail].concat());
    let air = air_of(m, "np-tele-open-step");
    rows.reject(m, "shape mismatch", Expect::Air(air), label);
}

#[test]
fn open_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (s0, s1) = (rows.sort_zero(), rows_one_sort(&mut rows));
    let (x, y) = (rows.fvar(0, s0), rows.fvar(1, s1));
    assert_eq!(open(&mut rows, &opened(), 2, 0), Some((vec![x, y], x)));
    assert_eq!(open(&mut rows, &opened(), 3, 0), None);
    rows.accept(&m);
    // Rejected: the first binder opened at `fvar 7`, or at `fvar 0` annotated `Sort 1` instead of
    // its domain `Sort 0`, by a step at `i = 0`, the rest consistent.
    let Cl::ForallE(dom, _) = opened() else {
        unreachable!()
    };
    let one = cl::sort(vlean_conleche::level::succ(ClLevel::Zero));
    for (fv, label) in [
        (cl::fvar(7, (*dom).clone()), "fvar 7 at 0"),
        (cl::fvar(0, one), "fvar 0 annotated Sort 1"),
    ] {
        open_step_at(&m, &fv, label);
    }
    // Rejected: a body the recursive call does not give.
    let mut rows = Rows::new();
    open(&mut rows, &opened(), 2, 0);
    let one = rows_one_sort(&mut rows);
    rows.set("np-tele-open-step", 1, "body", one);
    rows.reject(
        &m,
        "NestedPublic(NpOpen",
        Expect::Bus(Bus::NpOpen),
        "open changes the body",
    );
    // Rejected: the instantiation is not stated.
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    let (s0, d) = (rows.sort_zero(), rows.sort_zero());
    let ExprNode::Pi { body: b, .. } = rows.expr(e).node else {
        unreachable!()
    };
    let fv = rows.fvar(0, s0);
    open(&mut rows, &cl::sort0(), 0, 1);
    let (head, fvs) = cons(&mut rows, fv, &[]);
    let rest = rows.exprs(&[]);
    let fields = [
        ("e", e),
        ("k", 0),
        ("i", 0),
        ("dom", d),
        ("b", b),
        ("fv", fv),
    ];
    let tail = [("b_prime", s0), ("rest", rest), ("body", s0), ("fvs", fvs)];
    rows.row("np-tele-open-step", &[&head[..], &fields, &tail].concat());
    rows.reject(
        &m,
        "NestedPublic(NpInst1",
        Expect::Bus(Bus::NpInst1),
        "open without inst1",
    );
    // Rejected: the step on a `λ` with the same domain and body.
    let mut rows = Rows::new();
    open(&mut rows, &opened(), 2, 0);
    let Cl::ForallE(dom, body) = opened() else {
        unreachable!()
    };
    let lam = store(&mut rows, &cl::lam((*dom).clone(), (*body).clone()));
    rows.set("np-tele-open-step", 1, "e", lam);
    let air = air_of(&m, "np-tele-open-step");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "open through a lambda",
    );
    // Rejected: the variables in the wrong order.
    let mut rows = Rows::new();
    let (s0, s1) = (rows.sort_zero(), rows_one_sort(&mut rows));
    let (x, y) = (rows.fvar(0, s0), rows.fvar(1, s1));
    open(&mut rows, &opened(), 2, 0);
    let yx = concat(&mut rows, &[y], &[x]);
    rows.set("np-tele-open-step", 1, "fvs", yx);
    rows.reject(
        &m,
        MISSING_CONCAT,
        Expect::Bus(Bus::Concat),
        "open reorders",
    );
}

/// `Sort 1`'s level.
fn rows_one(rows: &mut Rows) -> u64 {
    let zero = rows.zero();
    rows.succ(zero)
}

/// `Sort 1`.
fn rows_one_sort(rows: &mut Rows) -> u64 {
    let one = rows_one(rows);
    rows.sort(one)
}

/// Two closed arguments.
fn args() -> [Cl; 2] {
    [cl::fvar(0, cl::sort0()), cl::sort0()]
}

/// Reject the `step` rows that `build` adds for `args()` with the arguments in the wrong order
/// (the input list's `Concat`), and with no `NpInst1` fact.
fn inst_controls(m: &Mutations, step: &str, build: impl Fn(&mut Rows)) {
    let mut rows = Rows::new();
    build(&mut rows);
    let [x, y] = args().map(|a| store(&mut rows, &a));
    let yx = concat(&mut rows, &[y], &[x]);
    rows.set(step, 1, "xs", yx);
    let label = format!("{step} reorders its arguments");
    rows.reject(m, MISSING_CONCAT, Expect::Bus(Bus::Concat), &label);
    let rows = super::harness::dropping(
        |bus, _| bus == Bus::NpInst1,
        || {
            let mut rows = Rows::new();
            build(&mut rows);
            rows
        },
    );
    let bus = Expect::Bus(Bus::NpInst1);
    let label = format!("{step} without inst1");
    rows.reject(m, "NestedPublic(NpInst1", bus, &label);
}

#[test]
fn instpis_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    assert_eq!(instpis(&mut rows, &[], &opened()), Some(e));
    rows.accept(&m);
    // Rejected: the `[]` case on a nonempty list.
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    let xs = rows.exprs(&[e]);
    rows.row("np-tele-instpis-nil", &[("xs", xs), ("e", e)]);
    let air = air_of(&m, "np-tele-instpis-nil");
    rows.reject(&m, EMPTY, Expect::Air(air), "instpis nil on [e]");
}

#[test]
fn instpis_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let [x, _] = args();
    let x = store(&mut rows, &x);
    assert_eq!(instpis(&mut rows, &args(), &opened()), Some(x));
    assert_eq!(
        instpis(&mut rows, &[args(), args()].concat(), &opened()),
        None
    );
    rows.accept(&m);
    // Rejected: the step on a `λ`.
    let mut rows = Rows::new();
    instpis(&mut rows, &args(), &opened());
    let Cl::ForallE(_, inner) = opened() else {
        unreachable!()
    };
    let lam = store(&mut rows, &cl::lam(cl::sort0(), (*inner).clone()));
    let ExprNode::Lam { body, .. } = rows.expr(lam).node else {
        unreachable!()
    };
    let pi_body = rows.nth("np-tele-instpis-step", 1).fields["b"].clone();
    assert_eq!(pi_body, Field::Integer(body));
    rows.set("np-tele-instpis-step", 1, "e", lam);
    let air = air_of(&m, "np-tele-instpis-step");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "instpis through a lambda",
    );
    // Rejected: a result the recursive call does not give.
    let mut rows = Rows::new();
    instpis(&mut rows, &args(), &opened());
    let s0 = rows.sort_zero();
    rows.set("np-tele-instpis-step", 1, "out", s0);
    let bus = Expect::Bus(Bus::NpInstPis);
    rows.reject(
        &m,
        "NestedPublic(NpInstPis",
        bus,
        "instpis changes the result",
    );
    inst_controls(&m, "np-tele-instpis-step", |rows| {
        instpis(rows, &args(), &opened());
    });
}

#[test]
fn pdw_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    assert_eq!(pdw(&mut rows, &[], &opened()), Some((vec![], e)));
    rows.accept(&m);
    // Rejected: no domain read into a nonempty list.
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    let (nil, ds) = (rows.exprs(&[]), rows.exprs(&[e]));
    rows.row("np-tele-pdw-nil", &[("xs", nil), ("e", e), ("ds", ds)]);
    let air = air_of(&m, "np-tele-pdw-nil");
    rows.reject(&m, EMPTY, Expect::Air(air), "pdw nil gives a domain");
    // Rejected: the `[]` case on a nonempty list.
    let mut rows = Rows::new();
    let e = store(&mut rows, &opened());
    let (nil, xs) = (rows.exprs(&[]), rows.exprs(&[e]));
    rows.row("np-tele-pdw-nil", &[("xs", xs), ("e", e), ("ds", nil)]);
    rows.reject(&m, EMPTY, Expect::Air(air), "pdw nil on [e]");
}

#[test]
fn pdw_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let [x, _] = args();
    let (s0, s1, x) = (
        rows.sort_zero(),
        rows_one_sort(&mut rows),
        store(&mut rows, &x),
    );
    assert_eq!(pdw(&mut rows, &args(), &opened()), Some((vec![s0, s1], x)));
    assert_eq!(pdw(&mut rows, &[args(), args()].concat(), &opened()), None);
    rows.accept(&m);
    // Rejected: the domains in the wrong order.
    let mut rows = Rows::new();
    pdw(&mut rows, &args(), &opened());
    let (s0, s1) = (rows.sort_zero(), rows_one_sort(&mut rows));
    let swapped = concat(&mut rows, &[s1], &[s0]);
    rows.set("np-tele-pdw-step", 1, "ds", swapped);
    rows.reject(&m, MISSING_CONCAT, Expect::Bus(Bus::Concat), "pdw reorders");
    // Rejected: a residual the recursive call does not give.
    let mut rows = Rows::new();
    pdw(&mut rows, &args(), &opened());
    let s0 = rows.sort_zero();
    rows.set("np-tele-pdw-step", 1, "rest", s0);
    let bus = Expect::Bus(Bus::NpPiDomsWith);
    rows.reject(
        &m,
        "NestedPublic(NpPiDomsWith",
        bus,
        "pdw changes the residual",
    );
    let air = air_of(&m, "np-tele-pdw-step");
    // Rejected: the step on a `λ` with the same domain and body.
    let mut rows = Rows::new();
    pdw(&mut rows, &args(), &opened());
    let Cl::ForallE(dom, body) = opened() else {
        unreachable!()
    };
    let lam = store(&mut rows, &cl::lam((*dom).clone(), (*body).clone()));
    rows.set("np-tele-pdw-step", 1, "e", lam);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "pdw through a lambda",
    );
    // Rejected: a domain that is not `e`'s (`Sort 1` for `Sort 0`), the lists consistent with it.
    let mut rows = Rows::new();
    pdw(&mut rows, &args(), &opened());
    let s1 = rows_one_sort(&mut rows);
    let (single, ds) = (rows.exprs(&[s1]), concat(&mut rows, &[s1], &[s1]));
    rows.set("np-tele-pdw-step", 1, "d", s1);
    rows.set("np-tele-pdw-step", 1, "d_single", single);
    rows.set("np-tele-pdw-step", 1, "ds", ds);
    rows.reject(&m, "shape mismatch", Expect::Air(air), "pdw foreign domain");
    inst_controls(&m, "np-tele-pdw-step", |rows| {
        pdw(rows, &args(), &opened());
    });
}

/// A term of depth at most `depth` whose loose bound variables are below `bound`.
pub(super) fn scoped(seed: &mut u64, depth: u32, bound: u64) -> Cl {
    let pick = next(seed) % if depth == 0 { 4 } else { 8 };
    let child = |seed: &mut u64, bound| Rc::new(scoped(seed, depth - 1, bound));
    match pick {
        0 if bound > 0 => cl::bvar(next(seed) % bound),
        0 | 2 => cl::sort0(),
        1 => cl::fvar(next(seed) % 3, cl::sort0()),
        3 => cl::sort(vlean_conleche::level::succ(ClLevel::Param(1))),
        4 => Cl::App(child(seed, bound), child(seed, bound)),
        5 => Cl::Lam(child(seed, bound), child(seed, bound + 1)),
        6 => Cl::ForallE(child(seed, bound), child(seed, bound + 1)),
        _ => Cl::LetE(
            child(seed, bound),
            child(seed, bound),
            child(seed, bound + 1),
        ),
    }
}

/// A closed `∀` telescope of up to `n` binders (each domain scoped by the earlier binders) over
/// a scoped body, sometimes ending early in a `λ`.
pub(super) fn scoped_telescope(seed: &mut u64, n: u64) -> Cl {
    let count = next(seed) % (n + 1);
    let mut doms: Vec<_> = (0..count).map(|j| scoped(seed, 1, j)).collect();
    let mut e = scoped(seed, 2, count);
    if count > 0 && next(seed).is_multiple_of(5) {
        let last = doms.pop().unwrap();
        e = cl::lam(last, e);
    }
    for dom in doms.into_iter().rev() {
        e = cl::pi(dom, e);
    }
    e
}

/// On 40 scoped telescopes, the rows derive exactly con-leche's `openPisAtFvars` (counts up to
/// four, opened at 3), `instPisWith` and `targetPiDomsWith` (up to four closed arguments), with no
/// fact where they fail, and both checkers accept.
#[test]
fn open_instpis_pdw_agree_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 5;
    let pool = [
        cl::fvar(0, cl::sort0()),
        cl::sort0(),
        cl::fvar(2, cl::sort0()),
        cl::sort(vlean_conleche::level::succ(ClLevel::Zero)),
    ];
    let (mut some, mut none) = (0, 0);
    let mut count = |ok: bool| if ok { some += 1 } else { none += 1 };
    for case in 0..40 {
        let t = scoped_telescope(&mut seed, 4);
        for n in 0..=4 {
            let expected = cl::open_pis_at_fvars(n, &t, 3).map(|(fvs, body)| {
                let fvs: Vec<_> = fvs.iter().map(|x| store(&mut rows, x)).collect();
                (fvs, store(&mut rows, &body))
            });
            count(expected.is_some());
            assert_eq!(
                open(&mut rows, &t, n, 3),
                expected,
                "open case {case} n {n}"
            );
            let xs = &pool[..n as usize];
            let expected = cl::inst_pis_with(xs, &t).map(|out| store(&mut rows, &out));
            count(expected.is_some());
            assert_eq!(
                instpis(&mut rows, xs, &t),
                expected,
                "instpis case {case} n {n}"
            );
            let expected = cl::target_pi_doms_with(xs, &t).map(|ds| {
                let ds: Vec<_> = ds.iter().map(|d| store(&mut rows, d)).collect();
                let rest = cl::inst_pis_with(xs, &t).unwrap();
                (ds, store(&mut rows, &rest))
            });
            count(expected.is_some());
            assert_eq!(pdw(&mut rows, xs, &t), expected, "pdw case {case} n {n}");
        }
    }
    assert!(some > 100 && none > 100, "{some} some, {none} none");
    rows.accept(&m);
}

/// Add the rows deriving `NpBvarSeq(xs, top)` for `xs = [bvar(top-1), …, bvar(top-n)]` and
/// return `xs`.
pub(super) fn bvarseq(rows: &mut Rows, top: u64, n: u64) -> u64 {
    let nil = rows.exprs(&[]);
    rows.row("np-tele-bvarseq-nil", &[("xs", nil), ("top", top)]);
    let mut entries = Vec::new();
    for k in 0..n {
        let p = rows.exprs(&entries);
        let x = rows.bvar(top - 1 - k);
        entries.push(x);
        let xs = rows.exprs(&entries);
        rows.row(
            "np-tele-bvarseq-snoc",
            &[("xs", xs), ("p", p), ("x", x), ("top", top)],
        );
    }
    rows.exprs(&entries)
}

/// Add the rows deriving `NpFvarSeq(xs, base)` for `xs = [fvar(base, sort zero), …,
/// fvar(base+n-1, sort zero)]` and return `xs`.
pub(super) fn fvarseq(rows: &mut Rows, base: u64, n: u64) -> u64 {
    let nil = rows.exprs(&[]);
    rows.row("np-tele-fvarseq-nil", &[("xs", nil), ("base", base)]);
    let (l, s) = (rows.zero(), rows.sort_zero());
    let mut entries = Vec::new();
    for k in 0..n {
        let p = rows.exprs(&entries);
        let x = rows.fvar(base + k, s);
        entries.push(x);
        let xs = rows.exprs(&entries);
        let fields = [
            ("xs", xs),
            ("p", p),
            ("x", x),
            ("base", base),
            ("s", s),
            ("l", l),
        ];
        rows.row("np-tele-fvarseq-snoc", &fields);
    }
    rows.exprs(&entries)
}

fn seq_nil_control(fvars: bool) {
    let m = Mutations::new();
    let (rule, count) = if fvars {
        ("np-tele-fvarseq-nil", "base")
    } else {
        ("np-tele-bvarseq-nil", "top")
    };
    let mut rows = Rows::new();
    let nil = rows.exprs(&[]);
    let xs = if fvars {
        fvarseq(&mut rows, 2, 0)
    } else {
        bvarseq(&mut rows, 2, 0)
    };
    assert_eq!(xs, nil);
    rows.accept(&m);
    // Rejected: the `[]` case on a nonempty list.
    let mut rows = Rows::new();
    let x = rows.bvar(1);
    let xs = rows.exprs(&[x]);
    rows.row(rule, &[("xs", xs), (count, 2)]);
    rows.reject(&m, EMPTY, Expect::Air(air_of(&m, rule)), "seq nil on [x]");
}

#[test]
fn bvarseq_nil() {
    seq_nil_control(false);
}

#[test]
fn fvarseq_nil() {
    seq_nil_control(true);
}

#[test]
fn bvarseq_snoc() {
    let m = Mutations::new();
    let rule = "np-tele-bvarseq-snoc";
    let mut rows = Rows::new();
    let entries = [rows.bvar(4), rows.bvar(3), rows.bvar(2)];
    assert_eq!(bvarseq(&mut rows, 5, 3), rows.exprs(&entries));
    rows.accept(&m);
    // Rejected: the second entry repeats the first.
    let mut rows = Rows::new();
    bvarseq(&mut rows, 5, 2);
    let x = rows.bvar(4);
    let xs = rows.exprs(&[x, x]);
    rows.set(rule, 1, "x", x);
    rows.set(rule, 1, "xs", xs);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, rule)),
        "bvar 4 twice",
    );
    // Rejected: the prefix's sequence is at another top.
    let mut rows = Rows::new();
    bvarseq(&mut rows, 5, 0);
    let (x, nil) = (rows.bvar(2), rows.exprs(&[]));
    let xs = rows.exprs(&[x]);
    rows.row(rule, &[("xs", xs), ("p", nil), ("x", x), ("top", 3)]);
    let bus = Expect::Bus(Bus::NpBvarSeq);
    rows.reject(&m, "NestedPublic(NpBvarSeq", bus, "prefix at top 5");
    // Rejected: `[bvar 0]` at `top = 0`, so `|xs| > top`. The entry index `top - |xs|` is then no
    // natural, so the circuit fails both the range check of `|xs| ≤ top` (`Range12`) and the
    // entry's index equation (the rule's AIR); the harness's `reject` expects one, so both are
    // asserted here.
    let mut rows = Rows::new();
    bvarseq(&mut rows, 0, 0);
    let (x, nil) = (rows.bvar(0), rows.exprs(&[]));
    let xs = rows.exprs(&[x]);
    rows.row(rule, &[("xs", xs), ("p", nil), ("x", x), ("top", 0)]);
    let error = vlean_refcheck::check(rows.certificate())
        .expect_err("|xs| > top")
        .to_string();
    assert!(error.contains("shape mismatch"), "{error}");
    let traces = rows.traces(&m);
    let airs = std::collections::BTreeSet::from([air_of(&m, rule).to_string()]);
    assert_eq!(m.failing_airs(&traces), airs, "|xs| > top: AIR equations");
    let buses: std::collections::BTreeSet<u16> = super::harness::unbalanced_messages(&m, &traces)
        .into_iter()
        .map(|(bus, _)| bus)
        .collect();
    assert_eq!(buses, [Bus::Range12.index()].into(), "|xs| > top: buses");
}

#[test]
fn fvarseq_snoc() {
    let m = Mutations::new();
    let rule = "np-tele-fvarseq-snoc";
    let mut rows = Rows::new();
    let s = rows.sort_zero();
    let entries = [rows.fvar(2, s), rows.fvar(3, s)];
    assert_eq!(fvarseq(&mut rows, 2, 2), rows.exprs(&entries));
    rows.accept(&m);
    let air = air_of(&m, rule);
    // Rejected: the entry is annotated `Sort 1`.
    let mut rows = Rows::new();
    fvarseq(&mut rows, 2, 1);
    let (one, nil) = (rows_one(&mut rows), rows.exprs(&[]));
    let s1 = rows.sort(one);
    let x = rows.fvar(2, s1);
    let xs = rows.exprs(&[x]);
    let fields = [
        ("xs", xs),
        ("p", nil),
        ("x", x),
        ("base", 2),
        ("s", s1),
        ("l", one),
    ];
    rows.row(rule, &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "fvar annotated Sort 1",
    );
    // Rejected: the entries skip an index.
    let mut rows = Rows::new();
    fvarseq(&mut rows, 2, 1);
    let (l, s) = (rows.zero(), rows.sort_zero());
    let (x, y) = (rows.fvar(2, s), rows.fvar(4, s));
    let (p, xs) = (rows.exprs(&[x]), rows.exprs(&[x, y]));
    let fields = [
        ("xs", xs),
        ("p", p),
        ("x", y),
        ("base", 2),
        ("s", s),
        ("l", l),
    ];
    rows.row(rule, &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "fvar 4 after fvar 2",
    );
    // Rejected: `[fvar 2, fvar 2]` at base 1, whose prefix is a sequence at base 2 only.
    let mut rows = Rows::new();
    fvarseq(&mut rows, 2, 1);
    let (l, s) = (rows.zero(), rows.sort_zero());
    let x = rows.fvar(2, s);
    let (p, xs) = (rows.exprs(&[x]), rows.exprs(&[x, x]));
    let fields = [
        ("xs", xs),
        ("p", p),
        ("x", x),
        ("base", 1),
        ("s", s),
        ("l", l),
    ];
    rows.row(rule, &fields);
    let bus = Expect::Bus(Bus::NpFvarSeq);
    rows.reject(&m, "NestedPublic(NpFvarSeq", bus, "prefix at base 2");
}

/// For lengths up to five, `NpFvarSeq(xs, 0)` derives con-leche's `nestPhs` (and the shifted
/// sequences at bases 1 and 3), `NpBvarSeq(xs, o + nP)` derives `structPsAt o nP`
/// (`Kernel/Inductives/StructParts.lean:40`, `p_k = bvar (o + nP - 1 - k)`), and both checkers
/// accept.
#[test]
fn seqs_agree_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    for n in 0..=5 {
        let phs: Vec<_> = vlean_conleche::positivity::nest_phs(n)
            .iter()
            .map(|x| store(&mut rows, x))
            .collect();
        assert_eq!(fvarseq(&mut rows, 0, n), rows.exprs(&phs), "nestPhs {n}");
        for base in [1, 3] {
            let xs: Vec<_> = (0..n)
                .map(|i| store(&mut rows, &cl::fvar(base + i, cl::sort0())))
                .collect();
            assert_eq!(fvarseq(&mut rows, base, n), rows.exprs(&xs), "base {base}");
        }
        for o in 0..3 {
            let ps: Vec<_> = (0..n)
                .map(|k| store(&mut rows, &cl::bvar(o + n - 1 - k)))
                .collect();
            assert_eq!(
                bvarseq(&mut rows, o + n, n),
                rows.exprs(&ps),
                "structPsAt {o} {n}"
            );
        }
    }
    rows.accept(&m);
}
