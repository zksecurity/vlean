//! Controls of the `tele` rules (`docs/nested-public/tele.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! the function it ports.
use vlean_circuit::air::Bus;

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

/// The fields `nil`, `single`, `a` of a row reading `x :: tail` (with the `Concat` rows), and
/// the array `x :: tail`.
pub(super) fn cons(rows: &mut Rows, x: u64, tail: &[u64]) -> ([(&'static str, u64); 3], u64) {
    let (nil, single) = (rows.exprs(&[]), rows.exprs(&[x]));
    let out = concat(rows, &[x], tail);
    ([("nil", nil), ("single", single), ("a", x)], out)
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
    let fields = [("xs", xyz), ("n", 0), ("tail", yz), ("q", yz), ("p", p)];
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
    let fields = [("xs", xyz), ("n", 0), ("tail", yz), ("ys", nil)];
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
