//! Controls of the `classes` rules (`docs/nested-public/classes.md`): per rule, an accepted control
//! and a rejected control built with `super::harness::Rows`, and a comparison of each relation
//! with its `vlean-conleche` mirror.

use vlean_circuit::air::Bus;
use vlean_conleche::classes as cl;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/classes.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-classes-findn-miss-end",
    "np-classes-findn-hit",
    "np-classes-findn-step",
];

/// A pseudo-random number below `n` (a linear congruential generator).
pub(super) fn pick(seed: &mut u64, n: u64) -> u64 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*seed >> 33) % n
}

/// Add the `get-last`/`get-prev` rows deriving `Get(entries, i)` and return the array.
pub(super) fn get(rows: &mut Rows, entries: &[u64], i: usize) -> u64 {
    let a = rows.exprs(entries);
    let (init, last) = entries.split_at(entries.len() - 1);
    let p = rows.exprs(init);
    if i + 1 == entries.len() {
        rows.row(
            "get-last",
            &[("a", a), ("p", p), ("e", last[0]), ("i", i as u64)],
        );
    } else {
        get(rows, init, i);
        let fields = [
            ("a", a),
            ("p", p),
            ("e", entries[i]),
            ("tail", last[0]),
            ("i", i as u64),
        ];
        rows.row("get-prev", &fields);
    }
    a
}

/// The bvar-coded list `[bvar n0, …]`.
pub(super) fn coded(rows: &mut Rows, ns: &[u64]) -> Vec<u64> {
    ns.iter().map(|&n| rows.bvar(n)).collect()
}

/// Add the rows deriving `NpFindN(xs, v, j)` over the bvar-coded `ns` and return the index.
pub(super) fn findn(rows: &mut Rows, ns: &[u64], v: u64, j: u64) -> u64 {
    let entries = coded(rows, ns);
    let xs = rows.exprs(&entries);
    let base = [("xs", xs), ("v", v), ("j", j)];
    if j as usize == ns.len() {
        rows.row("np-classes-findn-miss-end", &base);
        return j;
    }
    let x = entries[j as usize];
    get(rows, &entries, j as usize);
    if ns[j as usize] == v {
        rows.row("np-classes-findn-hit", &[&base[..], &[("x", x)]].concat());
        return j;
    }
    let idx = findn(rows, ns, v, j + 1);
    let fields = [&base[..], &[("x", x), ("idx", idx)]].concat();
    rows.row("np-classes-findn-step", &fields);
    idx
}

#[test]
fn findn_miss_end() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(findn(&mut rows, &[0, 2], 3, 2), 2);
    rows.accept(&m);
    // Rejected: the search stops before the end of the list.
    let mut rows = Rows::new();
    let entries = coded(&mut rows, &[0, 2]);
    let xs = rows.exprs(&entries);
    rows.row(
        "np-classes-findn-miss-end",
        &[("xs", xs), ("v", 3), ("j", 1)],
    );
    let air = air_of(&m, "np-classes-findn-miss-end");
    rows.reject(
        &m,
        "before the end",
        Expect::Air(air),
        "miss before the end",
    );
}

#[test]
fn findn_hit() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(findn(&mut rows, &[0, 2], 2, 0), 1);
    rows.accept(&m);
    // Rejected: a hit on `bvar 0` for the value 2.
    let mut rows = Rows::new();
    let entries = coded(&mut rows, &[0, 2]);
    let xs = get(&mut rows, &entries, 0);
    let fields = [("xs", xs), ("v", 2), ("j", 0), ("x", entries[0])];
    rows.row("np-classes-findn-hit", &fields);
    let air = air_of(&m, "np-classes-findn-hit");
    rows.reject(&m, "at another value", Expect::Air(air), "hit at bvar 0");
}

#[test]
fn findn_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert_eq!(findn(&mut rows, &[0, 1, 2], 2, 0), 2);
    rows.accept(&m);
    // Rejected: a step past the hit at index 0, to the miss at the end.
    let mut rows = Rows::new();
    let entries = coded(&mut rows, &[2]);
    let xs = get(&mut rows, &entries, 0);
    rows.row(
        "np-classes-findn-miss-end",
        &[("xs", xs), ("v", 2), ("j", 1)],
    );
    let fields = [
        ("xs", xs),
        ("v", 2),
        ("j", 0),
        ("x", entries[0]),
        ("idx", 1),
    ];
    rows.row("np-classes-findn-step", &fields);
    let air = air_of(&m, "np-classes-findn-step");
    rows.reject(&m, "at a hit", Expect::Air(air), "step past a hit");
    // Rejected: the rest of the search is claimed without a fact.
    let mut rows = Rows::new();
    let entries = coded(&mut rows, &[0, 2]);
    let xs = get(&mut rows, &entries, 0);
    let fields = [
        ("xs", xs),
        ("v", 2),
        ("j", 0),
        ("x", entries[0]),
        ("idx", 2),
    ];
    rows.row("np-classes-findn-step", &fields);
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpFindN",
        Expect::Bus(Bus::NpFindN),
        "step without the rest",
    );
}

/// On 40 small lists, `NpFindN(xs, v, 0)` is con-leche's `classOfMotiveVar 0 xs v` (that is,
/// `findIdx? (· == v)`), with `|xs|` for `none`.
#[test]
fn findn_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 11;
    for case in 0..40 {
        let len = pick(&mut seed, 5) as usize;
        let ns: Vec<u64> = (0..len).map(|_| pick(&mut seed, 4)).collect();
        let v = pick(&mut seed, 4);
        let expected = cl::class_of_motive_var(0, &ns, v).unwrap_or(len as u64);
        assert_eq!(findn(&mut rows, &ns, v, 0), expected, "case {case}");
    }
    rows.accept(&m);
}
