//! Controls of the `occur` rules (`docs/nested-public/occur.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.
use std::collections::BTreeSet;
use std::rc::Rc;

use vlean_circuit::air::Bus;
use vlean_conleche::expr::{self as cl, Expr as Cl, Literal, NatLit};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/occur.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-occur-lbb-bound",
    "np-occur-nofv-bound",
    "np-occur-lplow-bound",
    "np-occur-occ-bvar",
    "np-occur-occ-sort",
    "np-occur-occ-lit",
    "np-occur-occ-fvar",
    "np-occur-occ-const",
    "np-occur-occ-app",
    "np-occur-occ-lam",
    "np-occur-occ-pi",
    "np-occur-occ-let",
    "np-occur-occ-proj",
    "np-occur-occany-end",
    "np-occur-occany-step",
    "np-occur-ment-const",
    "np-occur-ment-fvar",
    "np-occur-ment-app",
    "np-occur-ment-lam",
    "np-occur-ment-pi",
    "np-occur-ment-let",
    "np-occur-ment-proj",
    "np-occur-ment-leaf",
    "np-occur-pdm-pi",
    "np-occur-pdm-other",
    "np-occur-pdo-zero",
    "np-occur-pdo-pi",
    "np-occur-pdo-short",
    "np-occur-bocc-skip",
    "np-occur-bocc-bvar",
    "np-occur-bocc-fvar",
    "np-occur-bocc-sort",
    "np-occur-bocc-const",
    "np-occur-bocc-lit",
    "np-occur-bocc-app",
    "np-occur-bocc-lam",
    "np-occur-bocc-pi",
    "np-occur-bocc-let",
    "np-occur-bocc-proj",
    "np-occur-depth-app",
    "np-occur-depth-lam",
    "np-occur-depth-pi",
    "np-occur-depth-let",
    "np-occur-depth-proj",
    "np-occur-depth-leaf",
    "np-occur-wsc-fvar",
    "np-occur-wsc-app",
    "np-occur-wsc-lam",
    "np-occur-wsc-pi",
    "np-occur-wsc-let",
    "np-occur-wsc-proj",
    "np-occur-wsc-bvar",
    "np-occur-wsc-sort",
    "np-occur-wsc-const",
    "np-occur-wsc-lit",
    "np-occur-wsca-end",
    "np-occur-wsca-step",
    "np-occur-lplow-bvar",
    "np-occur-lplow-fvar",
    "np-occur-lplow-sort",
    "np-occur-lplow-const",
    "np-occur-lplow-app",
    "np-occur-lplow-lam",
    "np-occur-lplow-pi",
    "np-occur-lplow-let",
    "np-occur-lplow-lit",
    "np-occur-lplow-proj",
    "np-occur-lvlow-zero",
    "np-occur-lvlow-succ",
    "np-occur-lvlow-max",
    "np-occur-lvlow-imax",
    "np-occur-lvlow-param",
    "np-occur-lvlowa-nil",
    "np-occur-lvlowa-cons",
    "np-occur-lbb-bvar",
    "np-occur-lbb-fvar",
    "np-occur-lbb-sort",
    "np-occur-lbb-const",
    "np-occur-lbb-lit",
    "np-occur-lbb-app",
    "np-occur-lbb-lam",
    "np-occur-lbb-pi",
    "np-occur-lbb-let",
    "np-occur-lbb-proj",
    "np-occur-nofv-bvar",
    "np-occur-nofv-sort",
    "np-occur-nofv-const",
    "np-occur-nofv-lit",
    "np-occur-nofv-app",
    "np-occur-nofv-lam",
    "np-occur-nofv-pi",
    "np-occur-nofv-let",
    "np-occur-nofv-proj",
    "np-occur-scopea-nil",
    "np-occur-scopea-cons",
    "np-occur-neq-bvar",
    "np-occur-neq-fvar-level",
    "np-occur-neq-fvar-type",
    "np-occur-neq-sort",
    "np-occur-neq-const-slot",
    "np-occur-neq-const-levels",
    "np-occur-neq-app-f",
    "np-occur-neq-app-a",
    "np-occur-neq-lam-d",
    "np-occur-neq-lam-b",
    "np-occur-neq-pi-d",
    "np-occur-neq-pi-b",
    "np-occur-neq-let-t",
    "np-occur-neq-let-v",
    "np-occur-neq-let-b",
    "np-occur-neq-nat",
    "np-occur-neq-str",
    "np-occur-neq-lit-kind",
    "np-occur-neq-proj-slot",
    "np-occur-neq-proj-idx",
    "np-occur-neq-proj-e",
    "np-occur-neq-kind",
];

const MISSING: &str = "missing structural premise";

/// A row set over a certificate with the inductive slots `Nat` and `Empty` (for `const` and
/// `proj`), and those slots.
fn with_inductives() -> (Rows, [u64; 2]) {
    let cert = emit(INDUCTIVES, &["Nat", "Empty"]);
    let slots = ["Nat", "Empty"].map(|name| nested::slot_named(&cert, name) as u64);
    (Rows::from_certificate(cert), slots)
}

/// A string literal.
fn string(rows: &mut Rows, value: &str) -> u64 {
    rows.node(ExprNode::Str {
        value: value.into(),
    })
}

/// A second, separately stored copy of expression `id` (same node, new id): the stores are not
/// deduplicated, so no rule may read the two ids' inequality as a structural one.
fn copy(rows: &mut Rows, id: u64) -> u64 {
    let store = &mut rows.certificate_mut().stores.expressions;
    let providers = store.providers;
    let row = store
        .rows
        .iter()
        .find(|row| row.id(providers) == Some(id))
        .unwrap();
    let node = row.node.clone();
    let seq = store.rows.iter().map(|r| r.seq + 1).max().unwrap();
    store.rows.push(Row { seq, tag: 0, node });
    seq * u64::from(providers)
}

/// A copy of expression `id` with every node stored again (fresh ids all the way down to the
/// leaves; levels and slots are shared): no subterm of the copy shares an id with the original.
fn deep_copy(rows: &mut Rows, id: u64) -> u64 {
    let store = &rows.certificate().stores.expressions;
    let providers = store.providers;
    let mut expr = store
        .rows
        .iter()
        .find(|row| row.id(providers) == Some(id))
        .unwrap()
        .node
        .clone();
    let mut go = |x: &mut u64| *x = deep_copy(rows, *x);
    match &mut expr.node {
        ExprNode::Fvar { ty, .. } => go(ty),
        ExprNode::App { function, argument } => {
            go(function);
            go(argument);
        }
        ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
            go(domain);
            go(body);
        }
        ExprNode::Let { ty, value, body } => {
            go(ty);
            go(value);
            go(body);
        }
        ExprNode::Proj { target, .. } => go(target),
        _ => (),
    }
    let store = &mut rows.certificate_mut().stores.expressions;
    let seq = store.rows.iter().map(|r| r.seq + 1).max().unwrap();
    store.rows.push(Row {
        seq,
        tag: 0,
        node: expr,
    });
    seq * u64::from(providers)
}

/// Remove every row of the rules named `prefix…` whose fields include all of `key`: the facts a
/// parent row reads for one child. Returns how many rows went.
fn drop_facts(rows: &mut Rows, prefix: &str, key: &[(&str, u64)]) -> usize {
    let rules = &mut rows.certificate_mut().rules;
    let before = rules.len();
    rules.retain(|row| {
        !(row.rule.starts_with(prefix)
            && key
                .iter()
                .all(|(k, v)| row.fields.get(*k) == Some(&Field::Integer(*v))))
    });
    let dropped = before - rules.len();
    assert!(dropped > 0, "no {prefix} row for {key:?}");
    dropped
}

/// The `NpNeq` row of `rule` on `x`, `y`.
fn neq_row(rows: &mut Rows, rule: &str, x: u64, y: u64) {
    rows.row(&format!("np-occur-neq-{rule}"), &[("x", x), ("y", y)]);
}

/// The circuit refuses the `NpNeq` row of `rule` on `x`, `y` at the rule's own constraints.
fn reject_shape(m: &Mutations, rows: &Rows, rule: &str, label: &str) {
    let air = air_of(m, &format!("np-occur-neq-{rule}"));
    rows.reject(m, &format!("np-occur-neq-{rule}"), Expect::Air(air), label);
}

/// Derives `NpNeq` facts by con-leche's `Expr.decEq`, choosing the first failing case, and
/// states the level facts it reads by hand (family `level`).
#[derive(Default)]
struct Neq {
    done: BTreeSet<(u64, u64)>,
    assumed: BTreeSet<(bool, u64, u64)>,
    used: BTreeSet<&'static str>,
}

impl Neq {
    fn rule(&mut self, rows: &mut Rows, rule: &'static str, x: u64, y: u64) {
        self.used.insert(rule);
        neq_row(rows, rule, x, y);
    }

    fn assume(&mut self, rows: &mut Rows, levels: bool, a: u64, b: u64) {
        if self.assumed.insert((levels, a, b)) {
            let bus = if levels { Bus::NpLvNeqA } else { Bus::ClNeq };
            rows.assume(bus, &[a, b]);
        }
    }

    /// Add the rows deriving `NpNeq(x, y)` for two interned terms that differ.
    fn derive(&mut self, rows: &mut Rows, x: u64, y: u64) {
        assert_ne!(x, y, "interned equal terms have one id");
        if !self.done.insert((x, y)) {
            return;
        }
        let (a, b) = (rows.expr(x).node.clone(), rows.expr(y).node.clone());
        use ExprNode::*;
        match (a, b) {
            (Bvar { .. }, Bvar { .. }) => self.rule(rows, "bvar", x, y),
            (Fvar { level: i, ty: t }, Fvar { level: j, ty: u }) => {
                if i != j {
                    self.rule(rows, "fvar-level", x, y);
                } else {
                    self.derive(rows, t, u);
                    self.rule(rows, "fvar-type", x, y);
                }
            }
            (Sort { level: l }, Sort { level: m }) => {
                self.assume(rows, false, l, m);
                self.rule(rows, "sort", x, y);
            }
            (
                Const {
                    slot: s,
                    levels: us,
                },
                Const {
                    slot: t,
                    levels: vs,
                },
            ) => {
                if s != t {
                    self.rule(rows, "const-slot", x, y);
                } else {
                    self.assume(rows, true, us, vs);
                    self.rule(rows, "const-levels", x, y);
                }
            }
            (
                App {
                    function: a0,
                    argument: a1,
                },
                App {
                    function: b0,
                    argument: b1,
                },
            ) => self.pair(rows, ["app-f", "app-a"], [a0, a1], [b0, b1], x, y),
            (Lam { domain, body }, Lam { domain: d, body: b }) => {
                self.pair(rows, ["lam-d", "lam-b"], [domain, body], [d, b], x, y)
            }
            (Pi { domain, body }, Pi { domain: d, body: b }) => {
                self.pair(rows, ["pi-d", "pi-b"], [domain, body], [d, b], x, y)
            }
            (
                Let {
                    ty: a0,
                    value: a1,
                    body: a2,
                },
                Let {
                    ty: b0,
                    value: b1,
                    body: b2,
                },
            ) => {
                if a0 != b0 {
                    self.derive(rows, a0, b0);
                    self.rule(rows, "let-t", x, y);
                } else if a1 != b1 {
                    self.derive(rows, a1, b1);
                    self.rule(rows, "let-v", x, y);
                } else {
                    self.derive(rows, a2, b2);
                    self.rule(rows, "let-b", x, y);
                }
            }
            (Nat { .. }, Nat { .. }) => self.rule(rows, "nat", x, y),
            (Str { .. }, Str { .. }) => self.rule(rows, "str", x, y),
            (Nat { .. }, Str { .. }) | (Str { .. }, Nat { .. }) => {
                self.rule(rows, "lit-kind", x, y)
            }
            (
                Proj {
                    structure: s,
                    index: i,
                    target: a,
                },
                Proj {
                    structure: t,
                    index: j,
                    target: b,
                },
            ) => {
                if s != t {
                    self.rule(rows, "proj-slot", x, y);
                } else if i != j {
                    self.rule(rows, "proj-idx", x, y);
                } else {
                    self.derive(rows, a, b);
                    self.rule(rows, "proj-e", x, y);
                }
            }
            _ => self.rule(rows, "kind", x, y),
        }
    }

    /// The two-field cases: the first field differs, or it is equal and the second differs.
    fn pair(
        &mut self,
        rows: &mut Rows,
        rules: [&'static str; 2],
        [a0, a1]: [u64; 2],
        [b0, b1]: [u64; 2],
        x: u64,
        y: u64,
    ) {
        if a0 != b0 {
            self.derive(rows, a0, b0);
            self.rule(rows, rules[0], x, y);
        } else {
            self.derive(rows, a1, b1);
            self.rule(rows, rules[1], x, y);
        }
    }
}

#[test]
fn neq_bvar() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (x, y) = (rows.bvar(0), rows.bvar(1));
    neq_row(&mut rows, "bvar", x, y);
    rows.accept(&m);
    // Rejected: `bvar 1` against a separately stored copy of itself.
    let mut rows = Rows::new();
    let x = rows.bvar(1);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "bvar", x, y);
    reject_shape(&m, &rows, "bvar", "bvar copies");
}

#[test]
fn neq_fvar_level() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (x, y) = (rows.fvar(0, ty), rows.fvar(1, ty));
    neq_row(&mut rows, "fvar-level", x, y);
    rows.accept(&m);
    // Rejected: same index, different annotations: `fvar-type`'s case, not this one.
    let mut rows = Rows::new();
    let (ty, one) = (rows.sort_zero(), rows.zero());
    let one = rows.succ(one);
    let ty1 = rows.sort(one);
    let (x, y) = (rows.fvar(0, ty), rows.fvar(0, ty1));
    neq_row(&mut rows, "fvar-level", x, y);
    reject_shape(&m, &rows, "fvar-level", "fvar-level at one index");
    // Rejected: two copies.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let x = rows.fvar(2, ty);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "fvar-level", x, y);
    reject_shape(&m, &rows, "fvar-level", "fvar copies");
}

#[test]
fn neq_fvar_type() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (ty, zero) = (rows.sort_zero(), rows.zero());
    let one = rows.succ(zero);
    let ty1 = rows.sort(one);
    let (x, y) = (rows.fvar(0, ty), rows.fvar(0, ty1));
    let mut neq = Neq::default();
    neq.derive(&mut rows, x, y);
    assert!(neq.used.contains("fvar-type"));
    rows.accept(&m);
    // Rejected: copies of `fvar 0 : Sort 0` (the annotations are one term).
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let x = rows.fvar(0, ty);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "fvar-type", x, y);
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpNeq), "fvar-type copies");
    // Rejected: the indices differ.
    let mut rows = Rows::new();
    let (ty, zero) = (rows.sort_zero(), rows.zero());
    let one = rows.succ(zero);
    let ty1 = rows.sort(one);
    let (x, y) = (rows.fvar(0, ty), rows.fvar(1, ty1));
    Neq::default().derive(&mut rows, ty, ty1);
    neq_row(&mut rows, "fvar-type", x, y);
    reject_shape(&m, &rows, "fvar-type", "fvar-type at two indices");
}

#[test]
fn neq_sort() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let zero = rows.zero();
    let one = rows.succ(zero);
    let (x, y) = (rows.sort(zero), rows.sort(one));
    rows.assume(Bus::ClNeq, &[zero, one]);
    neq_row(&mut rows, "sort", x, y);
    rows.accept(&m);
    // Accepted through the `level` family's provider: `ClNeq(0, 1)` by `np-level-neq-kind`.
    let mut rows = Rows::new();
    let zero = rows.zero();
    let one = rows.succ(zero);
    let (x, y) = (rows.sort(zero), rows.sort(one));
    rows.row("np-level-neq-kind", &[("l", zero), ("r", one)]);
    neq_row(&mut rows, "sort", x, y);
    rows.accept(&m);
    // Rejected through the provider: `Sort u` against a copy, with `ClNeq(u, u)` claimed by
    // `np-level-neq-param`, which refuses two equal parameters.
    let mut rows = Rows::new();
    let u = rows.param(1);
    let x = rows.sort(u);
    let y = copy(&mut rows, x);
    rows.row("np-level-neq-param", &[("l", u), ("r", u)]);
    neq_row(&mut rows, "sort", x, y);
    let air = air_of(&m, "np-level-neq-param");
    rows.reject(&m, "", Expect::Air(air), "sort copies through neq-param");
    // Rejected: copies of `Sort 1`; no `ClNeq(1, 1)`.
    let mut rows = Rows::new();
    let zero = rows.zero();
    let one = rows.succ(zero);
    let x = rows.sort(one);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "sort", x, y);
    rows.reject(&m, MISSING, Expect::Bus(Bus::ClNeq), "sort copies");
}

#[test]
fn neq_const_slot() {
    let m = Mutations::new();
    let (mut rows, [nat, empty]) = with_inductives();
    let nil = rows.levels(&[]);
    let (x, y) = (rows.cnst(nat, nil), rows.cnst(empty, nil));
    neq_row(&mut rows, "const-slot", x, y);
    rows.accept(&m);
    // Rejected: copies of `Nat`.
    let (mut rows, [nat, _]) = with_inductives();
    let nil = rows.levels(&[]);
    let x = rows.cnst(nat, nil);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "const-slot", x, y);
    reject_shape(&m, &rows, "const-slot", "const copies");
}

#[test]
fn neq_const_levels() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let zero = rows.zero();
    let (nil, one) = (rows.levels(&[]), rows.levels(&[zero]));
    let (x, y) = (rows.cnst(nat, nil), rows.cnst(nat, one));
    rows.assume(Bus::NpLvNeqA, &[nil, one]);
    neq_row(&mut rows, "const-levels", x, y);
    rows.accept(&m);
    // Accepted through the `level` family's provider: `NpLvNeqA([], [0])` by `nil-cons`.
    let (mut rows, [nat, _]) = with_inductives();
    let zero = rows.zero();
    let (nil, one) = (rows.levels(&[]), rows.levels(&[zero]));
    let (x, y) = (rows.cnst(nat, nil), rows.cnst(nat, one));
    rows.row("np-level-lvneqa-nil-cons", &[("us", nil), ("vs", one)]);
    neq_row(&mut rows, "const-levels", x, y);
    rows.accept(&m);
    // Rejected through the provider: `Nat.{0}` against a copy, with `NpLvNeqA([0], [0])` claimed
    // by `nil-cons`, which refuses a nonempty left list.
    let (mut rows, [nat, _]) = with_inductives();
    let zero = rows.zero();
    let one = rows.levels(&[zero]);
    let x = rows.cnst(nat, one);
    let y = copy(&mut rows, x);
    rows.row("np-level-lvneqa-nil-cons", &[("us", one), ("vs", one)]);
    neq_row(&mut rows, "const-levels", x, y);
    let air = air_of(&m, "np-level-lvneqa-nil-cons");
    rows.reject(
        &m,
        "",
        Expect::Air(air),
        "const-levels copies through nil-cons",
    );
    // Rejected: copies of `Nat.{0}`; no `NpLvNeqA([0], [0])`.
    let (mut rows, [nat, _]) = with_inductives();
    let zero = rows.zero();
    let one = rows.levels(&[zero]);
    let x = rows.cnst(nat, one);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "const-levels", x, y);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpLvNeqA),
        "const-levels copies",
    );
    // Rejected: different constants (`const-slot`'s case).
    let (mut rows, [nat, empty]) = with_inductives();
    let (nil, zero) = (rows.levels(&[]), rows.zero());
    let one = rows.levels(&[zero]);
    let (x, y) = (rows.cnst(nat, nil), rows.cnst(empty, one));
    rows.assume(Bus::NpLvNeqA, &[nil, one]);
    neq_row(&mut rows, "const-levels", x, y);
    let air = air_of(&m, "np-occur-neq-const-levels");
    rows.reject(
        &m,
        "np-occur-neq-const-levels",
        Expect::Air(air),
        "const-levels across slots",
    );
}

/// The controls of a two-field case (`app`, `lam`, `pi`): `build` makes the node.
fn binary(rule: &str, build: fn(&mut Rows, u64, u64) -> u64, second: bool) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (b0, b1) = (rows.bvar(0), rows.bvar(1));
    let (x, y) = if second {
        (build(&mut rows, ty, b0), build(&mut rows, ty, b1))
    } else {
        (build(&mut rows, b0, ty), build(&mut rows, b1, ty))
    };
    let mut neq = Neq::default();
    neq.derive(&mut rows, x, y);
    assert!(neq.used.contains(rule), "{rule}: {:?}", neq.used);
    rows.accept(&m);
    // Rejected: copies of one node.
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let b0 = rows.bvar(0);
    let x = build(&mut rows, ty, b0);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, rule, x, y);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpNeq),
        &format!("{rule} copies"),
    );
    if second {
        // Rejected: the first fields differ (the earlier case), though the second differ too.
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let (b0, b1) = (rows.bvar(0), rows.bvar(1));
        let (x, y) = (build(&mut rows, ty, b0), build(&mut rows, b0, b1));
        Neq::default().derive(&mut rows, b0, b1);
        neq_row(&mut rows, rule, x, y);
        reject_shape(
            &m,
            &rows,
            rule,
            &format!("{rule} with distinct first fields"),
        );
    }
}

#[test]
fn neq_app_f() {
    binary("app-f", Rows::app, false);
}

#[test]
fn neq_app_a() {
    binary("app-a", Rows::app, true);
}

#[test]
fn neq_lam_d() {
    binary("lam-d", Rows::lam, false);
}

#[test]
fn neq_lam_b() {
    binary("lam-b", Rows::lam, true);
}

#[test]
fn neq_pi_d() {
    binary("pi-d", Rows::pi, false);
}

#[test]
fn neq_pi_b() {
    binary("pi-b", Rows::pi, true);
}

/// The controls of the `let` case whose first differing field is `field`.
fn let_case(field: usize) {
    let rule = ["let-t", "let-v", "let-b"][field];
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows.sort_zero();
    let (b0, b1) = (rows.bvar(0), rows.bvar(1));
    let mut left = [ty; 3];
    let mut right = [ty; 3];
    left[field] = b0;
    right[field] = b1;
    let x = rows.let_(left[0], left[1], left[2]);
    let y = rows.let_(right[0], right[1], right[2]);
    let mut neq = Neq::default();
    neq.derive(&mut rows, x, y);
    assert!(neq.used.contains(rule), "{rule}: {:?}", neq.used);
    rows.accept(&m);
    // Rejected: copies of one `let`.
    let mut rows = Rows::new();
    let (ty, b0) = (rows.sort_zero(), rows.bvar(0));
    let x = rows.let_(ty, b0, b0);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, rule, x, y);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpNeq),
        &format!("{rule} copies"),
    );
    if field > 0 {
        // Rejected: an earlier field differs as well.
        let mut rows = Rows::new();
        let ty = rows.sort_zero();
        let (b0, b1) = (rows.bvar(0), rows.bvar(1));
        let mut left = [ty; 3];
        let mut right = [ty; 3];
        left[field] = b0;
        right[field] = b1;
        right[0] = b0;
        let x = rows.let_(left[0], left[1], left[2]);
        let y = rows.let_(right[0], right[1], right[2]);
        Neq::default().derive(&mut rows, b0, b1);
        neq_row(&mut rows, rule, x, y);
        reject_shape(&m, &rows, rule, &format!("{rule} with a distinct type"));
    }
}

#[test]
fn neq_let_t() {
    let_case(0);
}

#[test]
fn neq_let_v() {
    let_case(1);
}

#[test]
fn neq_let_b() {
    let_case(2);
}

#[test]
fn neq_nat() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (x, y) = (rows.nat(1), rows.nat(2));
    neq_row(&mut rows, "nat", x, y);
    rows.accept(&m);
    // Rejected: copies of `2`. The digests read are the validated `ExprHash` digests, which are
    // equal; the store's `LiteralCommit` witness is not read.
    let mut rows = Rows::new();
    let x = rows.nat(2);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "nat", x, y);
    reject_shape(&m, &rows, "nat", "nat copies");
}

#[test]
fn neq_str() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (x, y) = (string(&mut rows, "a"), string(&mut rows, "ab"));
    neq_row(&mut rows, "str", x, y);
    rows.accept(&m);
    // Rejected: copies of `"ab"`.
    let mut rows = Rows::new();
    let x = string(&mut rows, "ab");
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "str", x, y);
    reject_shape(&m, &rows, "str", "str copies");
}

#[test]
fn neq_lit_kind() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (x, y) = (rows.nat(0), string(&mut rows, ""));
    neq_row(&mut rows, "lit-kind", x, y);
    neq_row(&mut rows, "lit-kind", y, x);
    rows.accept(&m);
    // Rejected: copies of `0`.
    let mut rows = Rows::new();
    let x = rows.nat(0);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "lit-kind", x, y);
    reject_shape(&m, &rows, "lit-kind", "lit-kind copies");
    // Rejected: a literal against a non-literal (`kind`'s case).
    let mut rows = Rows::new();
    let (x, y) = (rows.nat(0), rows.bvar(0));
    neq_row(&mut rows, "lit-kind", x, y);
    reject_shape(&m, &rows, "lit-kind", "lit-kind on a bvar");
}

#[test]
fn neq_proj_slot() {
    let m = Mutations::new();
    let (mut rows, [nat, empty]) = with_inductives();
    let t = rows.bvar(0);
    let (x, y) = (rows.proj(nat, 0, t), rows.proj(empty, 0, t));
    neq_row(&mut rows, "proj-slot", x, y);
    rows.accept(&m);
    // Rejected: copies.
    let (mut rows, [nat, _]) = with_inductives();
    let t = rows.bvar(0);
    let x = rows.proj(nat, 0, t);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "proj-slot", x, y);
    reject_shape(&m, &rows, "proj-slot", "proj-slot copies");
}

#[test]
fn neq_proj_idx() {
    let m = Mutations::new();
    let (mut rows, [nat, empty]) = with_inductives();
    let t = rows.bvar(0);
    let (x, y) = (rows.proj(nat, 0, t), rows.proj(nat, 1, t));
    neq_row(&mut rows, "proj-idx", x, y);
    rows.accept(&m);
    // Rejected: copies.
    let (mut rows, [nat, _]) = with_inductives();
    let t = rows.bvar(0);
    let x = rows.proj(nat, 1, t);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "proj-idx", x, y);
    reject_shape(&m, &rows, "proj-idx", "proj-idx copies");
    // Rejected: the owners differ too (`proj-slot`'s case).
    let (mut rows, _) = with_inductives();
    let t = rows.bvar(0);
    let (x, y) = (rows.proj(nat, 0, t), rows.proj(empty, 1, t));
    neq_row(&mut rows, "proj-idx", x, y);
    reject_shape(&m, &rows, "proj-idx", "proj-idx across owners");
}

#[test]
fn neq_proj_e() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let (t, u) = (rows.bvar(0), rows.bvar(1));
    let (x, y) = (rows.proj(nat, 0, t), rows.proj(nat, 0, u));
    let mut neq = Neq::default();
    neq.derive(&mut rows, x, y);
    assert!(neq.used.contains("proj-e"));
    rows.accept(&m);
    // Rejected: copies.
    let (mut rows, [nat, _]) = with_inductives();
    let t = rows.bvar(0);
    let x = rows.proj(nat, 0, t);
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "proj-e", x, y);
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpNeq), "proj-e copies");
    // Rejected: the indices differ too (`proj-idx`'s case).
    let (mut rows, [nat, _]) = with_inductives();
    let (t, u) = (rows.bvar(0), rows.bvar(1));
    let (x, y) = (rows.proj(nat, 0, t), rows.proj(nat, 1, u));
    Neq::default().derive(&mut rows, t, u);
    neq_row(&mut rows, "proj-e", x, y);
    reject_shape(&m, &rows, "proj-e", "proj-e across indices");
}

#[test]
fn neq_kind() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (x, y, z) = (rows.bvar(0), rows.sort_zero(), rows.nat(0));
    neq_row(&mut rows, "kind", x, y);
    neq_row(&mut rows, "kind", z, x);
    rows.accept(&m);
    // Rejected: copies of `Sort 0`.
    let mut rows = Rows::new();
    let x = rows.sort_zero();
    let y = copy(&mut rows, x);
    neq_row(&mut rows, "kind", x, y);
    reject_shape(&m, &rows, "kind", "kind copies");
    // Rejected: a natural against a string literal (`Literal.decEq`'s case, one constructor).
    let mut rows = Rows::new();
    let (x, y) = (rows.nat(0), string(&mut rows, ""));
    neq_row(&mut rows, "kind", x, y);
    reject_shape(&m, &rows, "kind", "kind on two literals");
}

// The generated comparison with con-leche's `BEq Expr`.

/// The slots a generated term may name: `Nat` and `Empty` (both inductives, so `proj` may use
/// them).
struct Slots([u64; 2]);

fn store_level(rows: &mut Rows, l: &ClLevel) -> u64 {
    match l {
        ClLevel::Zero => rows.zero(),
        ClLevel::Succ(l) => {
            let l = store_level(rows, l);
            rows.succ(l)
        }
        ClLevel::Max(a, b) => {
            let (a, b) = (store_level(rows, a), store_level(rows, b));
            rows.max(a, b)
        }
        ClLevel::IMax(a, b) => {
            let (a, b) = (store_level(rows, a), store_level(rows, b));
            rows.imax(a, b)
        }
        ClLevel::Param(i) => rows.param(*i),
    }
}

/// Store a con-leche term in `rows` (constants and projections name slots by id).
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
        Cl::Const(slot, us) => {
            let us: Vec<_> = us.iter().map(|u| store_level(rows, u)).collect();
            let us = rows.levels(&us);
            rows.cnst(*slot, us)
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
        Cl::Lit(Literal::NatVal(n)) => {
            let value = match n.limbs() {
                [] => 0,
                [v] => *v,
                _ => unreachable!("small naturals only"),
            };
            rows.nat(value)
        }
        Cl::Lit(Literal::StrVal(s)) => string(rows, s),
        Cl::Proj(slot, i, e) => {
            let e = store(rows, e);
            rows.proj(*slot, *i, e)
        }
    }
}

fn next(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *seed >> 33
}

/// A small leaf from the seed.
fn leaf(seed: &mut u64, slots: &Slots) -> Cl {
    let r = next(seed);
    let small = (r >> 8) % 3;
    match r % 9 {
        0 => cl::bvar(small),
        1 => cl::fvar(small, cl::sort0()),
        2 => cl::fvar(small, cl::sort(ClLevel::Param(small))),
        3 => cl::sort(match small {
            0 => ClLevel::Zero,
            1 => vlean_conleche::level::succ(ClLevel::Zero),
            _ => ClLevel::Param(1),
        }),
        4 => cl::cnst(slots.0[(small % 2) as usize], vec![]),
        5 => cl::cnst(slots.0[0], vec![ClLevel::Param(small)]),
        6 => Cl::Lit(Literal::NatVal(NatLit::from_u128(small.into()))),
        7 => Cl::Lit(Literal::StrVal(["", "a", "b"][small as usize].into())),
        _ => cl::bvar(small + 1),
    }
}

/// A small term of depth at most `depth`.
fn term(seed: &mut u64, slots: &Slots, depth: u32) -> Cl {
    if depth == 0 {
        return leaf(seed, slots);
    }
    let r = next(seed);
    let child = |seed: &mut u64| Rc::new(term(seed, slots, depth - 1));
    match r % 7 {
        0 => leaf(seed, slots),
        1 => Cl::App(child(seed), child(seed)),
        2 => Cl::Lam(child(seed), child(seed)),
        3 => Cl::ForallE(child(seed), child(seed)),
        4 => Cl::LetE(child(seed), child(seed), child(seed)),
        5 => Cl::Proj(slots.0[((r >> 8) % 2) as usize], (r >> 9) % 2, child(seed)),
        _ => Cl::App(child(seed), Rc::new(leaf(seed, slots))),
    }
}

/// `e` with one subterm, on a path chosen by the seed, replaced by a fresh leaf or, always when
/// `keep` is set, by a node of the same constructor with one field changed (either may equal the
/// old subterm).
fn mutate(seed: &mut u64, slots: &Slots, e: &Cl, keep: bool) -> Cl {
    let r = next(seed);
    let go = |seed: &mut u64, x: &Rc<Cl>| Rc::new(mutate(seed, slots, x, keep));
    if r.is_multiple_of(3) {
        return if !keep && (r >> 2).is_multiple_of(2) {
            leaf(seed, slots)
        } else {
            tweak(seed, slots, e)
        };
    }
    let pick = (r >> 4) % 3;
    match e {
        Cl::FVar(i, ty) if pick == 0 => Cl::FVar(*i, go(seed, ty)),
        Cl::App(f, a) if pick == 0 => Cl::App(go(seed, f), a.clone()),
        Cl::App(f, a) => Cl::App(f.clone(), go(seed, a)),
        Cl::Lam(t, b) if pick == 0 => Cl::Lam(go(seed, t), b.clone()),
        Cl::Lam(t, b) => Cl::Lam(t.clone(), go(seed, b)),
        Cl::ForallE(t, b) if pick == 0 => Cl::ForallE(go(seed, t), b.clone()),
        Cl::ForallE(t, b) => Cl::ForallE(t.clone(), go(seed, b)),
        Cl::LetE(t, x, b) => match pick {
            0 => Cl::LetE(go(seed, t), x.clone(), b.clone()),
            1 => Cl::LetE(t.clone(), go(seed, x), b.clone()),
            _ => Cl::LetE(t.clone(), x.clone(), go(seed, b)),
        },
        Cl::Proj(s, i, x) if pick == 0 => Cl::Proj(*s, *i, go(seed, x)),
        Cl::Proj(s, _, x) if pick == 1 => Cl::Proj(*s, (r >> 7) % 2, x.clone()),
        Cl::Proj(_, i, x) => Cl::Proj(slots.0[((r >> 7) % 2) as usize], *i, x.clone()),
        _ if keep => tweak(seed, slots, e),
        _ => leaf(seed, slots),
    }
}

/// `e` with one field of its own node changed by the seed, keeping its constructor (the change
/// may give `e` back).
fn tweak(seed: &mut u64, slots: &Slots, e: &Cl) -> Cl {
    let r = next(seed);
    let small = (r >> 4) % 3;
    match e {
        Cl::BVar(i) => cl::bvar((i + small) % 4),
        Cl::FVar(i, _) if r.is_multiple_of(2) => {
            Cl::FVar(*i, Rc::new(cl::sort(ClLevel::Param(small))))
        }
        Cl::FVar(i, ty) => Cl::FVar((i + small) % 3, ty.clone()),
        Cl::Sort(_) => cl::sort(match small {
            0 => ClLevel::Zero,
            1 => vlean_conleche::level::succ(ClLevel::Zero),
            _ => ClLevel::Param(1),
        }),
        Cl::Const(_, us) if r.is_multiple_of(2) => {
            cl::cnst(slots.0[(small % 2) as usize], us.clone())
        }
        Cl::Const(n, _) => cl::cnst(*n, vec![ClLevel::Param(small); (small % 2) as usize]),
        Cl::Lit(Literal::NatVal(_)) => Cl::Lit(Literal::NatVal(NatLit::from_u128(small.into()))),
        Cl::Lit(Literal::StrVal(_)) => {
            Cl::Lit(Literal::StrVal(["", "a", "b"][small as usize].into()))
        }
        Cl::Proj(s, i, x) if r.is_multiple_of(2) => Cl::Proj(*s, (i + small) % 2, x.clone()),
        Cl::Proj(_, i, x) => Cl::Proj(slots.0[(small % 2) as usize], *i, x.clone()),
        _ => mutate(seed, slots, e, true),
    }
}

/// The rules that apply to two terms of `node`'s constructor, and `kind`.
fn candidates(node: &ExprNode) -> &'static [&'static str] {
    match node {
        ExprNode::Bvar { .. } => &["bvar", "kind"],
        ExprNode::Fvar { .. } => &["fvar-level", "fvar-type", "kind"],
        ExprNode::Sort { .. } => &["sort", "kind"],
        ExprNode::Const { .. } => &["const-slot", "const-levels", "kind"],
        ExprNode::App { .. } => &["app-f", "app-a", "kind"],
        ExprNode::Lam { .. } => &["lam-d", "lam-b", "kind"],
        ExprNode::Pi { .. } => &["pi-d", "pi-b", "kind"],
        ExprNode::Let { .. } => &["let-t", "let-v", "let-b", "kind"],
        ExprNode::Nat { .. } => &["nat", "lit-kind", "kind"],
        ExprNode::Str { .. } => &["str", "lit-kind", "kind"],
        ExprNode::Proj { .. } => &["proj-slot", "proj-idx", "proj-e", "kind"],
    }
}

/// How the circuit refuses `rule` on a term and its copy: at the premise it reads on equal
/// children, or at the rule's own constraints.
fn refusal(m: &Mutations, rule: &str) -> (&'static str, Expect) {
    let name = format!("np-occur-neq-{rule}");
    match rule {
        "sort" => (MISSING, Expect::Bus(Bus::ClNeq)),
        "const-levels" => (MISSING, Expect::Bus(Bus::NpLvNeqA)),
        "fvar-type" | "app-f" | "app-a" | "lam-d" | "lam-b" | "pi-d" | "pi-b" | "let-t"
        | "let-v" | "let-b" | "proj-e" => (MISSING, Expect::Bus(Bus::NpNeq)),
        _ => (name.clone().leak(), Expect::Air(air_of(m, &name))),
    }
}

/// On generated pairs of small terms, `NpNeq(x, y)` is derivable exactly when con-leche's `==`
/// says the terms differ: every differing pair is derived (and both checkers accept the
/// derivations), and for every equal pair each rule of its constructor, attempted on the term
/// and a separately stored copy, is refused.
#[test]
fn neq_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let slots = Slots(slots);
    let (mut equal_rows, _) = with_inductives();
    let mut neq = Neq::default();
    let mut equal = Vec::new();
    let mut seed = 11;
    for case in 0..96 {
        let a = term(&mut seed, &slots, 3);
        let b = match case % 4 {
            0 => a.clone(),
            1 => term(&mut seed, &slots, 3),
            2 => mutate(&mut seed, &slots, &a, false),
            _ => mutate(&mut seed, &slots, &a, true),
        };
        let (x, y) = (store(&mut rows, &a), store(&mut rows, &b));
        if a != b {
            neq.derive(&mut rows, x, y);
        } else {
            assert_eq!(x, y, "case {case}");
            equal.push(a);
        }
    }
    let all: BTreeSet<_> = COVERED
        .iter()
        .filter_map(|rule| rule.strip_prefix("np-occur-neq-"))
        .collect();
    assert_eq!(neq.used, all, "every case of Expr.decEq is reached");
    assert!(equal.len() >= 12, "{} equal pairs", equal.len());
    rows.accept(&m);
    // Each equal pair as the term and a copy of its root node (children shared), then as the term
    // and a copy with every node stored again (no id shared below the root).
    for (case, a) in equal.iter().enumerate() {
        let x = store(&mut equal_rows, a);
        let node = equal_rows.expr(x).node.clone();
        for deep in [false, true] {
            let y = if deep {
                deep_copy(&mut equal_rows, x)
            } else {
                copy(&mut equal_rows, x)
            };
            for &rule in candidates(&node) {
                neq_row(&mut equal_rows, rule, x, y);
                let label = format!("case {case}, deep {deep}: {rule}");
                if deep {
                    let (airs, buses) = deep_refusal(&m, rule);
                    refuse_exactly(&m, &equal_rows, &airs, &buses, &label);
                } else {
                    let (reason, expected) = refusal(&m, rule);
                    equal_rows.reject(&m, reason, expected, &label);
                }
                equal_rows.remove(&format!("np-occur-neq-{rule}"), 0);
            }
        }
    }
}

// `NpOcc`: con-leche `Expr.nestOcc names lo hi`.

/// The rows giving `IndMember(c, names) = bit` along the snoc chain of `names` (an array of
/// `const(slot, [])`), and the bit.
fn member(rows: &mut Rows, c: u64, slots: &[u64]) -> u64 {
    let nil = rows.levels(&[]);
    let mut block = rows.exprs(&[]);
    rows.row("ind-member-nil", &[("block", block), ("c", c)]);
    let mut bit = 0;
    let mut entries = Vec::new();
    for &t in slots {
        let entry = rows.cnst(t, nil);
        entries.push(entry);
        let p = block;
        block = rows.exprs(&entries);
        let inner = bit;
        bit = u64::from(inner == 1 || t == c);
        let fields = [
            ("block", block),
            ("c", c),
            ("p", p),
            ("entry", entry),
            ("t", t),
            ("inner", inner),
            ("bit", bit),
        ];
        rows.row("ind-member-snoc", &fields);
    }
    bit
}

/// Derives `NpOcc(e, names, lo, hi)` facts by the case of `nestOcc` that applies.
struct Occ {
    slots: Vec<u64>,
    names: u64,
    lo: u64,
    hi: u64,
    done: std::collections::BTreeMap<u64, u64>,
    members: BTreeSet<u64>,
    used: BTreeSet<&'static str>,
}

impl Occ {
    fn new(rows: &mut Rows, slots: &[u64], lo: u64, hi: u64) -> Self {
        let nil = rows.levels(&[]);
        let entries: Vec<_> = slots.iter().map(|&t| rows.cnst(t, nil)).collect();
        Self {
            slots: slots.to_vec(),
            names: rows.exprs(&entries),
            lo,
            hi,
            done: Default::default(),
            members: BTreeSet::new(),
            used: BTreeSet::new(),
        }
    }

    fn fields(&self, e: u64) -> Vec<(&'static str, u64)> {
        vec![
            ("e", e),
            ("names", self.names),
            ("lo", self.lo),
            ("hi", self.hi),
        ]
    }

    /// Add the rows deriving `NpOcc(e, names, lo, hi) = bit`; return the bit.
    fn derive(&mut self, rows: &mut Rows, e: u64) -> u64 {
        if let Some(&bit) = self.done.get(&e) {
            return bit;
        }
        let node = rows.expr(e).node.clone();
        let mut fields = self.fields(e);
        let (case, bit) = match node {
            ExprNode::Bvar { .. } => ("bvar", 0),
            ExprNode::Sort { .. } => ("sort", 0),
            ExprNode::Nat { .. } | ExprNode::Str { .. } => ("lit", 0),
            ExprNode::Fvar { level, .. } => {
                ("fvar", u64::from(self.lo <= level && level < self.hi))
            }
            ExprNode::Const { slot, .. } => {
                if self.members.insert(slot) {
                    member(rows, slot, &self.slots.clone());
                }
                ("const", u64::from(self.slots.contains(&slot)))
            }
            ref compound => {
                let kids = occ_children(compound);
                let bits: Vec<_> = kids.iter().map(|&k| self.derive(rows, k)).collect();
                for (k, &b) in bits.iter().enumerate() {
                    fields.push((["b0", "b1", "b2"][k], b));
                }
                let case = match compound {
                    ExprNode::App { .. } => "app",
                    ExprNode::Lam { .. } => "lam",
                    ExprNode::Pi { .. } => "pi",
                    ExprNode::Let { .. } => "let",
                    _ => "proj",
                };
                (case, u64::from(bits.contains(&1)))
            }
        };
        if !matches!(case, "bvar" | "sort" | "lit") {
            fields.push(("bit", bit));
        }
        self.used.insert(case);
        rows.row(&format!("np-occur-occ-{case}"), &fields);
        self.done.insert(e, bit);
        bit
    }
}

/// The expression children of a compound node in field order (a projection's target only).
fn occ_children(node: &ExprNode) -> Vec<u64> {
    match *node {
        ExprNode::App { function, argument } => vec![function, argument],
        ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => vec![domain, body],
        ExprNode::Let { ty, value, body } => vec![ty, value, body],
        ExprNode::Proj { target, .. } => vec![target],
        _ => unreachable!("not a compound node"),
    }
}

/// Accept the derivation of `NpOcc(e, [Nat], 1, 3)` for `e` built by `build`, which must use the
/// case `case`; then reject the same rows with the conclusion's bit flipped.
fn occ_case(case: &str, build: fn(&mut Rows, [u64; 2]) -> u64, refused: Expect, reason: &str) {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let e = build(&mut rows, slots);
    let mut occ = Occ::new(&mut rows, &slots[..1], 1, 3);
    let bit = occ.derive(&mut rows, e);
    assert!(occ.used.contains(case), "{case}: {:?}", occ.used);
    rows.accept(&m);
    let rule = format!("np-occur-occ-{case}");
    let last = rows
        .certificate()
        .rules
        .iter()
        .filter(|row| row.rule == rule)
        .count()
        - 1;
    match case {
        // A leaf case's bit is fixed: claim the case for a term of another kind instead.
        "bvar" | "sort" | "lit" => {
            let other = rows_fvar(&mut rows, 0);
            rows.set(&rule, last, "e", other);
        }
        _ => rows.set(&rule, last, "bit", 1 - bit),
    }
    rows.reject(&m, reason, refused, &format!("{case} flipped"));
}

#[test]
fn occ_bvar() {
    let air = air_of(&Mutations::new(), "np-occur-occ-bvar");
    occ_case(
        "bvar",
        |rows, _| rows.bvar(0),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn occ_sort() {
    let air = air_of(&Mutations::new(), "np-occur-occ-sort");
    occ_case(
        "sort",
        |rows, _| rows.sort_zero(),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn occ_lit() {
    let air = air_of(&Mutations::new(), "np-occur-occ-lit");
    occ_case(
        "lit",
        |rows, _| string(rows, "a"),
        Expect::Air(air),
        "shape mismatch",
    );
    occ_case(
        "lit",
        |rows, _| rows.nat(3),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn occ_fvar() {
    let air = air_of(&Mutations::new(), "np-occur-occ-fvar");
    // Below, inside and at the end of `[lo, hi) = [1, 3)`.
    occ_case(
        "fvar",
        |rows, _| rows_fvar(rows, 0),
        Expect::Air(air),
        "shape mismatch",
    );
    occ_case(
        "fvar",
        |rows, _| rows_fvar(rows, 1),
        Expect::Air(air),
        "shape mismatch",
    );
    occ_case(
        "fvar",
        |rows, _| rows_fvar(rows, 3),
        Expect::Air(air),
        "shape mismatch",
    );
}

fn rows_fvar(rows: &mut Rows, level: u64) -> u64 {
    let ty = rows.sort_zero();
    rows.fvar(level, ty)
}

#[test]
fn occ_const() {
    let bus = Expect::Bus(Bus::IndMember);
    occ_case(
        "const",
        |rows, [nat, _]| rows_const(rows, nat),
        bus,
        MISSING,
    );
    let bus = Expect::Bus(Bus::IndMember);
    occ_case(
        "const",
        |rows, [_, empty]| rows_const(rows, empty),
        bus,
        MISSING,
    );
}

fn rows_const(rows: &mut Rows, slot: u64) -> u64 {
    let nil = rows.levels(&[]);
    rows.cnst(slot, nil)
}

/// `f a` with an occurrence (`fvar 1`) in the argument only.
fn occ_app_term(rows: &mut Rows, _: [u64; 2]) -> u64 {
    let (f, a) = (rows.bvar(0), rows_fvar(rows, 1));
    rows.app(f, a)
}

#[test]
fn occ_app() {
    let air = air_of(&Mutations::new(), "np-occur-occ-app");
    occ_case("app", occ_app_term, Expect::Air(air), "shape mismatch");
    occ_case(
        "app",
        |rows, s| rows_wrap(rows, s, 0),
        Expect::Air(air),
        "shape mismatch",
    );
}

/// A compound node of `kind` (0 app, 1 lam, 2 pi, 3 let, 4 proj) over `bvar 0` and `Nat`.
fn rows_wrap(rows: &mut Rows, [nat, _]: [u64; 2], kind: u8) -> u64 {
    let (b, c) = (rows.bvar(0), rows_const(rows, nat));
    match kind {
        0 => rows.app(b, b),
        1 => rows.lam(b, c),
        2 => rows.pi(c, b),
        3 => rows.let_(b, b, c),
        _ => rows.proj(nat, 0, c),
    }
}

#[test]
fn occ_lam() {
    let air = air_of(&Mutations::new(), "np-occur-occ-lam");
    occ_case(
        "lam",
        |rows, s| rows_wrap(rows, s, 1),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn occ_pi() {
    let air = air_of(&Mutations::new(), "np-occur-occ-pi");
    occ_case(
        "pi",
        |rows, s| rows_wrap(rows, s, 2),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn occ_let() {
    let air = air_of(&Mutations::new(), "np-occur-occ-let");
    occ_case(
        "let",
        |rows, s| rows_wrap(rows, s, 3),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn occ_proj() {
    let air = air_of(&Mutations::new(), "np-occur-occ-proj");
    occ_case(
        "proj",
        |rows, s| rows_wrap(rows, s, 4),
        Expect::Air(air),
        "shape mismatch",
    );
}

/// A child bit that no row derives: the `app` row claims its argument has no occurrence.
#[test]
fn occ_reads_child_facts() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let e = occ_app_term(&mut rows, slots);
    let mut occ = Occ::new(&mut rows, &slots[..1], 1, 3);
    assert_eq!(occ.derive(&mut rows, e), 1);
    rows.set("np-occur-occ-app", 0, "b1", 0);
    rows.set("np-occur-occ-app", 0, "bit", 0);
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpOcc), "app child bit");
}

/// On generated terms, name lists and ranges, the circuit derives `NpOcc` exactly for
/// con-leche's `nestOcc`, and both checkers accept the derivations.
#[test]
fn occ_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 5;
    let lists: [&[u64]; 3] = [&[], &slots[..1], &slots];
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let names = lists[case % 3];
        let (lo, hi) = [(0, 0), (1, 3), (0, 2), (2, 1)][case / 3 % 4];
        let e = term(&mut seed, &gen, 3);
        let expected = cl::nest_occ(names, lo, hi, &e);
        let id = store(&mut rows, &e);
        let mut occ = Occ::new(&mut rows, names, lo, hi);
        let bit = occ.derive(&mut rows, id);
        assert_eq!(bit, u64::from(expected), "case {case}: {e:?}");
        hits[bit as usize] += 1;
        used.extend(occ.used);
    }
    assert_eq!(used.len(), 10, "every case of nestOcc is reached: {used:?}");
    assert!(hits[0] > 8 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

// `NpOccAny`: `List.any` of `nestOcc` over `xs.drop j`.

/// The rows giving `Get(xs, i) = entries[i]` for every `i`, built front to back; returns `xs`.
fn array_with_gets(rows: &mut Rows, entries: &[u64]) -> u64 {
    let mut prefix = rows.exprs(&[]);
    for (len, &entry) in entries.iter().enumerate() {
        let array = rows.exprs(&entries[..=len]);
        rows.row(
            "get-last",
            &[("a", array), ("p", prefix), ("i", len as u64), ("e", entry)],
        );
        for (i, &e) in entries[..len].iter().enumerate() {
            let fields = [
                ("a", array),
                ("p", prefix),
                ("i", i as u64),
                ("e", e),
                ("tail", entry),
            ];
            rows.row("get-prev", &fields);
        }
        prefix = array;
    }
    prefix
}

/// Add the rows deriving `NpOccAny(xs, names, lo, hi, 0)` for `xs = entries` (and every `j`
/// after 0); return the bit.
fn occ_any(rows: &mut Rows, occ: &mut Occ, entries: &[u64]) -> u64 {
    let xs = array_with_gets(rows, entries);
    let base = [
        ("xs", xs),
        ("names", occ.names),
        ("lo", occ.lo),
        ("hi", occ.hi),
    ];
    let end = [("j", entries.len() as u64)];
    rows.row("np-occur-occany-end", &[&base[..], &end].concat());
    let mut bit = 0;
    for (j, &e) in entries.iter().enumerate().rev() {
        let b0 = occ.derive(rows, e);
        let b1 = bit;
        bit = b0 | b1;
        let step = [
            ("j", j as u64),
            ("e", e),
            ("b0", b0),
            ("b1", b1),
            ("bit", bit),
        ];
        rows.row("np-occur-occany-step", &[&base[..], &step].concat());
    }
    bit
}

#[test]
fn occany_end() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let mut occ = Occ::new(&mut rows, &slots[..1], 0, 1);
    assert_eq!(occ_any(&mut rows, &mut occ, &[]), 0);
    // `xs.drop j = []` also past the end: `j = 3` on a one-entry list.
    let e = rows_fvar(&mut rows, 0);
    let xs = rows.exprs(&[e]);
    let fields = [
        ("xs", xs),
        ("names", occ.names),
        ("lo", 0),
        ("hi", 1),
        ("j", 3),
    ];
    rows.row("np-occur-occany-end", &fields);
    rows.accept(&m);
    // Rejected: `end` claimed at `j = 0` of a one-entry list.
    let (mut rows, slots) = with_inductives();
    let occ = Occ::new(&mut rows, &slots[..1], 0, 1);
    let e = rows_fvar(&mut rows, 0);
    let xs = rows.exprs(&[e]);
    let fields = [
        ("xs", xs),
        ("names", occ.names),
        ("lo", 0),
        ("hi", 1),
        ("j", 0),
    ];
    rows.row("np-occur-occany-end", &fields);
    rows.reject(
        &m,
        "before the end",
        Expect::Bus(Bus::Range12),
        "end inside the list",
    );
}

#[test]
fn occany_step() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let mut occ = Occ::new(&mut rows, &slots[..1], 0, 1);
    let (a, b) = (rows.bvar(0), rows_fvar(&mut rows, 0));
    assert_eq!(occ_any(&mut rows, &mut occ, &[a, b]), 1);
    rows.accept(&m);
    // Rejected: the first step reads entry 1 as entry 0.
    rows.set("np-occur-occany-step", 1, "e", b);
    rows.set("np-occur-occany-step", 1, "b0", 1);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::Get),
        "step at the wrong entry",
    );
    // Rejected: the rest of the list claimed free of occurrences.
    let (mut rows, slots) = with_inductives();
    let mut occ = Occ::new(&mut rows, &slots[..1], 0, 1);
    let (a, b) = (rows.bvar(0), rows_fvar(&mut rows, 0));
    occ_any(&mut rows, &mut occ, &[a, b]);
    rows.set("np-occur-occany-step", 1, "b1", 0);
    rows.set("np-occur-occany-step", 1, "bit", 0);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpOccAny),
        "step drops the rest",
    );
}

/// On generated lists, `NpOccAny(xs, names, lo, hi, 0)` is `xs.any (nestOcc names lo hi)`.
#[test]
fn occany_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 23;
    let mut hits = [0; 2];
    for case in 0..24 {
        let (lo, hi) = [(0, 1), (1, 3), (0, 0)][case % 3];
        let terms: Vec<Cl> = (0..case % 4).map(|_| term(&mut seed, &gen, 2)).collect();
        let expected = terms.iter().any(|e| cl::nest_occ(&slots[..1], lo, hi, e));
        let ids: Vec<_> = terms.iter().map(|e| store(&mut rows, e)).collect();
        let mut occ = Occ::new(&mut rows, &slots[..1], lo, hi);
        let bit = occ_any(&mut rows, &mut occ, &ids);
        assert_eq!(bit, u64::from(expected), "case {case}");
        hits[bit as usize] += 1;
    }
    assert!(hits[0] > 4 && hits[1] > 4, "{hits:?}");
    rows.accept(&m);
}

// `NpMent`: `mentionsAny slots`.

/// Derives `NpMent(e, slots)` facts by the case of `mentionsAny` that applies.
struct Ment {
    slots: Vec<u64>,
    array: u64,
    done: std::collections::BTreeMap<u64, u64>,
    members: BTreeSet<u64>,
    used: BTreeSet<&'static str>,
}

impl Ment {
    fn new(rows: &mut Rows, slots: &[u64]) -> Self {
        let nil = rows.levels(&[]);
        let entries: Vec<_> = slots.iter().map(|&t| rows.cnst(t, nil)).collect();
        Self {
            slots: slots.to_vec(),
            array: rows.exprs(&entries),
            done: Default::default(),
            members: BTreeSet::new(),
            used: BTreeSet::new(),
        }
    }

    fn member(&mut self, rows: &mut Rows, slot: u64) -> u64 {
        if self.members.insert(slot) {
            member(rows, slot, &self.slots.clone());
        }
        u64::from(self.slots.contains(&slot))
    }

    /// Add the rows deriving `NpMent(e, slots) = bit`; return the bit.
    fn derive(&mut self, rows: &mut Rows, e: u64) -> u64 {
        if let Some(&bit) = self.done.get(&e) {
            return bit;
        }
        let node = rows.expr(e).node.clone();
        let mut fields = vec![("e", e), ("slots", self.array)];
        let mut bits = Vec::new();
        let case = match node {
            ExprNode::Const { slot, .. } => {
                bits.push(self.member(rows, slot));
                "const"
            }
            ExprNode::Fvar { ty, .. } => {
                bits.push(self.derive(rows, ty));
                "fvar"
            }
            ExprNode::Proj {
                structure, target, ..
            } => {
                bits.push(self.member(rows, structure));
                bits.push(self.derive(rows, target));
                "proj"
            }
            ExprNode::App { .. }
            | ExprNode::Lam { .. }
            | ExprNode::Pi { .. }
            | ExprNode::Let { .. } => {
                for k in occ_children(&node) {
                    bits.push(self.derive(rows, k));
                }
                match node {
                    ExprNode::App { .. } => "app",
                    ExprNode::Lam { .. } => "lam",
                    ExprNode::Pi { .. } => "pi",
                    _ => "let",
                }
            }
            _ => "leaf",
        };
        let bit = u64::from(bits.contains(&1));
        if case != "leaf" {
            fields.push(("bit", bit));
        }
        if !matches!(case, "const" | "fvar") {
            for (k, &b) in bits.iter().enumerate() {
                fields.push((["b0", "b1", "b2"][k], b));
            }
        }
        self.used.insert(case);
        rows.row(&format!("np-occur-ment-{case}"), &fields);
        self.done.insert(e, bit);
        bit
    }
}

/// Accept the derivation of `NpMent(e, [Nat])` for `e` built by `build`, which must use `case`;
/// then reject it with the conclusion's bit flipped (or, for `leaf`, on a constant).
fn ment_case(case: &str, build: fn(&mut Rows, [u64; 2]) -> u64, refused: Expect, reason: &str) {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let e = build(&mut rows, slots);
    let mut ment = Ment::new(&mut rows, &slots[..1]);
    let bit = ment.derive(&mut rows, e);
    assert!(ment.used.contains(case), "{case}: {:?}", ment.used);
    rows.accept(&m);
    let rule = format!("np-occur-ment-{case}");
    let last = rows
        .certificate()
        .rules
        .iter()
        .filter(|row| row.rule == rule)
        .count()
        - 1;
    if case == "leaf" {
        let other = rows_const(&mut rows, slots[1]);
        rows.set(&rule, last, "e", other);
    } else {
        rows.set(&rule, last, "bit", 1 - bit);
    }
    rows.reject(&m, reason, refused, &format!("{case} flipped"));
}

#[test]
fn ment_const() {
    let bus = || Expect::Bus(Bus::IndMember);
    ment_case(
        "const",
        |rows, [nat, _]| rows_const(rows, nat),
        bus(),
        MISSING,
    );
    ment_case(
        "const",
        |rows, [_, empty]| rows_const(rows, empty),
        bus(),
        MISSING,
    );
}

/// `fvar 0 : Nat`, whose annotation mentions `Nat`.
fn ment_fvar_term(rows: &mut Rows, [nat, _]: [u64; 2]) -> u64 {
    let ty = rows_const(rows, nat);
    rows.fvar(0, ty)
}

#[test]
fn ment_fvar() {
    let bus = Expect::Bus(Bus::NpMent);
    ment_case("fvar", ment_fvar_term, bus, MISSING);
    let bus = Expect::Bus(Bus::NpMent);
    ment_case("fvar", |rows, _| rows_fvar(rows, 0), bus, MISSING);
}

#[test]
fn ment_app() {
    let air = air_of(&Mutations::new(), "np-occur-ment-app");
    ment_case(
        "app",
        |rows, s| rows_wrap(rows, s, 0),
        Expect::Air(air),
        "shape mismatch",
    );
    ment_case(
        "app",
        |rows, s| {
            let (f, a) = (rows.bvar(0), ment_fvar_term(rows, s));
            rows.app(f, a)
        },
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn ment_lam() {
    let air = air_of(&Mutations::new(), "np-occur-ment-lam");
    ment_case(
        "lam",
        |rows, s| rows_wrap(rows, s, 1),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn ment_pi() {
    let air = air_of(&Mutations::new(), "np-occur-ment-pi");
    ment_case(
        "pi",
        |rows, s| rows_wrap(rows, s, 2),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn ment_let() {
    let air = air_of(&Mutations::new(), "np-occur-ment-let");
    ment_case(
        "let",
        |rows, s| rows_wrap(rows, s, 3),
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn ment_proj() {
    let air = air_of(&Mutations::new(), "np-occur-ment-proj");
    // The owner alone mentions `Nat`.
    ment_case(
        "proj",
        |rows, [nat, _]| {
            let t = rows.bvar(0);
            rows.proj(nat, 0, t)
        },
        Expect::Air(air),
        "shape mismatch",
    );
    ment_case(
        "proj",
        |rows, [_, empty]| {
            let t = rows.bvar(0);
            rows.proj(empty, 0, t)
        },
        Expect::Air(air),
        "shape mismatch",
    );
}

#[test]
fn ment_leaf() {
    let air = air_of(&Mutations::new(), "np-occur-ment-leaf");
    for build in [
        (|rows: &mut Rows, _| rows.bvar(0)) as fn(&mut Rows, [u64; 2]) -> u64,
        |rows, _| rows.sort_zero(),
        |rows, _| rows.nat(1),
        |rows, _| string(rows, "a"),
    ] {
        ment_case("leaf", build, Expect::Air(air), "shape mismatch");
    }
}

/// On generated terms and slot lists, the circuit derives `NpMent` exactly for con-leche's
/// `mentionsAnyConst` (the mirror of `mentionsAny`).
#[test]
fn ment_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 31;
    let lists: [&[u64]; 3] = [&[], &slots[..1], &slots[1..]];
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let names = lists[case % 3];
        let e = term(&mut seed, &gen, 3);
        let expected = cl::mentions_any_const(names, &e);
        let id = store(&mut rows, &e);
        let mut ment = Ment::new(&mut rows, names);
        let bit = ment.derive(&mut rows, id);
        assert_eq!(bit, u64::from(expected), "case {case}: {e:?}");
        hits[bit as usize] += 1;
        used.extend(ment.used);
    }
    assert_eq!(
        used.len(),
        8,
        "every case of mentionsAny is reached: {used:?}"
    );
    assert!(hits[0] > 8 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

// `NpPiDomMent`: `piDomainsMention slots`.

/// Add the rows deriving `NpPiDomMent(e, slots)` (and `NpMent` of each domain); return the bit.
fn pdm(rows: &mut Rows, ment: &mut Ment, e: u64) -> u64 {
    let base = [("e", e), ("slots", ment.array)];
    match rows.expr(e).node {
        ExprNode::Pi { domain, body } => {
            let b0 = ment.derive(rows, domain);
            let b1 = pdm(rows, ment, body);
            let bits = [("b0", b0), ("b1", b1), ("bit", b0 | b1)];
            rows.row("np-occur-pdm-pi", &[&base[..], &bits].concat());
            b0 | b1
        }
        _ => {
            rows.row("np-occur-pdm-other", &base);
            0
        }
    }
}

#[test]
fn pdm_pi() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let mut ment = Ment::new(&mut rows, &[nat]);
    let (b, c) = (rows.bvar(0), rows_const(&mut rows, nat));
    // `Π _ : bvar 0, Π _ : Nat, bvar 0`: the second domain mentions `Nat`.
    let inner = rows.pi(c, b);
    let e = rows.pi(b, inner);
    assert_eq!(pdm(&mut rows, &mut ment, e), 1);
    rows.accept(&m);
    // Rejected: the outer row drops the body's mention.
    rows.set("np-occur-pdm-pi", 1, "b1", 0);
    rows.set("np-occur-pdm-pi", 1, "bit", 0);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpPiDomMent),
        "pi drops the body",
    );
    // Rejected: the outer row's bit flipped.
    let (mut rows, [nat, _]) = with_inductives();
    let mut ment = Ment::new(&mut rows, &[nat]);
    let (b, c) = (rows.bvar(0), rows_const(&mut rows, nat));
    let e = rows.pi(c, b);
    assert_eq!(pdm(&mut rows, &mut ment, e), 1);
    rows.set("np-occur-pdm-pi", 0, "bit", 0);
    let air = air_of(&m, "np-occur-pdm-pi");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "pi bit flipped");
}

#[test]
fn pdm_other() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let mut ment = Ment::new(&mut rows, &[nat]);
    // A constant mentioning `Nat` outside any domain: no mention.
    let c = rows_const(&mut rows, nat);
    let lam = rows.lam(c, c);
    assert_eq!(pdm(&mut rows, &mut ment, c), 0);
    assert_eq!(pdm(&mut rows, &mut ment, lam), 0);
    rows.accept(&m);
    // Rejected: `other` on a `pi`.
    let (mut rows, [nat, _]) = with_inductives();
    let ment = Ment::new(&mut rows, &[nat]);
    let b = rows.bvar(0);
    let e = rows.pi(b, b);
    rows.row("np-occur-pdm-other", &[("e", e), ("slots", ment.array)]);
    let air = air_of(&m, "np-occur-pdm-other");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "other on a pi");
}

/// On generated terms, `NpPiDomMent` is con-leche's `piDomsMentionAny` (the mirror of
/// `piDomainsMention`).
#[test]
fn pdm_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 41;
    let mut hits = [0; 2];
    for case in 0..32 {
        let names = if case % 2 == 0 {
            &slots[..1]
        } else {
            &slots[1..]
        };
        // A `pi` telescope of up to three generated domains over a generated body.
        let mut e = term(&mut seed, &gen, 1);
        for _ in 0..case % 4 {
            e = cl::pi(term(&mut seed, &gen, 2), e);
        }
        let expected = vlean_conleche::install::pi_doms_mention_any(names, &e);
        let id = store(&mut rows, &e);
        let mut ment = Ment::new(&mut rows, names);
        let bit = pdm(&mut rows, &mut ment, id);
        assert_eq!(bit, u64::from(expected), "case {case}: {e:?}");
        hits[bit as usize] += 1;
    }
    assert!(hits[0] > 4 && hits[1] > 4, "{hits:?}");
    rows.accept(&m);
}

// `NpPiDomsOcc`: con-leche `Expr.piDomsOcc names lo hi n`.

/// Add the rows deriving `NpPiDomsOcc(e, names, lo, hi, n)` by the case that applies; return the
/// bit.
fn pdo(rows: &mut Rows, occ: &mut Occ, n: u64, e: u64) -> u64 {
    let base = occ.fields(e);
    match (n, rows.expr(e).node.clone()) {
        (0, _) => {
            rows.row("np-occur-pdo-zero", &base);
            0
        }
        (_, ExprNode::Pi { domain, body }) => {
            let b0 = occ.derive(rows, domain);
            let b1 = pdo(rows, occ, n - 1, body);
            let bits = [("n", n), ("b0", b0), ("b1", b1), ("bit", b0 | b1)];
            rows.row("np-occur-pdo-pi", &[&base[..], &bits].concat());
            b0 | b1
        }
        _ => {
            rows.row("np-occur-pdo-short", &[&base[..], &[("n", n)]].concat());
            0
        }
    }
}

/// `Π _ : fvar 1, Π _ : bvar 0, bvar 0`, with an occurrence in its first domain at `[1, 3)`.
fn pdo_term(rows: &mut Rows) -> u64 {
    let (f, b) = (rows_fvar(rows, 1), rows.bvar(0));
    let inner = rows.pi(b, b);
    rows.pi(f, inner)
}

#[test]
fn pdo_zero() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let mut occ = Occ::new(&mut rows, &[nat], 1, 3);
    let e = pdo_term(&mut rows);
    assert_eq!(pdo(&mut rows, &mut occ, 0, e), 0);
    rows.accept(&m);
    // Rejected: the zero case's conclusion read at `n = 1`, where the domain occurs.
    let (mut rows, [nat, _]) = with_inductives();
    let mut occ = Occ::new(&mut rows, &[nat], 1, 3);
    let e = pdo_term(&mut rows);
    let outer = rows.expr(e).node.clone();
    let ExprNode::Pi { domain, body } = outer else {
        unreachable!()
    };
    occ.derive(&mut rows, domain);
    rows.row("np-occur-pdo-zero", &occ.fields(body));
    let fields = [("n", 2), ("b0", 1), ("b1", 0), ("bit", 1)];
    rows.row("np-occur-pdo-pi", &[&occ.fields(e)[..], &fields].concat());
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpPiDomsOcc), "zero at n = 1");
}

/// `pdo-zero`'s `e` is an `Expr` (`piDomsOcc … : Nat → Expr → Bool`): its `expression` field
/// reads the store record in the circuit and in the replay, though the case inspects nothing.
#[test]
fn pdo_zero_reads_e() {
    let m = Mutations::new();
    // Accepted on terms of several kinds.
    let (mut rows, [nat, _]) = with_inductives();
    let mut occ = Occ::new(&mut rows, &[nat], 1, 3);
    let terms = [
        rows.bvar(4),
        rows.sort_zero(),
        rows.nat(1),
        pdo_term(&mut rows),
    ];
    for e in terms {
        assert_eq!(pdo(&mut rows, &mut occ, 0, e), 0);
    }
    let mut traces = rows.accept(&m);
    // The circuit looks up `Expr(e, …)` on the `zero` row (the only rows of the group's trace).
    let id = *super::harness::cell(&m, &mut traces, "np-occur-pdo-zero", 0, "e");
    let (air, _) = m.circuit.locate("np-occur-pdo-zero").unwrap();
    let mut only = vec![None; traces.len()];
    only[air] = traces[air].take();
    let lookups = vlean_prove::kernel::interactions::collect_lookups(&m.vk, &only);
    assert!(
        lookups
            .iter()
            .any(|((bus, message), count)| *bus == Bus::Expr.index()
                && message.first() == Some(&id)
                && *count != F::ZERO),
        "no Expr(e) lookup on pdo-zero"
    );
    // The replay refuses an `e` that is no expression id (the prover cannot even renumber it).
    let (mut rows, [nat, _]) = with_inductives();
    let occ = Occ::new(&mut rows, &[nat], 1, 3);
    let missing = rows.bvar(0) + 4096 * 4;
    rows.row("np-occur-pdo-zero", &occ.fields(missing));
    assert!(vlean_refcheck::check_assuming(rows.certificate(), &[]).is_err());
}

#[test]
fn pdo_pi() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let mut occ = Occ::new(&mut rows, &[nat], 1, 3);
    let e = pdo_term(&mut rows);
    assert_eq!(pdo(&mut rows, &mut occ, 3, e), 1);
    rows.accept(&m);
    // Rejected: the outermost row's bit flipped.
    let last = 1;
    rows.set("np-occur-pdo-pi", last, "bit", 0);
    let air = air_of(&m, "np-occur-pdo-pi");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "pi bit flipped");
    // Rejected: `pi` at `n = 0`.
    let (mut rows, [nat, _]) = with_inductives();
    let mut occ = Occ::new(&mut rows, &[nat], 1, 3);
    let b = rows.bvar(0);
    let e = rows.pi(b, b);
    occ.derive(&mut rows, b);
    pdo(&mut rows, &mut occ, 0, b);
    // The body's fact at `n - 1` wraps around in the field; claim it at `n = 0` directly.
    let fields = [("n", 0), ("b0", 0), ("b1", 0), ("bit", 0)];
    rows.row("np-occur-pdo-pi", &[&occ.fields(e)[..], &fields].concat());
    rows.assume(Bus::NpPiDomsOcc, &[b, occ.names, 1, 3, 15 << 27, 0]);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "pi at n = 0",
    );
}

#[test]
fn pdo_short() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let mut occ = Occ::new(&mut rows, &[nat], 1, 3);
    let e = pdo_term(&mut rows);
    assert_eq!(pdo(&mut rows, &mut occ, 4, e), 1);
    rows.accept(&m);
    // Rejected: `short` on a `pi`.
    let (mut rows, [nat, _]) = with_inductives();
    let occ = Occ::new(&mut rows, &[nat], 1, 3);
    let e = pdo_term(&mut rows);
    rows.row(
        "np-occur-pdo-short",
        &[&occ.fields(e)[..], &[("n", 1)]].concat(),
    );
    let air = air_of(&m, "np-occur-pdo-short");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "short on a pi");
    // Rejected: `short` at `n = 0`.
    let (mut rows, [nat, _]) = with_inductives();
    let occ = Occ::new(&mut rows, &[nat], 1, 3);
    let b = rows.bvar(0);
    rows.row(
        "np-occur-pdo-short",
        &[&occ.fields(b)[..], &[("n", 0)]].concat(),
    );
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "short at n = 0",
    );
}

/// On generated telescopes and counts, `NpPiDomsOcc` is con-leche's `piDomsOcc`.
#[test]
fn pdo_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 43;
    let mut hits = [0; 2];
    for case in 0..32 {
        let (lo, hi) = [(0, 1), (1, 3)][case % 2];
        let mut e = term(&mut seed, &gen, 1);
        for _ in 0..case % 4 {
            e = cl::pi(term(&mut seed, &gen, 2), e);
        }
        let count = (case / 4 % 5) as u64;
        let expected = vlean_conleche::positivity::pi_doms_occ(&slots[..1], lo, hi, count, &e);
        let id = store(&mut rows, &e);
        let mut occ = Occ::new(&mut rows, &slots[..1], lo, hi);
        let bit = pdo(&mut rows, &mut occ, count, id);
        assert_eq!(bit, u64::from(expected), "case {case}: {e:?}");
        hits[bit as usize] += 1;
    }
    assert!(hits[0] > 4 && hits[1] > 4, "{hits:?}");
    rows.accept(&m);
}

// `NpBOcc`: con-leche `Expr.hasLooseBVarB i e`.

/// Add the rows deriving `NpBOcc(e, i)` by the case of `hasLooseBVarB` that applies (`skip`
/// whenever `lbr(e) ≤ i`); return the bit and record the case in `used`.
fn bocc(rows: &mut Rows, used: &mut BTreeSet<&'static str>, e: u64, i: u64) -> u64 {
    let mut fields = vec![("e", e), ("i", i)];
    if rows.expr(e).lbr <= i {
        used.insert("skip");
        rows.row("np-occur-bocc-skip", &fields);
        return 0;
    }
    let node = rows.expr(e).node.clone();
    let (case, bit) = match node {
        ExprNode::Bvar { index } => ("bvar", u64::from(index == i)),
        ref compound => {
            let kids = occ_children(compound);
            let binder = matches!(
                compound,
                ExprNode::Lam { .. } | ExprNode::Pi { .. } | ExprNode::Let { .. }
            );
            let count = kids.len();
            let mut any = 0;
            for (k, child) in kids.into_iter().enumerate() {
                let depth = if binder && k + 1 == count { i + 1 } else { i };
                let b = bocc(rows, used, child, depth);
                fields.push((["b0", "b1", "b2"][k], b));
                any |= b;
            }
            let case = match compound {
                ExprNode::App { .. } => "app",
                ExprNode::Lam { .. } => "lam",
                ExprNode::Pi { .. } => "pi",
                ExprNode::Let { .. } => "let",
                _ => "proj",
            };
            (case, any)
        }
    };
    fields.push(("bit", bit));
    used.insert(case);
    rows.row(&format!("np-occur-bocc-{case}"), &fields);
    bit
}

/// Accept the derivation of `NpBOcc(e, 1)` for `e` built by `build`, which must use `case`;
/// then reject it with the root's bit flipped.
fn bocc_case(case: &str, build: fn(&mut Rows, [u64; 2]) -> u64) {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let e = build(&mut rows, slots);
    let mut used = BTreeSet::new();
    let bit = bocc(&mut rows, &mut used, e, 1);
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    let rule = format!("np-occur-bocc-{case}");
    let last = rows
        .certificate()
        .rules
        .iter()
        .filter(|row| row.rule == rule)
        .count()
        - 1;
    rows.set(&rule, last, "bit", 1 - bit);
    let air = Expect::Air(air_of(&m, &rule));
    rows.reject(&m, "shape mismatch", air, &format!("{case} flipped"));
}

/// The arm `case` attempted on `e` at `i = lbr(e)`: the definition answers by its first test,
/// so the arm is refused at its `lbr(e) > i` guard (its children's facts are given).
fn bocc_after_skip(case: &str, e: impl FnOnce(&mut Rows) -> u64) {
    let m = Mutations::new();
    let (mut rows, _) = with_inductives();
    let e = e(&mut rows);
    let i = rows.expr(e).lbr;
    let mut fields = vec![("e", e), ("i", i)];
    if case == "bvar" {
        fields.push(("bit", 0));
    }
    if occ_case_compound(case) {
        let node = rows.expr(e).node.clone();
        for (k, child) in occ_children(&node).into_iter().enumerate() {
            let under = !matches!(node, ExprNode::App { .. } | ExprNode::Proj { .. })
                && k + 1 == occ_children(&node).len();
            let b = bocc(&mut rows, &mut BTreeSet::new(), child, i + u64::from(under));
            fields.push((["b0", "b1", "b2"][k], b));
        }
        fields.push(("bit", 0));
    }
    rows.row(&format!("np-occur-bocc-{case}"), &fields);
    let label = format!("{case} past the skip");
    rows.reject(
        &m,
        "no loose bound variable",
        Expect::Bus(Bus::Range12),
        &label,
    );
}

fn occ_case_compound(case: &str) -> bool {
    matches!(case, "app" | "lam" | "pi" | "let" | "proj")
}

#[test]
fn bocc_skip() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let mut used = BTreeSet::new();
    let b0 = rows.bvar(0);
    let lam = rows.lam(b0, b0);
    let c = rows_const(&mut rows, nat);
    assert_eq!(bocc(&mut rows, &mut used, b0, 1), 0);
    assert_eq!(bocc(&mut rows, &mut used, lam, 1), 0);
    assert_eq!(bocc(&mut rows, &mut used, c, 0), 0);
    assert_eq!(used, ["skip"].into());
    rows.accept(&m);
    // Rejected: `skip` on `bvar 1` at `i = 1`.
    let mut rows = Rows::new();
    let b1 = rows.bvar(1);
    rows.row("np-occur-bocc-skip", &[("e", b1), ("i", 1)]);
    rows.reject(
        &m,
        "at or above i",
        Expect::Bus(Bus::Range12),
        "skip on bvar 1",
    );
}

#[test]
fn bocc_bvar() {
    bocc_case("bvar", |rows, _| rows.bvar(1));
    bocc_case("bvar", |rows, _| rows.bvar(2));
    bocc_after_skip("bvar", |rows| rows.bvar(0));
}

/// The leaf arms `fvar`, `sort`, `const` and `lit` follow the skip test, which every such node
/// passes (`lbr = 0`): they are unreachable, and only refused controls exist.
#[test]
fn bocc_fvar() {
    bocc_after_skip("fvar", |rows| rows_fvar(rows, 1));
    // The arm on another kind is refused by its shape too.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let b = rows.bvar(2);
    rows.row("np-occur-bocc-fvar", &[("e", b), ("i", 0)]);
    let air = Expect::Air(air_of(&m, "np-occur-bocc-fvar"));
    rows.reject(&m, "shape mismatch", air, "fvar arm on a bvar");
}

#[test]
fn bocc_sort() {
    bocc_after_skip("sort", |rows| rows.sort_zero());
}

#[test]
fn bocc_const() {
    bocc_after_skip("const", |rows| {
        let nil = rows.levels(&[]);
        rows.cnst(0, nil)
    });
}

#[test]
fn bocc_lit() {
    bocc_after_skip("lit", |rows| rows.nat(1));
    bocc_after_skip("lit", |rows| string(rows, "b"));
}

#[test]
fn bocc_app() {
    bocc_case("app", |rows, _| {
        let (f, a) = (rows.bvar(2), rows.bvar(1));
        rows.app(f, a)
    });
    bocc_after_skip("app", |rows| {
        let s = rows.sort_zero();
        rows.app(s, s)
    });
}

/// `λ _ : bvar 0, bvar 2` (or `Π`, or `let _ : bvar 0 := bvar 0; bvar 2`): at `i = 1` only the
/// body, read at `i + 1 = 2`, has the variable.
fn bocc_binder(rows: &mut Rows, kind: u8) -> u64 {
    let (t, b) = (rows.bvar(0), rows.bvar(2));
    match kind {
        1 => rows.lam(t, b),
        2 => rows.pi(t, b),
        _ => rows.let_(t, t, b),
    }
}

#[test]
fn bocc_lam() {
    bocc_case("lam", |rows, _| bocc_binder(rows, 1));
    // Rejected: the body read at `i` instead of `i + 1`.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = bocc_binder(&mut rows, 1);
    let (t, b) = (rows.bvar(0), rows.bvar(2));
    let mut used = BTreeSet::new();
    bocc(&mut rows, &mut used, t, 1);
    bocc(&mut rows, &mut used, b, 1);
    let fields = [("e", e), ("i", 1), ("b0", 0), ("b1", 0), ("bit", 0)];
    rows.row("np-occur-bocc-lam", &fields);
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpBOcc), "lam body at i");
}

#[test]
fn bocc_pi() {
    bocc_case("pi", |rows, _| bocc_binder(rows, 2));
}

#[test]
fn bocc_let() {
    bocc_case("let", |rows, _| bocc_binder(rows, 3));
}

#[test]
fn bocc_proj() {
    bocc_case("proj", |rows, [nat, _]| {
        let t = rows.bvar(1);
        rows.proj(nat, 0, t)
    });
}

/// On generated terms and indices, `NpBOcc` is con-leche's `hasLooseBVarB`.
#[test]
fn bocc_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 47;
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let i = (case % 4) as u64;
        let e = term(&mut seed, &gen, 3);
        let expected = cl::has_loose_bvar_b(i, &e);
        let id = store(&mut rows, &e);
        let bit = bocc(&mut rows, &mut used, id, i);
        assert_eq!(bit, u64::from(expected), "case {case}: {e:?}");
        hits[bit as usize] += 1;
    }
    let reachable = ["skip", "bvar", "app", "lam", "pi", "let", "proj"];
    assert_eq!(used, reachable.into(), "every reachable case is reached");
    assert!(hits[0] > 8 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

// `NpDepth`: con-leche `Expr.depth`.

/// Add the rows deriving `NpDepth(e)`; return the depth and record the case in `used`.
fn depth(rows: &mut Rows, used: &mut BTreeSet<&'static str>, e: u64) -> u64 {
    let node = rows.expr(e).node.clone();
    let case = match node {
        ExprNode::App { .. } => "app",
        ExprNode::Lam { .. } => "lam",
        ExprNode::Pi { .. } => "pi",
        ExprNode::Let { .. } => "let",
        ExprNode::Proj { .. } => "proj",
        _ => {
            used.insert("leaf");
            rows.row("np-occur-depth-leaf", &[("e", e)]);
            return 1;
        }
    };
    let mut fields = vec![("e", e)];
    let mut deepest = 0;
    for (k, child) in occ_children(&node).into_iter().enumerate() {
        let d = depth(rows, used, child);
        fields.push((["n0", "n1", "n2"][k], d));
        deepest = deepest.max(d);
    }
    fields.push(("n", deepest + 1));
    used.insert(case);
    rows.row(&format!("np-occur-depth-{case}"), &fields);
    deepest + 1
}

/// Accept the derivation of `NpDepth(e)` for `e` built by `build`, which must use `case`; then
/// reject it with the root's depth off by one (or, for `leaf`, on an application).
fn depth_case(case: &str, build: fn(&mut Rows, [u64; 2]) -> u64) {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let e = build(&mut rows, slots);
    let mut used = BTreeSet::new();
    let n = depth(&mut rows, &mut used, e);
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    let rule = format!("np-occur-depth-{case}");
    let last = rows
        .certificate()
        .rules
        .iter()
        .filter(|row| row.rule == rule)
        .count()
        - 1;
    if case == "leaf" {
        let b = rows.bvar(0);
        let other = rows.app(b, b);
        rows.set(&rule, last, "e", other);
    } else {
        rows.set(&rule, last, "n", n + 1);
    }
    let air = air_of(&m, &rule);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        &format!("{case} off by one"),
    );
}

/// `(λ _ : bvar 0, bvar 0) (bvar 0)`: the deeper child is the function.
fn depth_unbalanced(rows: &mut Rows) -> u64 {
    let b = rows.bvar(0);
    let f = rows.lam(b, b);
    rows.app(f, b)
}

#[test]
fn depth_app() {
    depth_case("app", |rows, _| depth_unbalanced(rows));
    depth_case("app", |rows, _| {
        let (b, f) = (rows.bvar(0), depth_unbalanced(rows));
        rows.app(b, f)
    });
}

#[test]
fn depth_lam() {
    depth_case("lam", |rows, _| {
        let (b, f) = (rows.bvar(0), depth_unbalanced(rows));
        rows.lam(f, b)
    });
}

#[test]
fn depth_pi() {
    depth_case("pi", |rows, _| {
        let (b, f) = (rows.bvar(0), depth_unbalanced(rows));
        rows.pi(b, f)
    });
}

#[test]
fn depth_let() {
    depth_case("let", |rows, _| {
        let (b, f) = (rows.bvar(0), depth_unbalanced(rows));
        rows.let_(b, f, b)
    });
}

#[test]
fn depth_proj() {
    depth_case("proj", |rows, s| rows_wrap(rows, s, 4));
}

#[test]
fn depth_leaf() {
    // An `fvar`'s annotation is not descended.
    depth_case("leaf", |rows, _| {
        let ty = depth_unbalanced(rows);
        let ty = rows.pi(ty, ty);
        rows_fvar_typed(rows, ty)
    });
    depth_case("leaf", |rows, [nat, _]| rows_const(rows, nat));
}

/// `fvar 0 : ty` for a closed `ty` (bound variables are closed here by a `Π` over `Sort 0`).
fn rows_fvar_typed(rows: &mut Rows, body: u64) -> u64 {
    let s = rows.sort_zero();
    let mut ty = body;
    for _ in 0..rows.expr(body).lbr {
        ty = rows.pi(s, ty);
    }
    rows.fvar(0, ty)
}

/// Rejected: a child depth no row derives.
#[test]
fn depth_reads_child_facts() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = depth_unbalanced(&mut rows);
    depth(&mut rows, &mut BTreeSet::new(), e);
    rows.set("np-occur-depth-app", 0, "n0", 1);
    rows.set("np-occur-depth-app", 0, "n", 2);
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpDepth), "app child depth");
}

/// On generated terms, `NpDepth` is con-leche's `Expr.depth`.
#[test]
fn depth_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 53;
    let mut used = BTreeSet::new();
    for case in 0..32 {
        let e = term(&mut seed, &gen, 4);
        let expected = cl::depth(&e);
        let id = store(&mut rows, &e);
        assert_eq!(
            depth(&mut rows, &mut used, id),
            expected,
            "case {case}: {e:?}"
        );
    }
    assert_eq!(
        used.len(),
        6,
        "every case of Expr.depth is reached: {used:?}"
    );
    rows.accept(&m);
}

// `NpWsc`: con-leche `WScoped d e`.

/// Add the rows of the structural derivation of `NpWsc(e, d)`, also where a variable is out of
/// scope (its `fvar` row then fails); return whether `e` is well scoped.
fn wsc(rows: &mut Rows, used: &mut BTreeSet<&'static str>, e: u64, d: u64) -> bool {
    let node = rows.expr(e).node.clone();
    let (case, ok) = match node {
        ExprNode::Fvar { level, ty } => {
            let annotation = wsc(rows, used, ty, level);
            ("fvar", level < d && annotation)
        }
        ExprNode::App { .. }
        | ExprNode::Lam { .. }
        | ExprNode::Pi { .. }
        | ExprNode::Let { .. }
        | ExprNode::Proj { .. } => {
            let mut ok = true;
            for child in occ_children(&node) {
                ok &= wsc(rows, used, child, d);
            }
            let case = match node {
                ExprNode::App { .. } => "app",
                ExprNode::Lam { .. } => "lam",
                ExprNode::Pi { .. } => "pi",
                ExprNode::Let { .. } => "let",
                _ => "proj",
            };
            (case, ok)
        }
        ExprNode::Bvar { .. } => ("bvar", true),
        ExprNode::Sort { .. } => ("sort", true),
        ExprNode::Const { .. } => ("const", true),
        ExprNode::Nat { .. } | ExprNode::Str { .. } => ("lit", true),
    };
    used.insert(case);
    rows.row(&format!("np-occur-wsc-{case}"), &[("e", e), ("d", d)]);
    ok
}

/// Accept `NpWsc(e, 2)` for `e` built by `build`, which must use `case`; then refuse the same
/// derivation at `d = 0`, where the term's `fvar 1` is out of scope.
fn wsc_case(case: &str, build: fn(&mut Rows, u64) -> u64) {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let e = build(&mut rows, nat);
    let mut used = BTreeSet::new();
    assert!(wsc(&mut rows, &mut used, e, 2));
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    let (mut rows, [nat, _]) = with_inductives();
    let e = build(&mut rows, nat);
    assert!(!wsc(&mut rows, &mut BTreeSet::new(), e, 0));
    rows.reject(
        &m,
        "out of scope",
        Expect::Bus(Bus::Range12),
        &format!("{case} at 0"),
    );
}

#[test]
fn wsc_fvar() {
    wsc_case("fvar", |rows, _| rows_fvar(rows, 1));
    // Rejected: the annotation is scoped at `d` only, not at the variable's index.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let ty = rows_fvar(&mut rows, 0);
    let e = rows.fvar(1, ty);
    wsc(&mut rows, &mut BTreeSet::new(), ty, 2);
    rows.row("np-occur-wsc-fvar", &[("e", e), ("d", 2)]);
    rows.reject(&m, MISSING, Expect::Bus(Bus::NpWsc), "annotation at d");
}

#[test]
fn wsc_app() {
    wsc_case("app", |rows, _| {
        let (f, a) = (rows.bvar(0), rows_fvar(rows, 1));
        rows.app(f, a)
    });
}

#[test]
fn wsc_lam() {
    wsc_case("lam", |rows, _| {
        let (t, b) = (rows_fvar(rows, 1), rows.bvar(0));
        rows.lam(t, b)
    });
}

#[test]
fn wsc_pi() {
    wsc_case("pi", |rows, _| {
        let (t, b) = (rows.bvar(0), rows_fvar(rows, 1));
        rows.pi(t, b)
    });
}

#[test]
fn wsc_let() {
    wsc_case("let", |rows, _| {
        let (t, b) = (rows.bvar(0), rows_fvar(rows, 1));
        rows.let_(t, b, t)
    });
}

#[test]
fn wsc_proj() {
    wsc_case("proj", |rows, nat| {
        let t = rows_fvar(rows, 1);
        rows.proj(nat, 0, t)
    });
}

/// Accept the leaf alternative `case` on `e` at `d = 0`; refuse it on an `fvar` and on a
/// node of another leaf kind.
fn wsc_leaf_case(case: &str, e: fn(&mut Rows, u64) -> u64, other: fn(&mut Rows) -> u64) {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let e = e(&mut rows, nat);
    let mut used = BTreeSet::new();
    assert!(wsc(&mut rows, &mut used, e, 0));
    assert_eq!(used, [case].into());
    rows.accept(&m);
    let rule = format!("np-occur-wsc-{case}");
    let air = air_of(&m, &rule);
    for (label, build) in [
        (
            "an fvar",
            (|rows: &mut Rows| rows_fvar(rows, 1)) as fn(&mut Rows) -> u64,
        ),
        ("another leaf", other),
    ] {
        let mut rows = Rows::new();
        let x = build(&mut rows);
        rows.row(&rule, &[("e", x), ("d", 0)]);
        rows.reject(
            &m,
            "shape mismatch",
            Expect::Air(air),
            &format!("{case} on {label}"),
        );
    }
}

#[test]
fn wsc_bvar() {
    wsc_leaf_case("bvar", |rows, _| rows.bvar(3), |rows| rows.sort_zero());
}

#[test]
fn wsc_sort() {
    wsc_leaf_case("sort", |rows, _| rows.sort_zero(), |rows| rows.nat(0));
}

#[test]
fn wsc_const() {
    wsc_leaf_case("const", rows_const, |rows| rows.bvar(0));
}

#[test]
fn wsc_lit() {
    wsc_leaf_case("lit", |rows, _| rows.nat(2), |rows| rows.bvar(0));
    wsc_leaf_case("lit", |rows, _| string(rows, "x"), |rows| rows.sort_zero());
}

/// On generated terms and depths, `NpWsc(e, d)` is derivable exactly when con-leche's
/// `wscopedB d e` (the `Bool` form of `WScoped`) holds: the true cases are accepted together,
/// and each false case's structural derivation is refused at its out-of-scope variable.
#[test]
fn wsc_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 59;
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let d = (case % 4) as u64;
        let e = term(&mut seed, &gen, 3);
        let expected = cl::wscoped_b(d, &e);
        hits[usize::from(expected)] += 1;
        if expected {
            let id = store(&mut rows, &e);
            assert!(wsc(&mut rows, &mut used, id, d), "case {case}: {e:?}");
        } else {
            let (mut bad, _) = with_inductives();
            let id = store(&mut bad, &e);
            assert!(!wsc(&mut bad, &mut used, id, d), "case {case}: {e:?}");
            bad.reject(
                &m,
                "out of scope",
                Expect::Bus(Bus::Range12),
                &format!("case {case}"),
            );
        }
    }
    assert_eq!(used.len(), 10, "every case of WScoped is reached: {used:?}");
    assert!(hits[0] > 8 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

// `NpWscA`: `WScoped d` over `xs.drop j`.

/// Add the rows of the derivation of `NpWscA(xs, d, 0)` for `xs = entries` (refused where an
/// entry is out of scope); return whether every entry is well scoped.
fn wsc_all(rows: &mut Rows, entries: &[u64], d: u64) -> bool {
    let xs = array_with_gets(rows, entries);
    let end = entries.len() as u64;
    rows.row("np-occur-wsca-end", &[("xs", xs), ("d", d), ("j", end)]);
    let mut ok = true;
    for (j, &e) in entries.iter().enumerate().rev() {
        ok &= wsc(rows, &mut BTreeSet::new(), e, d);
        let fields = [("xs", xs), ("d", d), ("j", j as u64), ("e", e)];
        rows.row("np-occur-wsca-step", &fields);
    }
    ok
}

#[test]
fn wsca_end() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert!(wsc_all(&mut rows, &[], 0));
    // `xs.drop j = []` also past the end: `j = 2` on a one-entry list.
    let e = rows.bvar(0);
    let xs = rows.exprs(&[e]);
    rows.row("np-occur-wsca-end", &[("xs", xs), ("d", 0), ("j", 2)]);
    rows.accept(&m);
    // Rejected: `end` at `j = 0` of a one-entry list.
    let mut rows = Rows::new();
    let e = rows.bvar(0);
    let xs = rows.exprs(&[e]);
    rows.row("np-occur-wsca-end", &[("xs", xs), ("d", 0), ("j", 0)]);
    rows.reject(
        &m,
        "before the end",
        Expect::Bus(Bus::Range12),
        "end inside the list",
    );
}

#[test]
fn wsca_step() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (a, b) = (rows.bvar(0), rows_fvar(&mut rows, 1));
    assert!(wsc_all(&mut rows, &[a, b], 2));
    rows.accept(&m);
    // Rejected: `fvar 1` out of scope at `d = 1`.
    let mut rows = Rows::new();
    let (a, b) = (rows.bvar(0), rows_fvar(&mut rows, 1));
    assert!(!wsc_all(&mut rows, &[a, b], 1));
    rows.reject(
        &m,
        "out of scope",
        Expect::Bus(Bus::Range12),
        "step out of scope",
    );
    // Rejected: the step skips its entry (reads entry 1 at `j = 0`).
    let mut rows = Rows::new();
    let (a, b) = (rows_fvar(&mut rows, 1), rows.bvar(0));
    wsc_all(&mut rows, &[a, b], 2);
    rows.set("np-occur-wsca-step", 1, "e", b);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::Get),
        "step at the wrong entry",
    );
}

/// On generated lists, `NpWscA(xs, d, 0)` is derivable exactly when every entry is
/// `wscopedB d`.
#[test]
fn wsca_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 61;
    let mut hits = [0; 2];
    for case in 0..24 {
        let d = (case % 3) as u64;
        let terms: Vec<Cl> = (0..case % 4).map(|_| term(&mut seed, &gen, 2)).collect();
        let expected = terms.iter().all(|e| cl::wscoped_b(d, e));
        hits[usize::from(expected)] += 1;
        if expected {
            let ids: Vec<_> = terms.iter().map(|e| store(&mut rows, e)).collect();
            assert!(wsc_all(&mut rows, &ids, d), "case {case}");
        } else {
            let (mut bad, _) = with_inductives();
            let ids: Vec<_> = terms.iter().map(|e| store(&mut bad, e)).collect();
            assert!(!wsc_all(&mut bad, &ids, d), "case {case}");
            bad.reject(
                &m,
                "out of scope",
                Expect::Bus(Bus::Range12),
                &format!("case {case}"),
            );
        }
    }
    assert!(hits[0] > 4 && hits[1] > 4, "{hits:?}");
    rows.accept(&m);
}

// `NpLvIn`: con-leche `Level.allParamsDefined` at the positional range `[lo, hi)`.

/// Store `l` and add the rows of the structural derivation of `NpLvIn(l, lo, hi)`, also where a
/// parameter is outside the range (its `param` row then fails); return the id and whether every
/// parameter is in `[lo, hi)`.
fn lv_in(
    rows: &mut Rows,
    used: &mut BTreeSet<&'static str>,
    l: &ClLevel,
    (lo, hi): (u64, u64),
) -> (u64, bool) {
    let (case, ok) = match l {
        ClLevel::Zero => ("zero", true),
        ClLevel::Succ(x) => ("succ", lv_in(rows, used, x, (lo, hi)).1),
        ClLevel::Max(x, y) | ClLevel::IMax(x, y) => {
            let a = lv_in(rows, used, x, (lo, hi)).1;
            let b = lv_in(rows, used, y, (lo, hi)).1;
            let case = if matches!(l, ClLevel::Max(..)) {
                "max"
            } else {
                "imax"
            };
            (case, a && b)
        }
        ClLevel::Param(i) => ("param", lo <= *i && *i < hi),
    };
    let id = store_level(rows, l);
    used.insert(case);
    rows.row(
        &format!("np-occur-lvlow-{case}"),
        &[("l", id), ("lo", lo), ("hi", hi)],
    );
    (id, ok)
}

/// Accept `NpLvIn(l, 1, 3)` for `l` (which must use `case`); then refuse it at `[2, 3)`, where
/// `l`'s parameter 1 is below the range, and at `[0, 1)`, where it is above.
fn lvlow_case(case: &str, l: ClLevel) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut used = BTreeSet::new();
    assert!(lv_in(&mut rows, &mut used, &l, (1, 3)).1);
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    for range in [(2, 3), (0, 1)] {
        let mut rows = Rows::new();
        assert!(!lv_in(&mut rows, &mut BTreeSet::new(), &l, range).1);
        let label = format!("{case} at {range:?}");
        rows.reject(&m, "outside lo..hi", Expect::Bus(Bus::Range12), &label);
    }
}

fn p1() -> ClLevel {
    ClLevel::Param(1)
}

#[test]
fn lvlow_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert!(lv_in(&mut rows, &mut BTreeSet::new(), &ClLevel::Zero, (5, 5)).1);
    rows.accept(&m);
    // Rejected: `zero` on `param 1`.
    let mut rows = Rows::new();
    let l = rows.param(1);
    rows.row("np-occur-lvlow-zero", &[("l", l), ("lo", 0), ("hi", 2)]);
    let air = air_of(&m, "np-occur-lvlow-zero");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "zero on a param");
}

#[test]
fn lvlow_succ() {
    lvlow_case("succ", vlean_conleche::level::succ(p1()));
}

#[test]
fn lvlow_max() {
    lvlow_case("max", ClLevel::Max(Box::new(ClLevel::Zero), Box::new(p1())));
    lvlow_case(
        "max",
        ClLevel::Max(Box::new(p1()), Box::new(ClLevel::Param(2))),
    );
}

#[test]
fn lvlow_imax() {
    lvlow_case(
        "imax",
        ClLevel::IMax(Box::new(p1()), Box::new(ClLevel::Zero)),
    );
}

#[test]
fn lvlow_param() {
    lvlow_case("param", p1());
    // Rejected: `param` read on a `succ`.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let p = rows.param(1);
    let l = rows.succ(p);
    rows.row("np-occur-lvlow-param", &[("l", l), ("lo", 0), ("hi", 2)]);
    let air = air_of(&m, "np-occur-lvlow-param");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "param on a succ");
}

/// A small level from the seed.
fn gen_level(seed: &mut u64, depth: u32) -> ClLevel {
    let r = next(seed);
    let pick = if depth == 0 { r % 2 } else { r % 5 };
    let child = |seed: &mut u64| Box::new(gen_level(seed, depth - 1));
    match pick {
        0 => ClLevel::Zero,
        1 => ClLevel::Param((r >> 8) % 3),
        2 => ClLevel::Succ(child(seed)),
        3 => ClLevel::Max(child(seed), child(seed)),
        _ => ClLevel::IMax(child(seed), child(seed)),
    }
}

/// The ranges of the generated comparisons: formals at `L = 1` and recursor formals.
const RANGES: [(u64, u64); 4] = [(0, 3), (1, 3), (0, 2), (1, 2)];

/// On generated levels, `NpLvIn(l, lo, hi)` is derivable exactly when con-leche's
/// `allParamsDefined` holds at the formals `[lo, hi)`: the true cases are accepted together,
/// each false case is refused at a parameter outside the range.
#[test]
fn lvlow_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 67;
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..40 {
        let (lo, hi) = RANGES[case % 4];
        let l = gen_level(&mut seed, 3);
        let formals: Vec<u64> = (lo..hi).collect();
        let expected = vlean_conleche::level::all_params_defined(&formals, &l);
        hits[usize::from(expected)] += 1;
        if expected {
            assert!(
                lv_in(&mut rows, &mut used, &l, (lo, hi)).1,
                "case {case}: {l:?}"
            );
        } else {
            let mut bad = Rows::new();
            assert!(
                !lv_in(&mut bad, &mut used, &l, (lo, hi)).1,
                "case {case}: {l:?}"
            );
            bad.reject(
                &m,
                "outside lo..hi",
                Expect::Bus(Bus::Range12),
                &format!("case {case}"),
            );
        }
    }
    assert_eq!(
        used.len(),
        5,
        "every case of allParamsDefined is reached: {used:?}"
    );
    assert!(hits[0] > 6 && hits[1] > 6, "{hits:?}");
    rows.accept(&m);
}

// `NpLvInA`: core `List.all` of `Level.allParamsDefined`, by `[]` and `a :: as`.

/// Add the rows deriving `LConcat(a, b) = out` (family `level`) for the level arrays with
/// entries `a` and `b`; return `out`.
fn lconcat(rows: &mut Rows, a: &[u64], b: &[u64]) -> u64 {
    let (left, right) = (rows.levels(a), rows.levels(b));
    match b.split_last() {
        None => {
            rows.row("np-level-lconcat-nil", &[("a", left), ("b", right)]);
            left
        }
        Some((&x, prefix)) => {
            let q = lconcat(rows, a, prefix);
            let p = rows.levels(prefix);
            let out = rows.levels(&[a, b].concat());
            let fields = [
                ("a", left),
                ("b", right),
                ("p", p),
                ("q", q),
                ("out", out),
                ("x", x),
            ];
            rows.row("np-level-lconcat-snoc", &fields);
            out
        }
    }
}

/// Store `us` and add the rows deriving `NpLvInA(us, lo, hi)` (and each entry's `NpLvIn`, refused
/// where a parameter is outside the range); return the id and whether every entry is in range.
fn lv_in_a(rows: &mut Rows, us: &[ClLevel], range: (u64, u64)) -> (u64, bool) {
    let (lo, hi) = range;
    let Some((a, rest)) = us.split_first() else {
        let nil = rows.levels(&[]);
        rows.row(
            "np-occur-lvlowa-nil",
            &[("us", nil), ("lo", lo), ("hi", hi)],
        );
        return (nil, true);
    };
    let (a, head) = lv_in(rows, &mut BTreeSet::new(), a, range);
    let (tail, ok) = lv_in_a(rows, rest, range);
    let ids: Vec<_> = us.iter().map(|u| store_level(rows, u)).collect();
    let id = lconcat(rows, &ids[..1], &ids[1..]);
    let (nil, single) = (rows.levels(&[]), rows.levels(&[a]));
    let fields = [
        ("us", id),
        ("lo", lo),
        ("hi", hi),
        ("nil", nil),
        ("single", single),
        ("a", a),
        ("rest", tail),
    ];
    rows.row("np-occur-lvlowa-cons", &fields);
    (id, head && ok)
}

#[test]
fn lvlowa_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert!(lv_in_a(&mut rows, &[], (4, 4)).1);
    rows.accept(&m);
    // Rejected: `nil` on `[param 0]`.
    let mut rows = Rows::new();
    let p = rows.param(0);
    let us = rows.levels(&[p]);
    rows.row("np-occur-lvlowa-nil", &[("us", us), ("lo", 1), ("hi", 2)]);
    let air = air_of(&m, "np-occur-lvlowa-nil");
    rows.reject(&m, "nonempty", Expect::Air(air), "nil on a nonempty list");
}

#[test]
fn lvlowa_cons() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let us = [
        ClLevel::Zero,
        p1(),
        vlean_conleche::level::succ(ClLevel::Param(2)),
    ];
    assert!(lv_in_a(&mut rows, &us, (0, 3)).1);
    rows.accept(&m);
    // Rejected: the last entry's parameter 2 is outside `[0, 2)`.
    let mut rows = Rows::new();
    assert!(!lv_in_a(&mut rows, &us, (0, 2)).1);
    rows.reject(
        &m,
        "outside lo..hi",
        Expect::Bus(Bus::Range12),
        "cons out of range",
    );
    // Rejected: the head taken as the last entry (`[0, 1, 2] ≠ [2] ++ [0, 1]`).
    let mut rows = Rows::new();
    let ids: Vec<_> = us.iter().map(|u| store_level(&mut rows, u)).collect();
    let all = rows.levels(&ids);
    let (head, _) = lv_in(&mut rows, &mut BTreeSet::new(), &us[2], (0, 3));
    let (rest, _) = lv_in_a(&mut rows, &us[..2], (0, 3));
    let (nil, single) = (rows.levels(&[]), rows.levels(&[head]));
    lconcat(&mut rows, &[head], &ids[..2]);
    let fields = [
        ("us", all),
        ("lo", 0),
        ("hi", 3),
        ("nil", nil),
        ("single", single),
        ("a", head),
        ("rest", rest),
    ];
    rows.row("np-occur-lvlowa-cons", &fields);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::LConcat),
        "cons at the last entry",
    );
}

/// On generated level lists, `NpLvInA(us, lo, hi)` is con-leche's `us.all (allParamsDefined
/// [lo, hi))`.
#[test]
fn lvlowa_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut seed = 73;
    let mut hits = [0; 2];
    for case in 0..24 {
        let range = RANGES[case % 4];
        let us: Vec<_> = (0..case % 4).map(|_| gen_level(&mut seed, 2)).collect();
        let formals: Vec<u64> = (range.0..range.1).collect();
        let expected = us
            .iter()
            .all(|u| vlean_conleche::level::all_params_defined(&formals, u));
        hits[usize::from(expected)] += 1;
        if expected {
            assert!(lv_in_a(&mut rows, &us, range).1, "case {case}");
        } else {
            let mut bad = Rows::new();
            assert!(!lv_in_a(&mut bad, &us, range).1, "case {case}");
            bad.reject(
                &m,
                "outside lo..hi",
                Expect::Bus(Bus::Range12),
                &format!("case {case}"),
            );
        }
    }
    assert!(hits[0] > 4 && hits[1] > 4, "{hits:?}");
    rows.accept(&m);
}

// `NpLpIn`: con-leche `Expr.allLevelParamsDefined` at the positional range `[lo, hi)`.

/// Store `e` and add the rows of the structural derivation of `NpLpIn(e, lo, hi)`, with the
/// `NpLvIn`/`NpLvInA` rows below it (refused where a parameter is outside the range); return the
/// id and whether every parameter is in range.
fn lp_in(
    rows: &mut Rows,
    used: &mut BTreeSet<&'static str>,
    e: &Cl,
    range: (u64, u64),
) -> (u64, bool) {
    let mut kids = |rows: &mut Rows, xs: &[&Cl]| {
        xs.iter()
            .fold(true, |ok, x| lp_in(rows, used, x, range).1 & ok)
    };
    let (case, ok) = match e {
        Cl::BVar(_) => ("bvar", true),
        Cl::Lit(_) => ("lit", true),
        Cl::FVar(_, ty) => ("fvar", kids(rows, &[ty])),
        Cl::App(f, a) => ("app", kids(rows, &[f, a])),
        Cl::Lam(t, b) => ("lam", kids(rows, &[t, b])),
        Cl::ForallE(t, b) => ("pi", kids(rows, &[t, b])),
        Cl::LetE(t, v, b) => ("let", kids(rows, &[t, v, b])),
        Cl::Proj(_, _, x) => ("proj", kids(rows, &[x])),
        Cl::Sort(u) => ("sort", lv_in(rows, &mut BTreeSet::new(), u, range).1),
        Cl::Const(_, us) => ("const", lv_in_a(rows, us, range).1),
    };
    let id = store(rows, e);
    used.insert(case);
    let fields = [("e", id), ("lo", range.0), ("hi", range.1)];
    rows.row(&format!("np-occur-lplow-{case}"), &fields);
    (id, ok)
}

/// Accept `NpLpIn(e, 1, 3)` (which must use `case`); then refuse it at `[2, 3)`, where `e`'s
/// parameter 1 is below the range.
fn lplow_case(case: &str, e: Cl) {
    let m = Mutations::new();
    let (mut rows, _) = with_inductives();
    let mut used = BTreeSet::new();
    assert!(lp_in(&mut rows, &mut used, &e, (1, 3)).1);
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    let (mut rows, _) = with_inductives();
    assert!(!lp_in(&mut rows, &mut BTreeSet::new(), &e, (2, 3)).1);
    let label = format!("{case} at [2, 3)");
    rows.reject(&m, "outside lo..hi", Expect::Bus(Bus::Range12), &label);
}

/// `Sort (param 1)`.
fn sort_p1() -> Cl {
    cl::sort(p1())
}

#[test]
fn lplow_bvar() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductives();
    assert!(lp_in(&mut rows, &mut BTreeSet::new(), &cl::bvar(2), (9, 9)).1);
    rows.accept(&m);
    // Rejected: `bvar` on `Sort (param 1)`.
    let (mut rows, _) = with_inductives();
    let e = store(&mut rows, &sort_p1());
    rows.row("np-occur-lplow-bvar", &[("e", e), ("lo", 0), ("hi", 2)]);
    let air = air_of(&m, "np-occur-lplow-bvar");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "bvar on a sort");
}

#[test]
fn lplow_lit() {
    let m = Mutations::new();
    let (mut rows, _) = with_inductives();
    let mut used = BTreeSet::new();
    for e in [
        Cl::Lit(Literal::NatVal(NatLit::from_u128(7))),
        Cl::Lit(Literal::StrVal("s".into())),
    ] {
        assert!(lp_in(&mut rows, &mut used, &e, (9, 9)).1);
    }
    rows.accept(&m);
    // Rejected: `lit` on a variable.
    let (mut rows, _) = with_inductives();
    let e = rows.bvar(0);
    rows.row("np-occur-lplow-lit", &[("e", e), ("lo", 0), ("hi", 2)]);
    let air = air_of(&m, "np-occur-lplow-lit");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "lit on a bvar");
}

#[test]
fn lplow_fvar() {
    lplow_case("fvar", cl::fvar(0, sort_p1()));
}

#[test]
fn lplow_sort() {
    lplow_case("sort", sort_p1());
}

#[test]
fn lplow_const() {
    let (_, [nat, _]) = with_inductives();
    lplow_case("const", cl::cnst(nat, vec![ClLevel::Zero, p1()]));
    lplow_case("const", cl::cnst(nat, vec![p1()]));
}

#[test]
fn lplow_app() {
    lplow_case("app", cl::app(cl::bvar(0), sort_p1()));
}

#[test]
fn lplow_lam() {
    lplow_case("lam", cl::lam(sort_p1(), cl::bvar(0)));
}

#[test]
fn lplow_pi() {
    lplow_case("pi", cl::pi(cl::bvar(0), sort_p1()));
}

#[test]
fn lplow_let() {
    lplow_case("let", cl::let_e(cl::bvar(0), sort_p1(), cl::bvar(0)));
}

#[test]
fn lplow_proj() {
    let (_, [nat, _]) = with_inductives();
    lplow_case("proj", cl::proj(nat, 0, sort_p1()));
}

/// On generated terms, `NpLpIn(e, lo, hi)` is derivable exactly when con-leche's
/// `allLevelParamsDefined` holds at the formals `[lo, hi)`: the true cases are accepted together,
/// each false case is refused at a parameter outside the range.
#[test]
fn lplow_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 71;
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let range = RANGES[case % 4];
        let e = term(&mut seed, &gen, 3);
        let formals: Vec<u64> = (range.0..range.1).collect();
        let expected = cl::all_level_params_defined(&formals, &e);
        hits[usize::from(expected)] += 1;
        if expected {
            assert!(
                lp_in(&mut rows, &mut used, &e, range).1,
                "case {case}: {e:?}"
            );
        } else {
            let (mut bad, _) = with_inductives();
            assert!(
                !lp_in(&mut bad, &mut used, &e, range).1,
                "case {case}: {e:?}"
            );
            bad.reject(
                &m,
                "outside lo..hi",
                Expect::Bus(Bus::Range12),
                &format!("case {case}"),
            );
        }
    }
    assert_eq!(
        used.len(),
        10,
        "every case of allLevelParamsDefined is reached: {used:?}"
    );
    assert!(hits[0] > 5 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

/// The case name of a stored node, as the rule names spell it.
fn case_name(node: &ExprNode) -> &'static str {
    match node {
        ExprNode::Bvar { .. } => "bvar",
        ExprNode::Fvar { .. } => "fvar",
        ExprNode::Sort { .. } => "sort",
        ExprNode::Const { .. } => "const",
        ExprNode::App { .. } => "app",
        ExprNode::Lam { .. } => "lam",
        ExprNode::Pi { .. } => "pi",
        ExprNode::Let { .. } => "let",
        ExprNode::Proj { .. } => "proj",
        ExprNode::Nat { .. } | ExprNode::Str { .. } => "lit",
    }
}

// `NpLBB`: con-leche `looseBVarsBounded k e`.

/// Add the rows of the structural derivation of `NpLBB(e, k)`, also where a bound variable is
/// loose (its `bvar` row then fails); return whether `e` is bounded.
fn lbb(rows: &mut Rows, used: &mut BTreeSet<&'static str>, e: u64, k: u64) -> bool {
    let node = rows.expr(e).node.clone();
    let case = case_name(&node);
    let ok = match node {
        ExprNode::Bvar { index } => index < k,
        ExprNode::App { .. }
        | ExprNode::Lam { .. }
        | ExprNode::Pi { .. }
        | ExprNode::Let { .. }
        | ExprNode::Proj { .. } => {
            let kids = occ_children(&node);
            let binder = !matches!(node, ExprNode::App { .. } | ExprNode::Proj { .. });
            let count = kids.len();
            let mut ok = true;
            for (j, child) in kids.into_iter().enumerate() {
                let depth = if binder && j + 1 == count { k + 1 } else { k };
                ok &= lbb(rows, used, child, depth);
            }
            ok
        }
        _ => true,
    };
    used.insert(case);
    rows.row(&format!("np-occur-lbb-{case}"), &[("e", e), ("k", k)]);
    ok
}

/// Accept `NpLBB(e, 1)` for `e` (which must use `case`); then refuse it at `k = 0`, where `e`'s
/// `bvar 0` is loose.
fn lbb_case(case: &str, build: fn(&mut Rows, u64) -> u64) {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let e = build(&mut rows, nat);
    let mut used = BTreeSet::new();
    assert!(lbb(&mut rows, &mut used, e, 1));
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    let (mut rows, [nat, _]) = with_inductives();
    let e = build(&mut rows, nat);
    assert!(!lbb(&mut rows, &mut BTreeSet::new(), e, 0));
    rows.reject(
        &m,
        "a loose bound variable",
        Expect::Bus(Bus::Range12),
        &format!("{case} at 0"),
    );
}

/// The leaf `case` on `e`, accepted at `k = 0`, and refused on `bvar 0`.
fn lbb_leaf_case(case: &str, build: fn(&mut Rows, u64) -> u64) {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let e = build(&mut rows, nat);
    let mut used = BTreeSet::new();
    assert!(lbb(&mut rows, &mut used, e, 0));
    assert_eq!(used, [case].into());
    rows.accept(&m);
    let mut rows = Rows::new();
    let b = rows.bvar(0);
    let rule = format!("np-occur-lbb-{case}");
    rows.row(&rule, &[("e", b), ("k", 1)]);
    let air = air_of(&m, &rule);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        &format!("{case} on a bvar"),
    );
}

#[test]
fn lbb_bvar() {
    lbb_case("bvar", |rows, _| rows.bvar(0));
}

#[test]
fn lbb_fvar() {
    lbb_leaf_case("fvar", |rows, _| rows_fvar(rows, 3));
}

#[test]
fn lbb_sort() {
    lbb_leaf_case("sort", |rows, _| rows.sort_zero());
}

#[test]
fn lbb_const() {
    lbb_leaf_case("const", rows_const);
}

#[test]
fn lbb_lit() {
    lbb_leaf_case("lit", |rows, _| rows.nat(5));
    lbb_leaf_case("lit", |rows, _| string(rows, "q"));
}

#[test]
fn lbb_app() {
    lbb_case("app", |rows, _| {
        let (f, a) = (rows.sort_zero(), rows.bvar(0));
        rows.app(f, a)
    });
}

/// A binder (or `let`) whose type has `bvar 0` and whose body has `bvar 1`: bounded at `k = 1`
/// (the body at `k + 1 = 2`), not at 0.
fn lbb_binder(rows: &mut Rows, kind: u8) -> u64 {
    let (t, b) = (rows.bvar(0), rows.bvar(1));
    match kind {
        1 => rows.lam(t, b),
        2 => rows.pi(t, b),
        _ => rows.let_(t, t, b),
    }
}

#[test]
fn lbb_lam() {
    lbb_case("lam", |rows, _| lbb_binder(rows, 1));
}

#[test]
fn lbb_pi() {
    lbb_case("pi", |rows, _| lbb_binder(rows, 2));
}

#[test]
fn lbb_let() {
    lbb_case("let", |rows, _| lbb_binder(rows, 3));
}

#[test]
fn lbb_proj() {
    lbb_case("proj", |rows, nat| {
        let t = rows.bvar(0);
        rows.proj(nat, 0, t)
    });
}

/// On generated terms, `NpLBB(e, k)` is derivable exactly when con-leche's `looseBVarsBounded
/// k e` holds: the true cases are accepted together, each false case is refused at a loose
/// variable.
#[test]
fn lbb_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 79;
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let k = (case % 4) as u64;
        let e = term(&mut seed, &gen, 3);
        let expected = cl::loose_bvars_bounded(k, &e);
        hits[usize::from(expected)] += 1;
        if expected {
            let id = store(&mut rows, &e);
            assert!(lbb(&mut rows, &mut used, id, k), "case {case}: {e:?}");
        } else {
            let (mut bad, _) = with_inductives();
            let id = store(&mut bad, &e);
            assert!(!lbb(&mut bad, &mut used, id, k), "case {case}: {e:?}");
            let label = format!("case {case}");
            bad.reject(
                &m,
                "a loose bound variable",
                Expect::Bus(Bus::Range12),
                &label,
            );
        }
    }
    assert_eq!(
        used.len(),
        10,
        "every case of looseBVarsBounded is reached: {used:?}"
    );
    assert!(hits[0] > 8 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

// `NpNoFv`: con-leche `hasFvar e = false`.

/// Add the rows deriving `NpNoFv(e)` where `e` has no free variable; return whether it has none
/// (no rows below an `fvar`, which has no rule).
fn nofv(rows: &mut Rows, used: &mut BTreeSet<&'static str>, e: u64) -> bool {
    let node = rows.expr(e).node.clone();
    let case = case_name(&node);
    let ok = match node {
        ExprNode::Fvar { .. } => return false,
        ExprNode::App { .. }
        | ExprNode::Lam { .. }
        | ExprNode::Pi { .. }
        | ExprNode::Let { .. }
        | ExprNode::Proj { .. } => {
            let mut ok = true;
            for child in occ_children(&node) {
                ok &= nofv(rows, used, child);
            }
            ok
        }
        _ => true,
    };
    if ok {
        used.insert(case);
        rows.row(&format!("np-occur-nofv-{case}"), &[("e", e)]);
    }
    ok
}

/// The leaf `case` on `e`, accepted, and refused on an `fvar`.
fn nofv_leaf_case(case: &str, build: fn(&mut Rows, u64) -> u64) {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let e = build(&mut rows, nat);
    let mut used = BTreeSet::new();
    assert!(nofv(&mut rows, &mut used, e));
    assert_eq!(used, [case].into());
    rows.accept(&m);
    let mut rows = Rows::new();
    let x = rows_fvar(&mut rows, 0);
    let rule = format!("np-occur-nofv-{case}");
    rows.row(&rule, &[("e", x)]);
    let air = air_of(&m, &rule);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        &format!("{case} on an fvar"),
    );
}

#[test]
fn nofv_bvar() {
    nofv_leaf_case("bvar", |rows, _| rows.bvar(4));
}

#[test]
fn nofv_sort() {
    nofv_leaf_case("sort", |rows, _| rows.sort_zero());
}

#[test]
fn nofv_const() {
    nofv_leaf_case("const", rows_const);
}

#[test]
fn nofv_lit() {
    nofv_leaf_case("lit", |rows, _| rows.nat(0));
    nofv_leaf_case("lit", |rows, _| string(rows, ""));
}

/// The compound `case` built by `build` from two closed children, accepted; then refused with
/// its last child an `fvar` (no `NpNoFv` for it).
fn nofv_case(case: &str, build: fn(&mut Rows, u64, u64, u64) -> u64) {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let (a, b) = (rows.bvar(0), rows.sort_zero());
    let e = build(&mut rows, nat, a, b);
    let mut used = BTreeSet::new();
    assert!(nofv(&mut rows, &mut used, e));
    assert!(used.contains(case), "{case}: {used:?}");
    rows.accept(&m);
    let (mut rows, [nat, _]) = with_inductives();
    let (a, x) = (rows.bvar(0), rows_fvar(&mut rows, 0));
    let e = build(&mut rows, nat, a, x);
    assert!(!nofv(&mut rows, &mut BTreeSet::new(), e));
    nofv(&mut rows, &mut BTreeSet::new(), a);
    rows.row(&format!("np-occur-nofv-{case}"), &[("e", e)]);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpNoFv),
        &format!("{case} over an fvar"),
    );
}

#[test]
fn nofv_app() {
    nofv_case("app", |rows, _, a, b| rows.app(a, b));
}

#[test]
fn nofv_lam() {
    nofv_case("lam", |rows, _, a, b| rows.lam(a, b));
}

#[test]
fn nofv_pi() {
    nofv_case("pi", |rows, _, a, b| rows.pi(a, b));
}

#[test]
fn nofv_let() {
    nofv_case("let", |rows, _, a, b| rows.let_(a, a, b));
}

#[test]
fn nofv_proj() {
    nofv_case("proj", |rows, nat, _, b| rows.proj(nat, 1, b));
}

/// On generated terms, `NpNoFv(e)` is derivable exactly when con-leche's `hasFvar e` is false:
/// the derivations of the fvar-free terms are accepted together, and for every term with a
/// free variable the structural rows above it are refused at the missing fact.
#[test]
fn nofv_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_inductives();
    let gen = Slots(slots);
    let mut seed = 83;
    let mut used = BTreeSet::new();
    let mut hits = [0; 2];
    for case in 0..48 {
        let e = term(&mut seed, &gen, 3);
        let expected = !cl::has_fvar(&e);
        hits[usize::from(expected)] += 1;
        if expected {
            let id = store(&mut rows, &e);
            assert!(nofv(&mut rows, &mut used, id), "case {case}: {e:?}");
        } else if !matches!(e, Cl::FVar(..)) {
            // The root's own rule, over children whose fvar-free ones are derived.
            let (mut bad, _) = with_inductives();
            let id = store(&mut bad, &e);
            let node = bad.expr(id).node.clone();
            for child in occ_children(&node) {
                nofv(&mut bad, &mut BTreeSet::new(), child);
            }
            bad.row(&format!("np-occur-nofv-{}", case_name(&node)), &[("e", id)]);
            bad.reject(
                &m,
                MISSING,
                Expect::Bus(Bus::NpNoFv),
                &format!("case {case}"),
            );
        }
    }
    assert_eq!(
        used.len(),
        9,
        "every case of hasFvar = false is reached: {used:?}"
    );
    assert!(hits[0] > 8 && hits[1] > 8, "{hits:?}");
    rows.accept(&m);
}

// `NpScopeA`: `(xs.drop j).all (fun x => x.bvarB == 0 && x.fvarB ≤ d)`.

/// Add the rows of the derivation of `NpScopeA(xs, d, 0)` for `xs = entries` (refused where an
/// entry is out of scope); return whether every entry is in scope.
fn scope_all(rows: &mut Rows, entries: &[u64], d: u64) -> bool {
    let xs = array_with_gets(rows, entries);
    let end = entries.len() as u64;
    rows.row("np-occur-scopea-nil", &[("xs", xs), ("d", d), ("j", end)]);
    let mut ok = true;
    for (j, &x) in entries.iter().enumerate().rev() {
        let entry = rows.expr(x);
        ok &= entry.lbr == 0 && entry.fvb <= d;
        let fields = [("xs", xs), ("d", d), ("j", j as u64), ("x", x)];
        rows.row("np-occur-scopea-cons", &fields);
    }
    ok
}

#[test]
fn scopea_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    assert!(scope_all(&mut rows, &[], 0));
    // `xs.drop j = []` also past the end: `j = 2` on a one-entry list.
    let e = rows.bvar(0);
    let xs = rows.exprs(&[e]);
    rows.row("np-occur-scopea-nil", &[("xs", xs), ("d", 0), ("j", 2)]);
    rows.accept(&m);
    // Rejected: `nil` at `j = 0` of a one-entry list.
    let mut rows = Rows::new();
    let e = rows.sort_zero();
    let xs = rows.exprs(&[e]);
    rows.row("np-occur-scopea-nil", &[("xs", xs), ("d", 0), ("j", 0)]);
    rows.reject(
        &m,
        "before the end",
        Expect::Bus(Bus::Range12),
        "nil inside the list",
    );
}

#[test]
fn scopea_cons() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (a, b) = (rows.sort_zero(), rows_fvar(&mut rows, 1));
    assert!(scope_all(&mut rows, &[a, b], 2));
    rows.accept(&m);
    // Rejected: `fvar 1` has `fvb = 2 > 1`.
    let mut rows = Rows::new();
    let (a, b) = (rows.sort_zero(), rows_fvar(&mut rows, 1));
    assert!(!scope_all(&mut rows, &[a, b], 1));
    rows.reject(
        &m,
        "out of scope",
        Expect::Bus(Bus::Range12),
        "cons out of scope",
    );
    // Rejected: an entry with a loose bound variable.
    let mut rows = Rows::new();
    let (a, b) = (rows.sort_zero(), rows.bvar(0));
    assert!(!scope_all(&mut rows, &[a, b], 1));
    let air = air_of(&m, "np-occur-scopea-cons");
    rows.reject(
        &m,
        "out of scope",
        Expect::Air(air),
        "cons with a loose bvar",
    );
    // Rejected: the entry is not entry `j` (no `Get(xs, 0, b)`).
    let mut rows = Rows::new();
    let (a, b) = (rows.sort_zero(), rows.nat(1));
    scope_all(&mut rows, &[a, b], 0);
    rows.set("np-occur-scopea-cons", 1, "x", b);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::Get),
        "cons at the wrong entry",
    );
    // Rejected: no tail fact `NpScopeA(xs, d, j + 1)` (the `nil` row is gone).
    let mut rows = Rows::new();
    let a = rows.sort_zero();
    scope_all(&mut rows, &[a], 0);
    rows.remove("np-occur-scopea-nil", 0);
    rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpScopeA),
        "cons without its tail",
    );
}

// Controls: earlier-field equality, long literals, deep copies.

/// How the circuit refuses `rule` on a term and a deep copy of it: as on a root copy, and, for a
/// case whose earlier expression fields must share ids (`decEq`'s `isTrue` branches; indices,
/// slots and a projection's owner and index compare by value), also at its own
/// constraints, since the copy's earlier children are stored again.
fn deep_refusal(m: &Mutations, rule: &str) -> (Vec<&'static str>, Vec<Bus>) {
    let air = air_of(m, &format!("np-occur-neq-{rule}"));
    let (_, expected) = refusal(m, rule);
    let guarded = matches!(rule, "app-a" | "lam-b" | "pi-b" | "let-v" | "let-b");
    match expected {
        Expect::Air(a) => (vec![a], vec![]),
        Expect::Bus(bus) if guarded => (vec![air], vec![bus]),
        Expect::Bus(bus) => (vec![], vec![bus]),
    }
}

/// Both checkers refuse `rows`: the replay with any error, the circuit exactly at `airs` and
/// `buses`.
fn refuse_exactly(m: &Mutations, rows: &Rows, airs: &[&str], buses: &[Bus], label: &str) {
    assert!(
        vlean_refcheck::check_assuming(rows.certificate(), &[]).is_err(),
        "{label}: the replay accepts"
    );
    super::harness::reject_exact(m, &rows.traces(m), airs, buses, label);
}

/// `let-b` needs `ty` and `val` equal: a `val` mismatch (with equal `ty`) is `let-v`'s case.
#[test]
fn neq_let_b_reads_the_value() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (t, v0, v1) = (rows.sort_zero(), rows.bvar(0), rows.bvar(1));
    let (x, y) = (rows.let_(t, v0, v0), rows.let_(t, v1, v1));
    Neq::default().derive(&mut rows, v0, v1);
    neq_row(&mut rows, "let-b", x, y);
    reject_shape(&m, &rows, "let-b", "let-b with distinct values");
}

/// `proj-e` needs the owner and the index equal: an owner mismatch (with equal index) is
/// `proj-slot`'s case.
#[test]
fn neq_proj_e_reads_the_owner() {
    let m = Mutations::new();
    let (mut rows, [nat, empty]) = with_inductives();
    let (t, u) = (rows.bvar(0), rows.bvar(1));
    let (x, y) = (rows.proj(nat, 0, t), rows.proj(empty, 0, u));
    Neq::default().derive(&mut rows, t, u);
    neq_row(&mut rows, "proj-e", x, y);
    reject_shape(&m, &rows, "proj-e", "proj-e across owners");
}

/// A natural literal of eight base-2^24 digits (more than the inline words).
fn long_nat(rows: &mut Rows, last: u32) -> u64 {
    rows.node(ExprNode::Nat {
        digits: vec![1, 2, 3, 4, 5, 6, 7, last],
    })
}

/// Long literals (hashed in chunks) compare by their validated digests too, and a literal rule
/// refuses the other literal kind.
#[test]
fn neq_long_literals() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (a, b) = (long_nat(&mut rows, 8), long_nat(&mut rows, 9));
    let (s, t) = (
        string(&mut rows, "abcdefghijkl"),
        string(&mut rows, "abcdefghijkm"),
    );
    neq_row(&mut rows, "nat", a, b);
    neq_row(&mut rows, "str", s, t);
    rows.accept(&m);
    // Rejected: copies of the long literals.
    for (rule, build) in [
        (
            "nat",
            (|rows: &mut Rows| long_nat(rows, 8)) as fn(&mut Rows) -> u64,
        ),
        ("str", |rows| string(rows, "abcdefghijkl")),
    ] {
        let mut rows = Rows::new();
        let x = build(&mut rows);
        let y = copy(&mut rows, x);
        neq_row(&mut rows, rule, x, y);
        reject_shape(&m, &rows, rule, &format!("{rule} long copies"));
    }
    // Rejected: each literal rule on two literals of the other kind.
    let mut rows = Rows::new();
    let (s, t) = (string(&mut rows, "a"), string(&mut rows, "b"));
    neq_row(&mut rows, "nat", s, t);
    reject_shape(&m, &rows, "nat", "nat on strings");
    let mut rows = Rows::new();
    let (a, b) = (rows.nat(1), rows.nat(2));
    neq_row(&mut rows, "str", a, b);
    reject_shape(&m, &rows, "str", "str on naturals");
}

/// Every rule of a term's constructor, attempted on the term and a copy with every node stored
/// again, is refused, for a term of each constructor.
#[test]
fn neq_refuses_deep_copies() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_inductives();
    let gen = [
        cl::bvar(1),
        cl::fvar(1, cl::fvar(0, cl::sort0())),
        cl::sort(p1()),
        cl::cnst(nat, vec![p1()]),
        cl::app(cl::bvar(0), cl::fvar(0, cl::sort0())),
        cl::lam(cl::sort0(), cl::app(cl::bvar(0), cl::bvar(0))),
        cl::pi(cl::fvar(0, cl::sort0()), cl::bvar(0)),
        cl::let_e(cl::sort0(), cl::bvar(2), cl::lam(cl::bvar(0), cl::bvar(1))),
        Cl::Lit(Literal::NatVal(NatLit::from_u128(5))),
        Cl::Lit(Literal::StrVal("deep".into())),
        cl::proj(nat, 1, cl::app(cl::bvar(0), cl::sort0())),
    ];
    for (case, a) in gen.iter().enumerate() {
        let x = store(&mut rows, a);
        let y = deep_copy(&mut rows, x);
        let node = rows.expr(x).node.clone();
        for &rule in candidates(&node) {
            neq_row(&mut rows, rule, x, y);
            let (airs, buses) = deep_refusal(&m, rule);
            refuse_exactly(&m, &rows, &airs, &buses, &format!("term {case}: {rule}"));
            rows.remove(&format!("np-occur-neq-{rule}"), 0);
        }
    }
}

// Compound rules: each child premise dropped in turn, and the rule on a node of another kind.

/// A builder of one stored term.
type Build = fn(&mut Rows) -> u64;

/// A borrowed builder of one stored term.
type BuildRef<'a> = dyn Fn(&mut Rows) -> u64 + 'a;

/// One child premise of a compound row: the rows giving it (`prefix`, `key`) and its bus.
type Child = (&'static str, Vec<(&'static str, u64)>, Bus);

/// For each child premise of the root row of `e` in turn: build `e` and its honest derivation,
/// drop the rows giving that child's fact, and require both checkers to refuse at its bus.
fn drop_each_child(
    label: &str,
    build: &dyn Fn(&mut Rows) -> u64,
    derive: &dyn Fn(&mut Rows, u64),
    children: &dyn Fn(&mut Rows, u64) -> Vec<Child>,
) {
    let m = Mutations::new();
    let count = {
        let (mut rows, _) = with_inductives();
        let e = build(&mut rows);
        children(&mut rows, e).len()
    };
    assert!(count > 0, "{label}: no child");
    for k in 0..count {
        let (mut rows, _) = with_inductives();
        let e = build(&mut rows);
        derive(&mut rows, e);
        let (prefix, key, bus) = children(&mut rows, e).swap_remove(k);
        drop_facts(&mut rows, prefix, &key);
        rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            &format!("{label} without child {k}"),
        );
    }
}

/// `rule` given the fields of the honest root row of `other` (a node of another kind, whose
/// child facts all exist): refused at the rule's own kind check.
fn wrong_kind(rule: &str, build: &dyn Fn(&mut Rows) -> u64, derive: &dyn Fn(&mut Rows, u64)) {
    let m = Mutations::new();
    let (mut rows, _) = with_inductives();
    let other = build(&mut rows);
    derive(&mut rows, other);
    let mut row = rows.certificate().rules.last().unwrap().clone();
    row.rule = rule.into();
    rows.certificate_mut().rules.push(row);
    let air = air_of(&m, rule);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        &format!("{rule} on another kind"),
    );
}

/// The expression children of stored `e` paired with the parameter each is read at: `param`, or
/// `under` for the body of a binder or a `let`.
fn kids_at(rows: &Rows, e: u64, param: u64, under: u64) -> Vec<(u64, u64)> {
    let node = rows.expr(e).node.clone();
    let kids = occ_children(&node);
    let binder = matches!(
        node,
        ExprNode::Lam { .. } | ExprNode::Pi { .. } | ExprNode::Let { .. }
    );
    let count = kids.len();
    kids.into_iter()
        .enumerate()
        .map(|(j, c)| {
            (
                c,
                if binder && j + 1 == count {
                    under
                } else {
                    param
                },
            )
        })
        .collect()
}

/// Terms over `fvar 1`, loose bound variables (`lbr > 0`) and the inductive `Nat`, one per
/// compound kind: `app`, `lam`,
/// `pi`, `let`, `proj`.
fn compound_terms() -> [(&'static str, Build); 5] {
    fn nat(rows: &Rows) -> u64 {
        nested::slot_named(rows.certificate(), "Nat") as u64
    }
    [
        ("app", |rows| {
            let (f, a) = (rows.bvar(0), rows_fvar(rows, 1));
            rows.app(f, a)
        }),
        ("lam", |rows| {
            let (t, b) = (rows_fvar(rows, 1), rows.bvar(1));
            rows.lam(t, b)
        }),
        ("pi", |rows| {
            let (t, b) = (rows.bvar(0), rows_fvar(rows, 1));
            rows.pi(t, b)
        }),
        ("let", |rows| {
            let (t, v, b) = (rows.bvar(0), rows_fvar(rows, 1), rows.bvar(2));
            rows.let_(t, v, b)
        }),
        ("proj", |rows| {
            let (slot, b, x) = (nat(rows), rows.bvar(0), rows_fvar(rows, 1));
            let t = rows.app(b, x);
            rows.proj(slot, 0, t)
        }),
    ]
}

/// The swaps for the kind controls: each two-child kind given a node of the next.
const SWAPS: [(&str, usize); 3] = [("app", 1), ("lam", 2), ("pi", 0)];

/// The body of stored binder `e`.
fn binder_body(rows: &Rows, e: u64) -> u64 {
    match rows.expr(e).node {
        ExprNode::Lam { body, .. } | ExprNode::Pi { body, .. } => body,
        ref node => panic!("not a binder: {node:?}"),
    }
}

/// Kind controls of a relation whose binder body is read one level deeper: `lam` on a `pi` node
/// and `pi` on a `lam` node (same reads), and `app` on a `lam` node with its body's fact also
/// given at the unshifted parameter (`lam`'s body is `bvar body`). `derive(rows, e, shifted)` gives `e`'s rows (its root row
/// last) and the body's fact at the shifted parameter or not.
fn binder_swaps(relation: &str, body: u64, derive: &dyn Fn(&mut Rows, u64, bool)) {
    let terms = compound_terms();
    let pi = &terms[2].1;
    // `λ _ : fvar 1, bvar body`, with `body` chosen so that the body's fact is the same at both
    // depths.
    let lam = &move |rows: &mut Rows| {
        let (t, b) = (rows_fvar(rows, 1), rows.bvar(body));
        rows.lam(t, b)
    };
    let cases: [(&str, &BuildRef, bool); 3] =
        [("lam", pi, true), ("pi", lam, true), ("app", lam, false)];
    for (kind, build, shifted) in cases {
        let rule = format!("np-occur-{relation}-{kind}");
        wrong_kind(&rule, build, &|rows, e| derive(rows, e, shifted));
    }
}

#[test]
fn wsc_compound_children_and_kinds() {
    let derive = |rows: &mut Rows, e: u64| {
        wsc(rows, &mut BTreeSet::new(), e, 3);
    };
    let children = |rows: &mut Rows, e: u64| -> Vec<Child> {
        if let ExprNode::Fvar { level, ty } = rows.expr(e).node {
            return vec![("np-occur-wsc-", vec![("e", ty), ("d", level)], Bus::NpWsc)];
        }
        kids_at(rows, e, 3, 3)
            .into_iter()
            .map(|(c, d)| ("np-occur-wsc-", vec![("e", c), ("d", d)], Bus::NpWsc))
            .collect()
    };
    for (kind, build) in compound_terms() {
        drop_each_child(&format!("wsc-{kind}"), &build, &derive, &children);
    }
    drop_each_child(
        "wsc-fvar",
        &|rows| {
            let ty = rows_fvar(rows, 0);
            rows.fvar(1, ty)
        },
        &derive,
        &children,
    );
    let terms = compound_terms();
    for (kind, other) in SWAPS {
        wrong_kind(&format!("np-occur-wsc-{kind}"), &terms[other].1, &derive);
    }
}

#[test]
fn lbb_compound_children_and_kinds() {
    let derive = |rows: &mut Rows, e: u64| {
        lbb(rows, &mut BTreeSet::new(), e, 2);
    };
    let children = |rows: &mut Rows, e: u64| -> Vec<Child> {
        kids_at(rows, e, 2, 3)
            .into_iter()
            .map(|(c, k)| ("np-occur-lbb-", vec![("e", c), ("k", k)], Bus::NpLBB))
            .collect()
    };
    for (kind, build) in compound_terms() {
        drop_each_child(&format!("lbb-{kind}"), &build, &derive, &children);
    }
    binder_swaps("lbb", 1, &|rows, e, shifted| {
        let body = binder_body(rows, e);
        lbb(
            rows,
            &mut BTreeSet::new(),
            body,
            if shifted { 3 } else { 2 },
        );
        derive(rows, e);
    });
}

#[test]
fn bocc_compound_children_and_kinds() {
    let derive = |rows: &mut Rows, e: u64| {
        bocc(rows, &mut BTreeSet::new(), e, 0);
    };
    let children = |rows: &mut Rows, e: u64| -> Vec<Child> {
        kids_at(rows, e, 0, 1)
            .into_iter()
            .map(|(c, i)| ("np-occur-bocc-", vec![("e", c), ("i", i)], Bus::NpBOcc))
            .collect()
    };
    for (kind, build) in compound_terms() {
        drop_each_child(&format!("bocc-{kind}"), &build, &derive, &children);
    }
    binder_swaps("bocc", 5, &|rows, e, shifted| {
        let body = binder_body(rows, e);
        bocc(rows, &mut BTreeSet::new(), body, u64::from(shifted));
        derive(rows, e);
    });
    // The body of `pi`/`let` is read at `i + 1`: given only at `i`, it is missing.
    let m = Mutations::new();
    for kind in [2, 3] {
        let (mut rows, _) = with_inductives();
        let e = bocc_binder(&mut rows, kind);
        bocc(&mut rows, &mut BTreeSet::new(), e, 1);
        let body = rows.bvar(2);
        drop_facts(&mut rows, "np-occur-bocc-", &[("e", body), ("i", 2)]);
        bocc(&mut rows, &mut BTreeSet::new(), body, 1);
        rows.reject(&m, MISSING, Expect::Bus(Bus::NpBOcc), "body at i");
    }
    // Past the skip: `pi`, `let`, `proj` on closed terms at `i = lbr = 0`.
    bocc_after_skip("pi", |rows| {
        let s = rows.sort_zero();
        rows.pi(s, s)
    });
    bocc_after_skip("let", |rows| {
        let s = rows.sort_zero();
        rows.let_(s, s, s)
    });
    bocc_after_skip("proj", |rows| {
        let s = rows.sort_zero();
        let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
        rows.proj(nat, 0, s)
    });
    // The leaf arms on a node of another kind with `lbr > i`.
    for case in ["sort", "const", "lit"] {
        let mut rows = Rows::new();
        let b = rows.bvar(1);
        let rule = format!("np-occur-bocc-{case}");
        rows.row(&rule, &[("e", b), ("i", 0)]);
        let air = air_of(&m, &rule);
        rows.reject(
            &m,
            "shape mismatch",
            Expect::Air(air),
            &format!("{case} on a bvar"),
        );
    }
}

#[test]
fn ment_compound_children_and_kinds() {
    let slots = |rows: &mut Rows| {
        let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
        Ment::new(rows, &[nat]).array
    };
    let derive = |rows: &mut Rows, e: u64| {
        let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
        Ment::new(rows, &[nat]).derive(rows, e);
    };
    let children = |rows: &mut Rows, e: u64| -> Vec<Child> {
        let array = slots(rows);
        let node = rows.expr(e).node.clone();
        let ment = |c| {
            (
                "np-occur-ment-",
                vec![("e", c), ("slots", array)],
                Bus::NpMent,
            )
        };
        match node {
            ExprNode::Fvar { ty, .. } => vec![ment(ty)],
            ExprNode::Proj {
                structure, target, ..
            } => vec![
                (
                    "ind-member-snoc",
                    vec![("c", structure), ("block", array)],
                    Bus::IndMember,
                ),
                ment(target),
            ],
            _ => occ_children(&node).into_iter().map(ment).collect(),
        }
    };
    for (kind, build) in compound_terms() {
        drop_each_child(&format!("ment-{kind}"), &build, &derive, &children);
    }
    drop_each_child(
        "ment-fvar",
        &|rows| {
            let ty = rows_fvar(rows, 0);
            rows.fvar(1, ty)
        },
        &derive,
        &children,
    );
    let terms = compound_terms();
    for (kind, other) in SWAPS {
        wrong_kind(&format!("np-occur-ment-{kind}"), &terms[other].1, &derive);
    }
}

#[test]
fn lplow_compound_children_and_kinds() {
    let range = (1, 3);
    let derive = |rows: &mut Rows, e: u64| {
        let term = stored_term(rows, e);
        lp_in(rows, &mut BTreeSet::new(), &term, range);
    };
    let at = |key: (&'static str, u64)| vec![key, ("lo", range.0), ("hi", range.1)];
    let children = |rows: &mut Rows, e: u64| -> Vec<Child> {
        match rows.expr(e).node {
            ExprNode::Fvar { ty, .. } => vec![("np-occur-lplow-", at(("e", ty)), Bus::NpLpIn)],
            ExprNode::Sort { level } => vec![("np-occur-lvlow-", at(("l", level)), Bus::NpLvIn)],
            ExprNode::Const { levels, .. } => {
                vec![("np-occur-lvlowa-", at(("us", levels)), Bus::NpLvInA)]
            }
            _ => kids_at(rows, e, 0, 0)
                .into_iter()
                .map(|(c, _)| ("np-occur-lplow-", at(("e", c)), Bus::NpLpIn))
                .collect(),
        }
    };
    let p1_sort = |rows: &mut Rows| {
        let p = rows.param(1);
        rows.sort(p)
    };
    for (kind, build) in compound_terms() {
        drop_each_child(&format!("lplow-{kind}"), &build, &derive, &children);
    }
    drop_each_child(
        "lplow-fvar",
        &|rows| {
            let ty = p1_sort(rows);
            rows.fvar(0, ty)
        },
        &derive,
        &children,
    );
    drop_each_child("lplow-sort", &p1_sort, &derive, &children);
    drop_each_child(
        "lplow-const",
        &|rows| {
            let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
            let p = rows.param(1);
            let us = rows.levels(&[p]);
            rows.cnst(nat, us)
        },
        &derive,
        &children,
    );
    let terms = compound_terms();
    for (kind, other) in SWAPS {
        wrong_kind(&format!("np-occur-lplow-{kind}"), &terms[other].1, &derive);
    }
}

/// The con-leche term of stored (interned) `e`, slots and level parameters as stored.
fn stored_term(rows: &Rows, e: u64) -> Cl {
    let rc = |x| Rc::new(stored_term(rows, x));
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { index } => cl::bvar(index),
        ExprNode::Fvar { level, ty } => Cl::FVar(level, rc(ty)),
        ExprNode::Sort { level } => cl::sort(stored_level(rows, level)),
        ExprNode::Const { slot, levels } => {
            let us = level_entries(rows, levels);
            cl::cnst(slot, us.iter().map(|&u| stored_level(rows, u)).collect())
        }
        ExprNode::App { function, argument } => Cl::App(rc(function), rc(argument)),
        ExprNode::Lam { domain, body } => Cl::Lam(rc(domain), rc(body)),
        ExprNode::Pi { domain, body } => Cl::ForallE(rc(domain), rc(body)),
        ExprNode::Let { ty, value, body } => Cl::LetE(rc(ty), rc(value), rc(body)),
        ExprNode::Proj {
            structure,
            index,
            target,
        } => Cl::Proj(structure, index, rc(target)),
        ExprNode::Nat { digits } => {
            assert!(digits.len() <= 1);
            Cl::Lit(Literal::NatVal(NatLit::from_u128(
                digits.first().copied().unwrap_or(0).into(),
            )))
        }
        ExprNode::Str { value } => Cl::Lit(Literal::StrVal(value)),
    }
}

/// The con-leche level of stored `l`.
fn stored_level(rows: &Rows, l: u64) -> ClLevel {
    let s = &rows.certificate().stores.levels;
    let node = &s
        .rows
        .iter()
        .find(|row| row.id(s.providers) == Some(l))
        .unwrap()
        .node
        .node;
    match *node {
        LevelNode::Zero => ClLevel::Zero,
        LevelNode::Succ { level } => vlean_conleche::level::succ(stored_level(rows, level)),
        LevelNode::Max { left, right } => ClLevel::Max(
            Box::new(stored_level(rows, left)),
            Box::new(stored_level(rows, right)),
        ),
        LevelNode::Imax { left, right } => ClLevel::IMax(
            Box::new(stored_level(rows, left)),
            Box::new(stored_level(rows, right)),
        ),
        LevelNode::Param { index } => ClLevel::Param(index),
    }
}

/// The entries of stored level array `us`, front to back.
fn level_entries(rows: &Rows, us: u64) -> Vec<u64> {
    let s = &rows.certificate().stores.level_arrays;
    let node = &s
        .rows
        .iter()
        .find(|row| row.id(s.providers) == Some(us))
        .unwrap()
        .node
        .node;
    match *node {
        vlean_cert::ArrayNode::Nil => vec![],
        vlean_cert::ArrayNode::Snoc { prefix, entry } => {
            let mut items = level_entries(rows, prefix);
            items.push(entry);
            items
        }
    }
}

#[test]
fn lvlow_compound_children_and_kinds() {
    let m = Mutations::new();
    let range = (0, 3);
    let levels = [
        ("succ", vlean_conleche::level::succ(p1())),
        ("max", ClLevel::Max(Box::new(ClLevel::Zero), Box::new(p1()))),
        (
            "imax",
            ClLevel::IMax(Box::new(p1()), Box::new(ClLevel::Param(2))),
        ),
    ];
    for (kind, l) in &levels {
        let kids: Vec<ClLevel> = match l {
            ClLevel::Succ(x) => vec![(**x).clone()],
            ClLevel::Max(x, y) | ClLevel::IMax(x, y) => vec![(**x).clone(), (**y).clone()],
            _ => unreachable!(),
        };
        for (k, kid) in kids.iter().enumerate() {
            let mut rows = Rows::new();
            lv_in(&mut rows, &mut BTreeSet::new(), l, range);
            let c = store_level(&mut rows, kid);
            drop_facts(
                &mut rows,
                "np-occur-lvlow-",
                &[("l", c), ("lo", 0), ("hi", 3)],
            );
            let label = format!("lvlow-{kind} without child {k}");
            rows.reject(&m, MISSING, Expect::Bus(Bus::NpLvIn), &label);
        }
    }
    // Each rule given the root row of a level of another kind (its children's facts exist).
    for (rule, other) in [("succ", 1), ("max", 2), ("imax", 1)] {
        let mut rows = Rows::new();
        lv_in(&mut rows, &mut BTreeSet::new(), &levels[other].1, range);
        let mut row = rows.certificate().rules.last().unwrap().clone();
        row.rule = format!("np-occur-lvlow-{rule}");
        rows.certificate_mut().rules.push(row);
        let air = air_of(&m, &format!("np-occur-lvlow-{rule}"));
        rows.reject(
            &m,
            "shape mismatch",
            Expect::Air(air),
            &format!("lvlow-{rule} on another kind"),
        );
    }
}

#[test]
fn lvlowa_cons_premises() {
    let m = Mutations::new();
    let range = (0, 3);
    let us = [p1(), ClLevel::Param(2)];
    // Rejected: no `NpLvIn(a)`, then no `NpLvInA(rest)`.
    for (prefix, bus) in [
        ("np-occur-lvlow-", Bus::NpLvIn),
        ("np-occur-lvlowa-", Bus::NpLvInA),
    ] {
        let mut rows = Rows::new();
        lv_in_a(&mut rows, &us, range);
        let a = store_level(&mut rows, &us[0]);
        let rest = {
            let b = store_level(&mut rows, &us[1]);
            rows.levels(&[b])
        };
        let key = if bus == Bus::NpLvIn {
            ("l", a)
        } else {
            ("us", rest)
        };
        drop_facts(&mut rows, prefix, &[key, ("lo", 0), ("hi", 3)]);
        rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            &format!("cons without {prefix}"),
        );
    }
    // Rejected: `nil` is not empty.
    let mut rows = Rows::new();
    lv_in_a(&mut rows, &us, range);
    let z = rows.zero();
    let not_nil = rows.levels(&[z]);
    rows.set("np-occur-lvlowa-cons", 1, "nil", not_nil);
    let air = air_of(&m, "np-occur-lvlowa-cons");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "cons over a nonempty nil",
    );
    // Rejected: `single` is the whole list `[a, b]` (with `LConcat([a, b], []) = [a, b]` and
    // `NpLvInA([])`), not `[a]`.
    let mut rows = Rows::new();
    let (whole, _) = lv_in_a(&mut rows, &us, range);
    let (a, b) = (
        store_level(&mut rows, &us[0]),
        store_level(&mut rows, &us[1]),
    );
    let (nil, _) = lv_in_a(&mut rows, &[], range);
    lconcat(&mut rows, &[a, b], &[]);
    let fields = [
        ("us", whole),
        ("lo", 0),
        ("hi", 3),
        ("nil", nil),
        ("single", whole),
        ("a", a),
        ("rest", nil),
    ];
    rows.row("np-occur-lvlowa-cons", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "cons with a malformed single",
    );
}

#[test]
fn occurrence_store_bounds() {
    let m = Mutations::new();
    for (name, field, wrong, range) in [
        ("lbb", "k", 0, true),
        ("nofv", "e", 0, false),
        ("lplow", "hi", 0, true),
        ("lplow", "lo", 1, false),
    ] {
        let mut rows = Rows::new();
        let rule = format!("np-occur-{name}-bound");
        let u = rows.param(0);
        let ty = rows.sort(u);
        let x = rows.fvar(0, ty);
        let b = rows.bvar(1);
        let e = rows.lam(ty, b);
        match name {
            "lbb" => rows.row(&rule, &[("e", e), ("k", 1)]),
            "nofv" => rows.row(&rule, &[("e", e)]),
            _ => rows.row(&rule, &[("e", x), ("lo", 0), ("hi", 1)]),
        };
        rows.accept(&m);
        rows.set(&rule, 0, field, if name == "nofv" { x } else { wrong });
        let expected = if range {
            Expect::Bus(Bus::Range12)
        } else {
            Expect::Air(air_of(&m, &rule))
        };
        rows.reject(&m, "shape mismatch", expected, &rule);
    }
}
