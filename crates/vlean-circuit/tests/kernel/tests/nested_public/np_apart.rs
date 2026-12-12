//! Controls of the `apart` rules (`docs/nested-public/apart.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`. Facts of other families (`NpInfer`,
//! `NpNeq`, `NpStage`, `NpNonProof`, `NpEndsSort`, `ClEq`, `ClEqL`, `NpLS`, `NpRepF`,
//! `NpRepConst`, `NpPairLit`, `NpCls`, `NpHdrA`) are stated by hand.
use std::collections::BTreeSet;

use vlean_circuit::air::Bus;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/apart.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-apart-key-lv",
    "np-apart-key-params",
    "np-apart-params-here",
    "np-apart-params-skip",
    "np-apart-params-shortl",
    "np-apart-params-shortr",
    "np-apart-param-open-abvar",
    "np-apart-param-open-bbvar",
    "np-apart-param-open-afvar",
    "np-apart-param-open-bfvar",
    "np-apart-param-rigid",
    "np-apart-at-direct",
    "np-apart-at-spine",
    "np-apart-at-heads",
    "np-apart-args-here",
    "np-apart-args-skip",
    "np-apart-pair-left",
    "np-apart-pair-right",
    "np-apart-headsat-left",
    "np-apart-headsat-right",
    "np-apart-headdata",
    "np-apart-direct-fvars",
    "np-apart-direct-consts",
    "np-apart-direct-fvar-const",
    "np-apart-direct-const-fvar",
    "np-apart-direct-fvar-app",
    "np-apart-direct-app-fvar",
    "np-apart-direct-const-app",
    "np-apart-direct-app-const",
    "np-apart-direct-lengths",
    "np-apart-inert-fvar",
    "np-apart-inert-family",
    "np-apart-inert-app",
];

/// The ctorRow bundle code.
pub(super) const B: u64 = 2;

pub(super) fn missing(bus: &str) -> String {
    format!("missing structural premise NestedPublic({bus}(")
}

/// Rows over a certificate with the slots of `Nat`, the key `(block, first)`, and the honest
/// derivation builders of this family. Rows and stated facts are added once each.
pub(super) struct Apart {
    pub rows: Rows,
    pub block: u64,
    pub first: u64,
    pub nat: u64,
    pub nat_zero: u64,
    pub nat_succ: u64,
    seen: BTreeSet<String>,
    /// Stated facts left out, to reject at that premise.
    pub skip: Vec<Bus>,
    /// Derive `pair` and `headsat` by their right `||` arm (`x` a proof head, `y` not).
    pub right: bool,
    /// Derive `nonProofHead` of fvar sides by `infer`'s `nph-fvar` and `ends-*` rows.
    pub real_nph: bool,
}

impl Apart {
    pub fn new() -> Self {
        let cert = emit(INDUCTIVES, &["Nat"]);
        let nat = nested::slot_named(&cert, "Nat") as u64;
        let nat_zero = nested::slot_named(&cert, "Nat.zero") as u64;
        let nat_succ = nested::slot_named(&cert, "Nat.succ") as u64;
        let mut rows = Rows::from_certificate(cert);
        let block = rows.exprs(&[]);
        Self {
            rows,
            block,
            first: 1,
            nat,
            nat_zero,
            nat_succ,
            seen: BTreeSet::new(),
            skip: Vec::new(),
            right: false,
            real_nph: false,
        }
    }

    pub fn k(&self) -> [(&'static str, u64); 2] {
        [("block", self.block), ("first", self.first)]
    }

    pub fn row(&mut self, rule: &str, fields: &[(&str, u64)]) {
        if self.seen.insert(format!("{rule}{fields:?}")) {
            self.rows.row(rule, fields);
        }
    }

    /// A keyed row: `(block, first)` and `fields`.
    pub fn krow(&mut self, rule: &str, fields: &[(&str, u64)]) {
        let all = [&self.k()[..], fields].concat();
        self.row(rule, &all);
    }

    pub fn assume(&mut self, bus: Bus, values: &[u64]) {
        if !self.skip.contains(&bus) && self.seen.insert(format!("{bus:?}{values:?}")) {
            self.rows.assume(bus, values);
        }
    }

    /// `Get(entries, i) = entries[i]`: the `get-last` / `get-prev` rows.
    pub fn get(&mut self, entries: &[u64], i: usize) -> u64 {
        let e = entries[i];
        for m in i + 1..=entries.len() {
            let a = self.rows.exprs(&entries[..m]);
            let p = self.rows.exprs(&entries[..m - 1]);
            let fields = [("a", a), ("p", p), ("i", i as u64), ("e", e)];
            if m == i + 1 {
                self.row("get-last", &fields);
            } else {
                self.row(
                    "get-prev",
                    &[&fields[..], &[("tail", entries[m - 1])]].concat(),
                );
            }
        }
        e
    }

    /// `Spine(e) = (head, args)`: the `spine-head` / `spine-app` rows; returns the head and the
    /// argument entries.
    pub fn spine(&mut self, e: u64) -> (u64, Vec<u64>) {
        match self.rows.expr(e).node.clone() {
            ExprNode::App { function, argument } => {
                let (h, args) = self.spine(function);
                let mut out = args.clone();
                out.push(argument);
                let (p, q) = (self.rows.exprs(&args), self.rows.exprs(&out));
                let fields = [
                    ("e", e),
                    ("f", function),
                    ("a", argument),
                    ("h", h),
                    ("as", p),
                    ("as_prime", q),
                ];
                self.row("spine-app", &fields);
                (h, out)
            }
            _ => {
                let nil = self.rows.exprs(&[]);
                self.row("spine-head", &[("e", e), ("as", nil)]);
                (e, Vec::new())
            }
        }
    }

    /// `ApartInert stage2 x` for an fvar / family / app spine; families are stated by `NpStage`.
    pub fn inert(&mut self, x: u64) {
        match self.rows.expr(x).node.clone() {
            ExprNode::Fvar { .. } => self.krow("np-apart-inert-fvar", &[("x", x)]),
            ExprNode::Const { slot, .. } => {
                let (b, f) = (self.block, self.first);
                self.assume(Bus::NpStage, &[b, f, B, slot, 1]);
                self.krow("np-apart-inert-family", &[("x", x)]);
            }
            ExprNode::App { function, .. } => {
                self.inert(function);
                self.krow("np-apart-inert-app", &[("x", x)]);
            }
            node => panic!("not inert: {node:?}"),
        }
    }

    /// `DirectApart x y` by the first constructor that applies.
    pub fn direct(&mut self, x: u64, y: u64) {
        let kind = |rows: &Rows, e: u64| match rows.expr(e).node {
            ExprNode::Fvar { .. } => "fvar",
            ExprNode::Const { .. } => "const",
            ExprNode::App { .. } => "app",
            _ => panic!("no direct case"),
        };
        let (kx, ky) = (kind(&self.rows, x), kind(&self.rows, y));
        let rule = match (kx, ky) {
            ("fvar", "fvar") => "np-apart-direct-fvars".to_string(),
            ("const", "const") => "np-apart-direct-consts".to_string(),
            ("app", "app") => {
                let ((f, xs), (g, ys)) = (self.spine(x), self.spine(y));
                let (xs, ys) = (self.rows.exprs(&xs), self.rows.exprs(&ys));
                let fields = [
                    ("x", x),
                    ("y", y),
                    ("f", f),
                    ("g", g),
                    ("xs", xs),
                    ("ys", ys),
                ];
                self.row("np-apart-direct-lengths", &fields);
                return;
            }
            (l, r) => format!("np-apart-direct-{l}-{r}"),
        };
        self.row(&rule, &[("x", x), ("y", y)]);
    }

    /// The facts `InferAt … d e (sort ·)` and `nonProofHead view e` stated for an apart side.
    fn typed(&mut self, d: u64, e: u64) -> u64 {
        let one = self.rows.zero();
        let one = self.rows.succ(one);
        let ty = self.rows.sort(one);
        let (b, f) = (self.block, self.first);
        self.assume(Bus::NpInfer, &[b, f, B, 0, d, e, ty]);
        ty
    }

    /// `ApartPairAt … d x y`.
    pub fn pair(&mut self, d: u64, x: u64, y: u64) {
        self.inert(x);
        self.inert(y);
        self.assume(Bus::NpNeq, &[x, y]);
        let (tx, ty) = (self.typed(d, x), self.typed(d, y));
        let rule = self.non_proof("np-apart-pair", x, y);
        let fields = [
            ("d", d),
            ("x", x),
            ("y", y),
            ("hx", 0),
            ("hy", 0),
            ("tx", tx),
            ("ty", ty),
        ];
        self.krow(&rule, &fields);
    }

    /// The `nonProofHead` facts of the chosen `||` arm; returns the rule `{base}-{left,right}`.
    fn non_proof(&mut self, base: &str, x: u64, y: u64) -> String {
        let (b, f) = (self.block, self.first);
        if self.real_nph {
            self.nph(x);
            self.nph(y);
            return format!("{base}-{}", if self.right { "right" } else { "left" });
        }
        if self.right {
            self.assume(Bus::NpNonProof, &[b, f, B, x, 0]);
            self.assume(Bus::NpNonProof, &[b, f, B, y, 1]);
            format!("{base}-right")
        } else {
            self.assume(Bus::NpNonProof, &[b, f, B, x, 1]);
            format!("{base}-left")
        }
    }

    /// `nonProofHead view e` of `e = fvar i t` by `infer`'s rows: `nph-fvar` reading
    /// `endsInSort t` from `ends-sort` (a sort) or `ends-other` (neither a sort nor a `∀`).
    fn nph(&mut self, e: u64) {
        let ExprNode::Fvar { level, ty } = self.rows.expr(e).node else {
            panic!("nph of a non-fvar");
        };
        let res = if matches!(self.rows.expr(ty).node, ExprNode::Sort { .. }) {
            self.row("np-infer-ends-sort", &[("e", ty)]);
            1
        } else {
            self.row("np-infer-ends-other", &[("e", ty)]);
            0
        };
        let fields = [("b", B), ("e", e), ("i", level), ("t", ty), ("res", res)];
        self.krow("np-infer-nph-fvar", &fields);
    }

    /// `ApartHeadData … d x` with the type `Sort 1 : Sort 2`.
    pub fn head_data(&mut self, d: u64, x: u64) {
        let (b, f) = (self.block, self.first);
        let z = self.rows.zero();
        let one = self.rows.succ(z);
        let two = self.rows.succ(one);
        let (t, s) = (self.rows.sort(one), self.rows.sort(two));
        self.assume(Bus::NpInfer, &[b, f, B, 0, d, x, t]);
        self.assume(Bus::NpEndsSort, &[t, 1]);
        self.assume(Bus::NpInfer, &[b, f, B, 0, d, t, s]);
        self.assume(Bus::ClEq, &[two, z, 1]);
        let fields = [
            ("d", d),
            ("x", x),
            ("h1", 0),
            ("t", t),
            ("h2", 0),
            ("s", s),
            ("u", two),
            ("z", z),
        ];
        self.krow("np-apart-headdata", &fields);
    }

    /// `ApartHeadsAt … d x y`.
    pub fn heads_at(&mut self, d: u64, x: u64, y: u64) {
        self.inert(x);
        self.inert(y);
        self.assume(Bus::NpNeq, &[x, y]);
        self.direct(x, y);
        let rule = self.non_proof("np-apart-headsat", x, y);
        self.head_data(d, x);
        self.head_data(d, y);
        self.krow(&rule, &[("d", d), ("x", x), ("y", y)]);
    }

    /// `ApartAt … d x y` at height `h` by `direct`.
    pub fn at_direct(&mut self, h: u64, d: u64, x: u64, y: u64) {
        self.pair(d, x, y);
        self.direct(x, y);
        self.krow(
            "np-apart-at-direct",
            &[("h", h), ("d", d), ("x", x), ("y", y)],
        );
    }

    /// The header arrays of a block with one parameter `fvar 0 : Sort 0` and no member: the
    /// fields of `NpHdrA` and the stated fact.
    pub fn hdr_a(&mut self) -> Vec<(&'static str, u64)> {
        self.hdr_a_with(&[])
    }

    /// `hdr_a` with the target holes `t_holes`, so that `|params| + |tHoles|` is `1 + n`.
    pub fn hdr_a_with(&mut self, t_holes: &[u64]) -> Vec<(&'static str, u64)> {
        let s0 = self.rows.sort_zero();
        let p0 = self.rows.fvar(0, s0);
        let params = self.rows.exprs(&[p0]);
        let nil = self.rows.exprs(&[]);
        let t_holes = self.rows.exprs(t_holes);
        let lnil = self.rows.levels(&[]);
        let elim = self.rows.zero();
        let fields = vec![
            ("params", params),
            ("holes", nil),
            ("t_holes", t_holes),
            ("phs", params),
            ("chs", nil),
            ("id_lv", lnil),
            ("sh_lv", lnil),
            ("rec_lv", lnil),
            ("elim", elim),
            ("names", self.block),
            ("recs", nil),
            ("member_apps", nil),
        ];
        let values: Vec<_> = [self.block, self.first]
            .into_iter()
            .chain(fields.iter().map(|(_, v)| *v))
            .collect();
        self.assume(Bus::NpHdrA, &values);
        fields
    }
}

#[test]
fn inert() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    let nat = t.rows.levels(&[]);
    let nat = t.rows.cnst(t.nat, nat);
    let x = t.rows.app(nat, f0);
    t.inert(x);
    t.inert(f0);
    t.rows.accept(&m);
    // Rejected: `inert-fvar` on a sort.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    t.krow("np-apart-inert-fvar", &[("x", s0)]);
    let air = air_of(&m, "np-apart-inert-fvar");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "inert fvar on a sort",
    );
    // Rejected: a family without its stage fact.
    let mut t = Apart::new();
    t.skip.push(Bus::NpStage);
    let lnil = t.rows.levels(&[]);
    let nat = t.rows.cnst(t.nat, lnil);
    t.inert(nat);
    t.rows.reject(
        &m,
        &missing("NpStage"),
        Expect::Bus(Bus::NpStage),
        "family unstaged",
    );
    // Rejected: an application of a sort.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let x = t.rows.app(s0, s0);
    t.krow("np-apart-inert-app", &[("x", x)]);
    t.rows.reject(
        &m,
        &missing("NpApartInert"),
        Expect::Bus(Bus::NpApartInert),
        "app of a non-inert head",
    );
}

#[test]
fn direct() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
    let lnil = t.rows.levels(&[]);
    let (n, z) = (t.rows.cnst(t.nat, lnil), t.rows.cnst(t.nat_zero, lnil));
    let a = t.rows.app(n, f0);
    let aa = t.rows.app(a, f1);
    for (x, y) in [
        (f0, f1),
        (n, z),
        (f0, n),
        (n, f0),
        (f0, a),
        (a, f0),
        (n, a),
        (a, n),
        (a, aa),
    ] {
        t.direct(x, y);
    }
    t.rows.accept(&m);
    // Rejected: each constructor on a pair it does not separate.
    for (rule, left, right) in [
        ("np-apart-direct-fvars", 0, 0),
        ("np-apart-direct-consts", 1, 1),
        ("np-apart-direct-fvar-const", 1, 0),
        ("np-apart-direct-const-fvar", 0, 1),
        ("np-apart-direct-fvar-app", 2, 0),
        ("np-apart-direct-app-fvar", 0, 2),
        ("np-apart-direct-const-app", 2, 1),
        ("np-apart-direct-app-const", 1, 2),
    ] {
        let mut t = Apart::new();
        let s0 = t.rows.sort_zero();
        let f0 = t.rows.fvar(0, s0);
        let lnil = t.rows.levels(&[]);
        let n = t.rows.cnst(t.nat, lnil);
        let a = t.rows.app(n, f0);
        let terms = [f0, n, a];
        t.row(rule, &[("x", terms[left]), ("y", terms[right])]);
        let reason = if rule.ends_with("fvars") || rule.ends_with("consts") {
            "equal"
        } else {
            "shape mismatch"
        };
        t.rows
            .reject(&m, reason, Expect::Air(air_of(&m, rule)), rule);
    }
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
    let (a, b) = (t.rows.app(f0, f1), t.rows.app(f1, f0));
    let ((f, xs), (g, ys)) = (t.spine(a), t.spine(b));
    let (xs, ys) = (t.rows.exprs(&xs), t.rows.exprs(&ys));
    let fields = [
        ("x", a),
        ("y", b),
        ("f", f),
        ("g", g),
        ("xs", xs),
        ("ys", ys),
    ];
    t.row("np-apart-direct-lengths", &fields);
    let air = air_of(&m, "np-apart-direct-lengths");
    t.rows.reject(
        &m,
        "equal argument counts",
        Expect::Air(air),
        "lengths equal",
    );
}

#[test]
fn head_data_and_heads() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
    t.heads_at(2, f0, f1);
    t.rows.accept(&m);
    // Rejected: the type does not end in a sort.
    let mut t = Apart::new();
    t.skip.push(Bus::NpEndsSort);
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    t.head_data(2, f0);
    t.rows.reject(
        &m,
        &missing("NpEndsSort"),
        Expect::Bus(Bus::NpEndsSort),
        "headdata ends",
    );
    // Rejected: the sort of the type is not separated from zero.
    let mut t = Apart::new();
    t.skip.push(Bus::ClEq);
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    t.head_data(2, f0);
    t.rows.reject(
        &m,
        &missing("ClEq"),
        Expect::Bus(Bus::ClEq),
        "headdata without ClEq",
    );
    // Rejected: the second type is not a sort.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    t.head_data(2, f0);
    let z = t.rows.zero();
    let one = t.rows.succ(z);
    let ty = t.rows.sort(one);
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpInfer, &[b, f, B, 0, 2, ty, f0]);
    t.rows.set("np-apart-headdata", 0, "s", f0);
    let air = air_of(&m, "np-apart-headdata");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "headdata type of type not a sort",
    );
    // Rejected: heads not shown directly apart.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
    t.heads_at(2, f0, f1);
    t.rows.remove("np-apart-direct-fvars", 0);
    t.rows.reject(
        &m,
        &missing("NpDirect"),
        Expect::Bus(Bus::NpDirect),
        "headsat not direct",
    );
    // Accepted: the right `||` arm; rejected: each arm on the other arm's facts.
    let mut t = Apart::new();
    t.right = true;
    let s0 = t.rows.sort_zero();
    let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
    t.heads_at(2, f0, f1);
    t.rows.accept(&m);
    for right in [false, true] {
        let mut t = Apart::new();
        t.right = !right;
        let s0 = t.rows.sort_zero();
        let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
        t.heads_at(2, f0, f1);
        let rule = if right {
            "np-apart-headsat-right"
        } else {
            "np-apart-headsat-left"
        };
        let other = if right {
            "np-apart-headsat-left"
        } else {
            "np-apart-headsat-right"
        };
        t.rows.nth(other, 0).rule = rule.into();
        t.rows.reject(
            &m,
            &missing("NpNonProof"),
            Expect::Bus(Bus::NpNonProof),
            rule,
        );
    }
}

#[test]
fn pair() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    t.pair(3, f0, n);
    t.rows.accept(&m);
    // The right `||` arm, and each arm on the other arm's facts.
    for (right, rename) in [(true, None), (false, Some(true)), (true, Some(false))] {
        let mut t = Apart::new();
        t.right = right;
        let s0 = t.rows.sort_zero();
        let f0 = t.rows.fvar(0, s0);
        let lnil = t.rows.levels(&[]);
        let n = t.rows.cnst(t.nat, lnil);
        t.pair(3, f0, n);
        let arm = |right: bool| {
            if right {
                "np-apart-pair-right"
            } else {
                "np-apart-pair-left"
            }
        };
        match rename {
            None => {
                t.rows.accept(&m);
            }
            Some(to) => {
                t.rows.nth(arm(right), 0).rule = arm(to).into();
                let reason = missing("NpNonProof");
                t.rows
                    .reject(&m, &reason, Expect::Bus(Bus::NpNonProof), arm(to));
            }
        }
    }
    // Rejected: a side is not typed.
    let mut t = Apart::new();
    t.skip.push(Bus::NpInfer);
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    t.pair(3, f0, n);
    t.rows.reject(
        &m,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "pair untyped",
    );
    // Rejected: the sides are not structurally different.
    let mut t = Apart::new();
    t.skip.push(Bus::NpNeq);
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    t.pair(3, f0, n);
    t.rows.reject(
        &m,
        &missing("NpNeq"),
        Expect::Bus(Bus::NpNeq),
        "pair without NpNeq",
    );
    // Rejected: a side's type is not a sort.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let f0 = t.rows.fvar(0, s0);
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    t.pair(3, f0, n);
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpInfer, &[b, f, B, 0, 3, f0, f0]);
    t.rows.set("np-apart-pair-left", 0, "tx", f0);
    let air = air_of(&m, "np-apart-pair-left");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "pair type not a sort",
    );
}

#[test]
fn at_and_args() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1, f2) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0), t.rows.fvar(2, s0));
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    // `direct`: `fvar 0` against `Nat`.
    t.at_direct(0, 4, f0, n);
    // `spine`: `f2 f1 (fvar 0)` against `f2 f1 Nat`: skip the level-shaped `f1`, then `here`.
    let (x, y) = (t.rows.apps(f2, &[f1, f0]), t.rows.apps(f2, &[f1, n]));
    t.pair(4, x, y);
    let (xs, ys) = (t.rows.exprs(&[f1, f0]), t.rows.exprs(&[f1, n]));
    t.spine(x);
    t.spine(y);
    let args = |t: &mut Apart, rule: &str, h: u64, j: usize| {
        let (a, b) = (t.get(&[f1, f0], j), t.get(&[f1, n], j));
        let fields = [
            ("h", h),
            ("h_prime", h - 1),
            ("d", 4),
            ("as", xs),
            ("bs", ys),
            ("j", j as u64),
            ("a", a),
            ("b", b),
        ];
        t.krow(rule, &fields);
    };
    args(&mut t, "np-apart-args-here", 1, 1);
    t.assume(Bus::NpLS, &[f1, f1]);
    args(&mut t, "np-apart-args-skip", 2, 0);
    let fields = [
        ("h", 3),
        ("h_prime", 2),
        ("d", 4),
        ("x", x),
        ("y", y),
        ("f", f2),
        ("xs", xs),
        ("ys", ys),
    ];
    t.krow("np-apart-at-spine", &fields);
    // `heads`: `f0 Nat` against `f1 Nat`.
    let (x, y) = (t.rows.app(f0, n), t.rows.app(f1, n));
    t.pair(4, x, y);
    t.heads_at(4, f0, f1);
    let ns = t.rows.exprs(&[n]);
    t.spine(x);
    t.spine(y);
    let fields = [
        ("h", 0),
        ("d", 4),
        ("x", x),
        ("y", y),
        ("f", f0),
        ("g", f1),
        ("xs", ns),
        ("ys", ns),
    ];
    t.krow("np-apart-at-heads", &fields);
    t.rows.accept(&m);

    // Rejected controls on the accepted rows.
    let reject = |edit: &dyn Fn(&mut Apart), reason: &str, expected: Expect, label: &str| {
        let mut t = Apart::new();
        let s0 = t.rows.sort_zero();
        let (f0, f1, f2) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0), t.rows.fvar(2, s0));
        let lnil = t.rows.levels(&[]);
        let n = t.rows.cnst(t.nat, lnil);
        t.at_direct(0, 4, f0, n);
        let (x, y) = (t.rows.apps(f2, &[f1, f0]), t.rows.apps(f2, &[f1, n]));
        t.pair(4, x, y);
        t.spine(x);
        t.spine(y);
        let _ = (x, y);
        edit(&mut t);
        t.rows.reject(&m, reason, expected, label);
    };
    // `direct` without the pair.
    reject(
        &|t| {
            let s0 = t.rows.sort_zero();
            let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
            t.direct(f0, f1);
            t.krow(
                "np-apart-at-direct",
                &[("h", 0), ("d", 4), ("x", f0), ("y", f1)],
            );
        },
        &missing("NpApartPair"),
        Expect::Bus(Bus::NpApartPair),
        "at-direct without its pair",
    );
    // `spine` with different heads.
    reject(
        &|t| {
            let s0 = t.rows.sort_zero();
            let (f0, f1, f2) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0), t.rows.fvar(2, s0));
            let lnil = t.rows.levels(&[]);
            let n = t.rows.cnst(t.nat, lnil);
            let (x, y) = (t.rows.apps(f2, &[f1, f0]), t.rows.apps(f2, &[f1, n]));
            let (xs, ys) = (t.rows.exprs(&[f1, f0]), t.rows.exprs(&[f1, n]));
            let fields = [
                ("h", 3),
                ("h_prime", 2),
                ("d", 4),
                ("x", x),
                ("y", y),
                ("f", f1),
                ("xs", xs),
                ("ys", ys),
            ];
            let (b, f) = (t.block, t.first);
            t.assume(Bus::NpApartArgs, &[b, f, 2, 4, xs, ys, 0]);
            t.krow("np-apart-at-spine", &fields);
        },
        "missing structural premise Spine(",
        Expect::Bus(Bus::Spine),
        "at-spine with another head",
    );
    // `spine` reading its arguments at a height that is not below.
    reject(
        &|t| {
            let s0 = t.rows.sort_zero();
            let (f0, f1, f2) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0), t.rows.fvar(2, s0));
            let lnil = t.rows.levels(&[]);
            let n = t.rows.cnst(t.nat, lnil);
            let (x, y) = (t.rows.apps(f2, &[f1, f0]), t.rows.apps(f2, &[f1, n]));
            let (xs, ys) = (t.rows.exprs(&[f1, f0]), t.rows.exprs(&[f1, n]));
            let (b, f) = (t.block, t.first);
            t.assume(Bus::NpApartArgs, &[b, f, 3, 4, xs, ys, 0]);
            let fields = [
                ("h", 3),
                ("h_prime", 3),
                ("d", 4),
                ("x", x),
                ("y", y),
                ("f", f2),
                ("xs", xs),
                ("ys", ys),
            ];
            t.krow("np-apart-at-spine", &fields);
        },
        "height is not below",
        Expect::Bus(Bus::Range12),
        "at-spine height",
    );
    // `heads` on a pair that is not two applications.
    reject(
        &|t| {
            let s0 = t.rows.sort_zero();
            let f0 = t.rows.fvar(0, s0);
            let lnil = t.rows.levels(&[]);
            let n = t.rows.cnst(t.nat, lnil);
            let nil = t.rows.exprs(&[]);
            t.spine(f0);
            t.spine(n);
            let (b, f) = (t.block, t.first);
            t.assume(Bus::NpApartHeads, &[b, f, 4, f0, n]);
            let fields = [
                ("h", 0),
                ("d", 4),
                ("x", f0),
                ("y", n),
                ("f", f0),
                ("g", n),
                ("xs", nil),
                ("ys", nil),
            ];
            t.krow("np-apart-at-heads", &fields);
        },
        "shape mismatch",
        Expect::Air(air_of(&m, "np-apart-at-heads")),
        "at-heads on atoms",
    );
    // `args-here` reading an apartness that is not derived.
    reject(
        &|t| {
            let s0 = t.rows.sort_zero();
            let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
            let lnil = t.rows.levels(&[]);
            let n = t.rows.cnst(t.nat, lnil);
            let (xs, ys) = (t.rows.exprs(&[f1, f0]), t.rows.exprs(&[f1, n]));
            let (a, b) = (t.get(&[f1, f0], 0), t.get(&[f1, n], 0));
            let fields = [
                ("h", 1),
                ("h_prime", 0),
                ("d", 4),
                ("as", xs),
                ("bs", ys),
                ("j", 0),
                ("a", a),
                ("b", b),
            ];
            t.krow("np-apart-args-here", &fields);
        },
        &missing("NpApart"),
        Expect::Bus(Bus::NpApart),
        "args-here on equal arguments",
    );
    // `args-skip` without the level shape.
    reject(
        &|t| {
            let s0 = t.rows.sort_zero();
            let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
            let lnil = t.rows.levels(&[]);
            let n = t.rows.cnst(t.nat, lnil);
            let (xs, ys) = (t.rows.exprs(&[f1, f0]), t.rows.exprs(&[f1, n]));
            let (a, b) = (t.get(&[f1, f0], 1), t.get(&[f1, n], 1));
            let fields = [
                ("h", 1),
                ("h_prime", 0),
                ("d", 4),
                ("as", xs),
                ("bs", ys),
                ("j", 1),
                ("a", a),
                ("b", b),
            ];
            t.krow("np-apart-args-skip", &fields);
            let (bl, fi) = (t.block, t.first);
            t.assume(Bus::NpApartArgs, &[bl, fi, 0, 4, xs, ys, 2]);
        },
        &missing("NpLS"),
        Expect::Bus(Bus::NpLS),
        "args-skip without LevelShape",
    );
}

#[test]
fn param_and_key() {
    let m = Mutations::new();
    let mut t = Apart::new();
    let hdr = t.hdr_a();
    let (b, f) = (t.block, t.first);
    let s0 = t.rows.sort_zero();
    let p0 = t.rows.fvar(0, s0);
    let params = hdr[0].1;
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    let d = 1; // |params| + |tHoles|
               // `rigid`: `fvar 0` (canonical image `p0`) against `Nat`.
    t.assume(Bus::NpRepF, &[p0, params, p0]);
    t.assume(Bus::NpRepF, &[n, params, n]);
    t.assume(Bus::NpRepConst, &[p0, b, lnil, hdr[2].1, p0]);
    t.assume(Bus::NpRepConst, &[n, b, lnil, hdr[2].1, n]);
    t.at_direct(0, d, p0, n);
    let rigid = [
        ("h", 1),
        ("h_prime", 0),
        ("d", d),
        ("a", p0),
        ("b", n),
        ("ca", p0),
        ("cb", n),
        ("xa", p0),
        ("xb", n),
    ];
    t.krow("np-apart-param-rigid", &[&rigid[..], &hdr[..]].concat());
    // `open`, one row per `&&` arm: `bvar 0` and `fvar 3` against `Nat`, either side.
    let bv = t.rows.bvar(0);
    let f3 = t.rows.fvar(3, s0);
    for (arm, a, b, header) in [
        ("abvar", bv, n, false),
        ("bbvar", n, bv, false),
        ("afvar", f3, n, true),
        ("bfvar", n, f3, true),
    ] {
        let open = [("h", 0), ("d", d), ("a", a), ("b", b)];
        let hdr: &[(&str, u64)] = if header { &hdr } else { &[] };
        t.krow(
            &format!("np-apart-param-open-{arm}"),
            &[&open[..], hdr].concat(),
        );
    }
    // `params`: `[n, fvar 0]` against `[n, Nat]`: skip a literal pair, then `here`; and the
    // short cases.
    let (las, lbs) = ([n, p0], [n, n]);
    let (xs, ys) = (t.rows.exprs(&las), t.rows.exprs(&lbs));
    let (a1, b1) = (t.get(&las, 1), t.get(&lbs, 1));
    let here = [
        ("h", 2),
        ("h_prime", 1),
        ("d", d),
        ("as", xs),
        ("bs", ys),
        ("j", 1),
        ("a", a1),
        ("b", b1),
    ];
    t.krow("np-apart-params-here", &here);
    let (a0, b0) = (t.get(&las, 0), t.get(&lbs, 0));
    t.assume(Bus::NpPairLit, &[b, f, a0, b0]);
    let skip = [
        ("h", 3),
        ("h_prime", 2),
        ("d", d),
        ("as", xs),
        ("bs", ys),
        ("j", 0),
        ("a", a0),
        ("b", b0),
    ];
    t.krow("np-apart-params-skip", &skip);
    let one = t.rows.exprs(&[n]);
    let short = [
        ("h", 0),
        ("d", d),
        ("as", one),
        ("bs", xs),
        ("j", 1),
        ("b", a1),
    ];
    t.krow("np-apart-params-shortl", &short);
    let short = [
        ("h", 0),
        ("d", d),
        ("as", xs),
        ("bs", one),
        ("j", 1),
        ("a", a1),
    ];
    t.krow("np-apart-params-shortr", &short);
    // `key`: class 0 at levels `[]` with parameters `xs`, against `ys` (levels equal) and
    // against levels `[zero]` (levels differ).
    let cls = |t: &mut Apart, c: u64| {
        let fields = [
            ("c", c),
            ("ind", t.nat),
            ("m_lvls", lnil),
            ("m_ds", xs),
            ("n_pc", 2),
            ("n_idx", 0),
            ("member", 0),
            ("n_ctors", 0),
            ("former_ty", s0),
        ];
        let values: Vec<_> = [t.block, t.first]
            .into_iter()
            .chain(fields.iter().map(|(_, v)| *v))
            .collect();
        t.assume(Bus::NpCls, &values);
        fields
    };
    let c0 = cls(&mut t, 0);
    t.assume(Bus::ClEqL, &[lnil, lnil, 0, 2]);
    let key = [&c0[..], &[("us", lnil), ("ds", ys), ("h", 3)], &hdr[..]].concat();
    t.krow("np-apart-key-params", &key);
    let z = t.rows.zero();
    let zs = t.rows.levels(&[z]);
    t.assume(Bus::ClEqL, &[lnil, zs, 0, 1]);
    let key = [&c0[..], &[("us", zs), ("ds", ys)]].concat();
    t.krow("np-apart-key-lv", &key);
    t.rows.accept(&m);

    // Rejected: each `open` arm with each of its premises failing in turn (`p0 = fvar 0`,
    // `f3 = fvar 3`, `bv = bvar 0`, `|pfvs| = 1`).
    for (arm, a, b, expected) in [
        ("abvar", "p0", "p0", None),
        ("bbvar", "bv", "bv", None),
        ("bbvar", "p0", "p0", None),
        ("afvar", "p0", "p0", Some(Bus::Range12)),
        ("afvar", "f3bv", "p0", None),
        ("afvar", "f3", "bv", None),
        ("bfvar", "p0", "p0", Some(Bus::Range12)),
        ("bfvar", "f3", "f3", Some(Bus::Range12)),
        ("bfvar", "p0bv", "f3", None),
        ("bfvar", "p0", "f3bv", None),
    ] {
        let mut t = Apart::new();
        let header = arm.ends_with("fvar");
        let hdr = if header { t.hdr_a() } else { Vec::new() };
        let s0 = t.rows.sort_zero();
        let (p0, f3, bv) = (t.rows.fvar(0, s0), t.rows.fvar(3, s0), t.rows.bvar(0));
        let (f3bv, p0bv) = (t.rows.app(f3, bv), t.rows.app(p0, bv));
        let term = |name: &str| match name {
            "p0" => p0,
            "f3" => f3,
            "bv" => bv,
            "f3bv" => f3bv,
            _ => p0bv,
        };
        let rule = format!("np-apart-param-open-{arm}");
        let fields = [("h", 0), ("d", 1), ("a", term(a)), ("b", term(b))];
        t.krow(&rule, &[&fields[..], &hdr].concat());
        let expected = expected.map_or(Expect::Air(air_of(&m, &rule)), Expect::Bus);
        let label = format!("{rule} on {a}, {b}");
        t.rows
            .reject(&m, "scope arm does not hold", expected, &label);
    }
    // Rejected: `rigid` on a side with a loose bound variable.
    let mut t = Apart::new();
    let hdr = t.hdr_a();
    let bv = t.rows.bvar(0);
    let (b, f) = (t.block, t.first);
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    t.assume(Bus::NpRepF, &[bv, hdr[0].1, bv]);
    t.assume(Bus::NpRepF, &[n, hdr[0].1, n]);
    t.assume(Bus::NpRepConst, &[bv, b, lnil, hdr[2].1, bv]);
    t.assume(Bus::NpRepConst, &[n, b, lnil, hdr[2].1, n]);
    t.assume(Bus::NpApart, &[b, f, 0, 1, bv, n]);
    let rigid = [
        ("h", 1),
        ("h_prime", 0),
        ("d", 1),
        ("a", bv),
        ("b", n),
        ("ca", bv),
        ("cb", n),
        ("xa", bv),
        ("xb", n),
    ];
    t.krow("np-apart-param-rigid", &[&rigid[..], &hdr[..]].concat());
    let air = air_of(&m, "np-apart-param-rigid");
    t.rows.reject(
        &m,
        "out of the parameter scope",
        Expect::Air(air),
        "rigid on bvar",
    );
    // Rejected: `rigid` whose canonical image is not stated (another abstraction).
    let mut t = Apart::new();
    let hdr = t.hdr_a();
    let s0 = t.rows.sort_zero();
    let p0 = t.rows.fvar(0, s0);
    let (b, f) = (t.block, t.first);
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    t.assume(Bus::NpRepF, &[p0, hdr[0].1, p0]);
    t.assume(Bus::NpRepF, &[n, hdr[0].1, n]);
    t.assume(Bus::NpRepConst, &[n, b, lnil, hdr[2].1, n]);
    t.assume(Bus::NpApart, &[b, f, 0, 1, p0, n]);
    t.skip.push(Bus::NpRepConst);
    let rigid = [
        ("h", 1),
        ("h_prime", 0),
        ("d", 1),
        ("a", p0),
        ("b", n),
        ("ca", p0),
        ("cb", n),
        ("xa", p0),
        ("xb", n),
    ];
    t.krow("np-apart-param-rigid", &[&rigid[..], &hdr[..]].concat());
    t.rows.reject(
        &m,
        &missing("NpRepConst"),
        Expect::Bus(Bus::NpRepConst),
        "rigid without targetAbs",
    );
    // Rejected: `params-skip` without the literal pair.
    let mut t = Apart::new();
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    let xs = t.rows.exprs(&[n]);
    let (b, f) = (t.block, t.first);
    let a0 = t.get(&[n], 0);
    t.assume(Bus::NpParamsApart, &[b, f, 0, 1, xs, xs, 1]);
    let skip = [
        ("h", 1),
        ("h_prime", 0),
        ("d", 1),
        ("as", xs),
        ("bs", xs),
        ("j", 0),
        ("a", a0),
        ("b", a0),
    ];
    t.krow("np-apart-params-skip", &skip);
    t.rows.reject(
        &m,
        &missing("NpPairLit"),
        Expect::Bus(Bus::NpPairLit),
        "skip unpaired",
    );
    // Rejected: `params-here` without the parameter apartness.
    let mut t = Apart::new();
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    let xs = t.rows.exprs(&[n]);
    let a0 = t.get(&[n], 0);
    let here = [
        ("h", 1),
        ("h_prime", 0),
        ("d", 1),
        ("as", xs),
        ("bs", xs),
        ("j", 0),
        ("a", a0),
        ("b", a0),
    ];
    t.krow("np-apart-params-here", &here);
    t.rows.reject(
        &m,
        &missing("NpParamApart"),
        Expect::Bus(Bus::NpParamApart),
        "here without apartness",
    );
    // Rejected: `shortl` / `shortr` where both sides have an entry at `j`.
    for rule in ["np-apart-params-shortl", "np-apart-params-shortr"] {
        let mut t = Apart::new();
        let lnil = t.rows.levels(&[]);
        let n = t.rows.cnst(t.nat, lnil);
        let xs = t.rows.exprs(&[n]);
        let x = t.get(&[n], 0);
        let side = if rule.ends_with("shortl") { "b" } else { "a" };
        t.krow(
            rule,
            &[
                ("h", 0),
                ("d", 1),
                ("as", xs),
                ("bs", xs),
                ("j", 0),
                (side, x),
            ],
        );
        t.rows
            .reject(&m, "shape mismatch", Expect::Bus(Bus::Range12), rule);
    }
    // Rejected: `key-lv` with levels that are equal, `key-params` with levels that differ.
    for (rule, res) in [("np-apart-key-lv", 2), ("np-apart-key-params", 1)] {
        let mut t = Apart::new();
        let hdr = t.hdr_a();
        let s0 = t.rows.sort_zero();
        let lnil = t.rows.levels(&[]);
        let xs = t.rows.exprs(&[]);
        let fields = [
            ("c", 0),
            ("ind", t.nat),
            ("m_lvls", lnil),
            ("m_ds", xs),
            ("n_pc", 0),
            ("n_idx", 0),
            ("member", 0),
            ("n_ctors", 0),
            ("former_ty", s0),
        ];
        let values: Vec<_> = [t.block, t.first]
            .into_iter()
            .chain(fields.iter().map(|(_, v)| *v))
            .collect();
        t.assume(Bus::NpCls, &values);
        t.assume(Bus::ClEqL, &[lnil, lnil, 0, res]);
        let (b, f) = (t.block, t.first);
        t.assume(Bus::NpParamsApart, &[b, f, 0, 1, xs, xs, 0]);
        let key = if rule == "np-apart-key-lv" {
            [&fields[..], &[("us", lnil), ("ds", xs)]].concat()
        } else {
            [&fields[..], &[("us", lnil), ("ds", xs), ("h", 0)], &hdr[..]].concat()
        };
        t.krow(rule, &key);
        t.rows
            .reject(&m, &missing("ClEqL"), Expect::Bus(Bus::ClEqL), rule);
    }
}

/// The right `||` arm of `pair` and `headsat` with `nonProofHead` from `infer`'s rows: `x = fvar
/// 6 : P` with `P = fvar 5 : Sort 0` (not a sort, so `false`), `y = fvar 7 : Sort 0` (`true`).
#[test]
fn non_proof_right_arm_from_infer() {
    let m = Mutations::new();
    let build = |rule: &str, x_sort: bool, y_sort: bool| {
        let mut t = Apart::new();
        t.right = true;
        t.real_nph = true;
        let s0 = t.rows.sort_zero();
        let p = t.rows.fvar(5, s0);
        let (tx, ty) = (if x_sort { s0 } else { p }, if y_sort { s0 } else { p });
        let (x, y) = (t.rows.fvar(6, tx), t.rows.fvar(7, ty));
        if rule == "pair" {
            t.pair(3, x, y);
        } else {
            t.heads_at(3, x, y);
        }
        t
    };
    for rule in ["pair", "headsat"] {
        build(rule, false, true).rows.accept(&m);
        // `x` is not a proof head (its type ends in a sort); `y` is one.
        for (x_sort, y_sort) in [(true, true), (false, false)] {
            let label = format!("{rule}-right on ({x_sort}, {y_sort})");
            build(rule, x_sort, y_sort).rows.reject(
                &m,
                &missing("NpNonProof"),
                Expect::Bus(Bus::NpNonProof),
                &label,
            );
        }
    }
}

/// `headsat` with each of its premises missing in turn, on both `||` arms (review: the
/// `x ≠ y` premise, either side's inertness, either side's head data).
#[test]
fn heads_at_premises() {
    let m = Mutations::new();
    for right in [false, true] {
        let build = |skip: Option<Bus>| {
            let mut t = Apart::new();
            t.right = right;
            t.skip.extend(skip);
            let s0 = t.rows.sort_zero();
            let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
            t.heads_at(2, f0, f1);
            t
        };
        let arm = if right { "right" } else { "left" };
        let t = build(Some(Bus::NpNeq));
        t.rows.reject(
            &m,
            &missing("NpNeq"),
            Expect::Bus(Bus::NpNeq),
            &format!("headsat-{arm} without x ≠ y"),
        );
        for (rule, nth, bus) in [
            ("np-apart-inert-fvar", 0, "NpApartInert"),
            ("np-apart-inert-fvar", 1, "NpApartInert"),
            ("np-apart-headdata", 0, "NpHeadData"),
            ("np-apart-headdata", 1, "NpHeadData"),
        ] {
            let mut t = build(None);
            t.rows.remove(rule, nth);
            let expected = if bus == "NpApartInert" {
                Bus::NpApartInert
            } else {
                Bus::NpHeadData
            };
            t.rows.reject(
                &m,
                &missing(bus),
                Expect::Bus(expected),
                &format!("headsat-{arm} without {rule} {nth}"),
            );
        }
    }
}

/// `key-params` reads `ParamsApartAt` at depth `|params| + |tHoles|`: accepted with one target
/// hole (depth 2), refused at the depth without it, and refused without the fact.
#[test]
fn key_params_depth() {
    let m = Mutations::new();
    let build = |depth: Option<u64>| {
        let mut t = Apart::new();
        let s0 = t.rows.sort_zero();
        let hole = t.rows.fvar(1, s0);
        let hdr = t.hdr_a_with(&[hole]);
        let lnil = t.rows.levels(&[]);
        let xs = t.rows.exprs(&[]);
        let fields = [
            ("c", 0),
            ("ind", t.nat),
            ("m_lvls", lnil),
            ("m_ds", xs),
            ("n_pc", 0),
            ("n_idx", 0),
            ("member", 0),
            ("n_ctors", 0),
            ("former_ty", s0),
        ];
        let values: Vec<_> = [t.block, t.first]
            .into_iter()
            .chain(fields.iter().map(|(_, v)| *v))
            .collect();
        t.assume(Bus::NpCls, &values);
        t.assume(Bus::ClEqL, &[lnil, lnil, 0, 2]);
        let (b, f) = (t.block, t.first);
        if let Some(depth) = depth {
            t.assume(Bus::NpParamsApart, &[b, f, 0, depth, xs, xs, 0]);
        }
        let key = [&fields[..], &[("us", lnil), ("ds", xs), ("h", 0)], &hdr[..]].concat();
        t.krow("np-apart-key-params", &key);
        t
    };
    build(Some(2)).rows.accept(&m);
    for (depth, label) in [(Some(1), "at |params| alone"), (None, "without the fact")] {
        build(depth).rows.reject(
            &m,
            &missing("NpParamsApart"),
            Expect::Bus(Bus::NpParamsApart),
            &format!("key-params {label}"),
        );
    }
}

/// `at-spine` and `at-heads` require equal argument counts: `f2 f1 (fvar 0)` against `f2 Nat`
/// (one head), and `f0 Nat Nat` against `f1 Nat` (two heads), with every other premise stated.
#[test]
fn at_spine_and_heads_lengths() {
    let m = Mutations::new();
    // `at-spine`.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1, f2) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0), t.rows.fvar(2, s0));
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    let (x, y) = (t.rows.apps(f2, &[f1, f0]), t.rows.app(f2, n));
    t.pair(4, x, y);
    t.spine(x);
    t.spine(y);
    let (xs, ys) = (t.rows.exprs(&[f1, f0]), t.rows.exprs(&[n]));
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpApartArgs, &[b, f, 2, 4, xs, ys, 0]);
    let fields = [
        ("h", 3),
        ("h_prime", 2),
        ("d", 4),
        ("x", x),
        ("y", y),
        ("f", f2),
        ("xs", xs),
        ("ys", ys),
    ];
    t.krow("np-apart-at-spine", &fields);
    let air = air_of(&m, "np-apart-at-spine");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "at-spine with unequal argument counts",
    );
    // `at-heads`.
    let mut t = Apart::new();
    let s0 = t.rows.sort_zero();
    let (f0, f1) = (t.rows.fvar(0, s0), t.rows.fvar(1, s0));
    let lnil = t.rows.levels(&[]);
    let n = t.rows.cnst(t.nat, lnil);
    let (x, y) = (t.rows.apps(f0, &[n, n]), t.rows.app(f1, n));
    t.pair(4, x, y);
    t.spine(x);
    t.spine(y);
    let (xs, ys) = (t.rows.exprs(&[n, n]), t.rows.exprs(&[n]));
    let (b, f) = (t.block, t.first);
    t.assume(Bus::NpApartHeads, &[b, f, 4, f0, f1]);
    let fields = [
        ("h", 0),
        ("d", 4),
        ("x", x),
        ("y", y),
        ("f", f0),
        ("g", f1),
        ("xs", xs),
        ("ys", ys),
    ];
    t.krow("np-apart-at-heads", &fields);
    let air = air_of(&m, "np-apart-at-heads");
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "at-heads with unequal argument counts",
    );
}
