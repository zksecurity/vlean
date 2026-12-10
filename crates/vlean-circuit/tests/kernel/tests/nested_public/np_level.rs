//! Controls of the `level` rules (`docs/nested-public/level.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.
use vlean_cert::{ArrayNode, Level as StoredLevel, LevelNode, Row};
use vlean_circuit::air::Bus;
use vlean_conleche::level::{self as cl, Level as Cl};

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/level.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-level-neq-kind",
    "np-level-neq-param",
    "np-level-neq-succ",
    "np-level-neq-max-l",
    "np-level-neq-max-r",
    "np-level-neq-imax-l",
    "np-level-neq-imax-r",
    "np-level-lvneqa-len",
    "np-level-lvneqa-at",
    "np-level-subst-zero",
    "np-level-subst-succ",
    "np-level-subst-max",
    "np-level-subst-imax",
    "np-level-subst-hit",
    "np-level-subst-keep",
    "np-level-substa-nil",
    "np-level-substa-snoc",
    "np-level-subst1-zero",
    "np-level-subst1-succ",
    "np-level-subst1-max",
    "np-level-subst1-imax",
    "np-level-subst1-hit",
    "np-level-subst1-keep",
    "np-level-comb-zl",
    "np-level-comb-zr",
    "np-level-comb-succ",
    "np-level-comb-max",
    "np-level-simp-zero",
    "np-level-simp-param",
    "np-level-simp-succ",
    "np-level-simp-max",
    "np-level-simp-imax-z",
    "np-level-simp-imax-one",
    "np-level-simp-imax-rz",
    "np-level-simp-imax-rsucc",
    "np-level-simp-imax-keep",
];

// Store access.

/// The stored node of level `id`.
fn node(rows: &Rows, id: u64) -> LevelNode {
    let store = &rows.certificate().stores.levels;
    let row = store
        .rows
        .iter()
        .find(|row| row.id(store.providers) == Some(id));
    row.unwrap_or_else(|| panic!("no level {id}"))
        .node
        .node
        .clone()
}

/// The stored cell of level array `id`.
fn cell(rows: &Rows, id: u64) -> (ArrayNode, u64) {
    let store = &rows.certificate().stores.level_arrays;
    let row = store
        .rows
        .iter()
        .find(|row| row.id(store.providers) == Some(id));
    let array = &row.unwrap_or_else(|| panic!("no level array {id}")).node;
    (array.node.clone(), array.len)
}

/// The entries of level array `id`, from the front.
fn entries(rows: &Rows, id: u64) -> Vec<u64> {
    match cell(rows, id).0 {
        ArrayNode::Nil => Vec::new(),
        ArrayNode::Snoc { prefix, entry } => {
            let mut out = entries(rows, prefix);
            out.push(entry);
            out
        }
    }
}

/// A second stored copy of level `id`, with its own id (the stores are not deduplicated).
fn duplicate(rows: &mut Rows, id: u64) -> u64 {
    let node = node(rows, id);
    let store = &mut rows.certificate_mut().stores.levels;
    let (lpb, seq) = {
        let row = store
            .rows
            .iter()
            .find(|row| row.id(store.providers) == Some(id));
        let seq = store.rows.iter().map(|row| row.seq + 1).max().unwrap();
        (row.unwrap().node.lpb, seq)
    };
    store.rows.push(Row {
        seq,
        tag: 0,
        node: StoredLevel { node, lpb },
    });
    seq * u64::from(store.providers)
}

/// Store a con-leche level (parameter names are raw indices, N1 A2).
fn store(rows: &mut Rows, l: &Cl) -> u64 {
    match l {
        Cl::Zero => rows.zero(),
        Cl::Param(i) => rows.param(*i),
        Cl::Succ(l) => {
            let l = store(rows, l);
            rows.succ(l)
        }
        Cl::Max(l, r) => {
            let (l, r) = (store(rows, l), store(rows, r));
            rows.max(l, r)
        }
        Cl::IMax(l, r) => {
            let (l, r) = (store(rows, l), store(rows, r));
            rows.imax(l, r)
        }
    }
}

/// Add the `lget` rows deriving `LGet(a, i) = e` and return `e`.
fn lget(rows: &mut Rows, a: u64, i: u64) -> u64 {
    let ArrayNode::Snoc { prefix, entry } = cell(rows, a).0 else {
        panic!("index {i} outside the level array {a}");
    };
    let len = cell(rows, prefix).1;
    if i == len {
        rows.row(
            "lget-last",
            &[("a", a), ("p", prefix), ("e", entry), ("i", i)],
        );
        entry
    } else {
        let e = lget(rows, prefix, i);
        let fields = [("a", a), ("p", prefix), ("e", e), ("i", i), ("tail", entry)];
        rows.row("lget-prev", &fields);
        e
    }
}

// Derivations: each adds the honest rows of one relation, choosing the rule as the source does.

/// Add the rows deriving `ClNeq(l, r)` when the stored levels differ structurally; return whether
/// they do.
fn neq(rows: &mut Rows, l: u64, r: u64) -> bool {
    let base = [("l", l), ("r", r)];
    let rule = match (node(rows, l), node(rows, r)) {
        (LevelNode::Zero, LevelNode::Zero) => return false,
        (LevelNode::Param { index: i }, LevelNode::Param { index: j }) if i == j => return false,
        (LevelNode::Param { .. }, LevelNode::Param { .. }) => "np-level-neq-param",
        (LevelNode::Succ { level: a }, LevelNode::Succ { level: x }) => {
            if !neq(rows, a, x) {
                return false;
            }
            "np-level-neq-succ"
        }
        (LevelNode::Max { left: a, right: b }, LevelNode::Max { left: x, right: y })
        | (LevelNode::Imax { left: a, right: b }, LevelNode::Imax { left: x, right: y }) => {
            let max = matches!(node(rows, l), LevelNode::Max { .. });
            match (neq(rows, a, x), max) {
                (true, true) => "np-level-neq-max-l",
                (true, false) => "np-level-neq-imax-l",
                (false, _) if !neq(rows, b, y) => return false,
                (false, true) => "np-level-neq-max-r",
                (false, false) => "np-level-neq-imax-r",
            }
        }
        _ => "np-level-neq-kind",
    };
    rows.row(rule, &base);
    true
}

/// Add the rows deriving `NpLvNeqA(us, vs)` when the stored lists differ; return whether they do.
fn lv_neq_a(rows: &mut Rows, us: u64, vs: u64) -> bool {
    let (xs, ys) = (entries(rows, us), entries(rows, vs));
    if xs.len() != ys.len() {
        rows.row("np-level-lvneqa-len", &[("us", us), ("vs", vs)]);
        return true;
    }
    for (i, (&a, &b)) in xs.iter().zip(&ys).enumerate() {
        if neq(rows, a, b) {
            let i = i as u64;
            let (a, b) = (lget(rows, us, i), lget(rows, vs, i));
            let fields = [("us", us), ("vs", vs), ("i", i), ("a", a), ("b", b)];
            rows.row("np-level-lvneqa-at", &fields);
            return true;
        }
    }
    false
}

/// Add the rows deriving `NpLSubst(l, us) = out` and return `out`.
fn subst(rows: &mut Rows, l: u64, us: u64) -> u64 {
    let (rule, out) = match node(rows, l) {
        LevelNode::Zero => ("np-level-subst-zero", rows.zero()),
        LevelNode::Succ { level } => {
            let x = subst(rows, level, us);
            ("np-level-subst-succ", rows.succ(x))
        }
        LevelNode::Max { left, right } => {
            let (x, y) = (subst(rows, left, us), subst(rows, right, us));
            ("np-level-subst-max", rows.max(x, y))
        }
        LevelNode::Imax { left, right } => {
            let (x, y) = (subst(rows, left, us), subst(rows, right, us));
            ("np-level-subst-imax", rows.imax(x, y))
        }
        LevelNode::Param { index } if index < cell(rows, us).1 => {
            ("np-level-subst-hit", lget(rows, us, index))
        }
        LevelNode::Param { index } => ("np-level-subst-keep", rows.param(index)),
    };
    rows.row(rule, &[("l", l), ("us", us), ("out", out)]);
    out
}

/// Add the rows deriving `NpLSubstA(vs, us) = out` and return `out`.
fn subst_a(rows: &mut Rows, vs: u64, us: u64) -> u64 {
    let out = match cell(rows, vs).0 {
        ArrayNode::Nil => {
            let out = rows.levels(&[]);
            rows.row(
                "np-level-substa-nil",
                &[("vs", vs), ("us", us), ("out", out)],
            );
            return out;
        }
        ArrayNode::Snoc { prefix, entry } => {
            let p = subst_a(rows, prefix, us);
            let x = subst(rows, entry, us);
            let mut items = entries(rows, p);
            items.push(x);
            rows.levels(&items)
        }
    };
    rows.row(
        "np-level-substa-snoc",
        &[("vs", vs), ("us", us), ("out", out)],
    );
    out
}

/// Add the rows deriving `NpLSubst1(l, p, v) = out` and return `out`.
fn subst1(rows: &mut Rows, l: u64, p: u64, v: u64) -> u64 {
    let (rule, out) = match node(rows, l) {
        LevelNode::Zero => ("np-level-subst1-zero", rows.zero()),
        LevelNode::Succ { level } => {
            let x = subst1(rows, level, p, v);
            ("np-level-subst1-succ", rows.succ(x))
        }
        LevelNode::Max { left, right } => {
            let (x, y) = (subst1(rows, left, p, v), subst1(rows, right, p, v));
            ("np-level-subst1-max", rows.max(x, y))
        }
        LevelNode::Imax { left, right } => {
            let (x, y) = (subst1(rows, left, p, v), subst1(rows, right, p, v));
            ("np-level-subst1-imax", rows.imax(x, y))
        }
        LevelNode::Param { index } if index == p => {
            rows.row("np-level-subst1-hit", &[("l", l), ("p", p), ("v", v)]);
            return v;
        }
        LevelNode::Param { index } => ("np-level-subst1-keep", rows.param(index)),
    };
    rows.row(rule, &[("l", l), ("p", p), ("v", v), ("out", out)]);
    out
}

/// Add the rows deriving `ClComb(a, b) = out` and return `out`.
fn comb(rows: &mut Rows, a: u64, b: u64) -> u64 {
    let base = [("a", a), ("b", b)];
    let (rule, out) = match (node(rows, a), node(rows, b)) {
        (LevelNode::Zero, _) => {
            rows.row("np-level-comb-zl", &base);
            return b;
        }
        (_, LevelNode::Zero) => {
            rows.row("np-level-comb-zr", &base);
            return a;
        }
        (LevelNode::Succ { level: x }, LevelNode::Succ { level: y }) => {
            let inner = comb(rows, x, y);
            ("np-level-comb-succ", rows.succ(inner))
        }
        _ => ("np-level-comb-max", rows.max(a, b)),
    };
    rows.row(rule, &[base.as_slice(), &[("out", out)]].concat());
    out
}

/// Add the rows deriving `ClSimp(l) = out` and return `out`.
fn simp(rows: &mut Rows, l: u64) -> u64 {
    let (rule, fields, out) = match node(rows, l) {
        LevelNode::Zero => ("np-level-simp-zero", vec![], rows.zero()),
        LevelNode::Param { index } => ("np-level-simp-param", vec![], rows.param(index)),
        LevelNode::Succ { level } => {
            let y = simp(rows, level);
            ("np-level-simp-succ", vec![], rows.succ(y))
        }
        LevelNode::Max { left, right } => {
            let (xs, ys) = (simp(rows, left), simp(rows, right));
            let out = comb(rows, xs, ys);
            ("np-level-simp-max", vec![("xs", xs), ("ys", ys)], out)
        }
        LevelNode::Imax { left, right } => {
            let (ls, rs) = (simp(rows, left), simp(rows, right));
            let pair = vec![("ls", ls), ("rs", rs)];
            let one = matches!(node(rows, ls), LevelNode::Succ { level } if node(rows, level) == LevelNode::Zero);
            if node(rows, ls) == LevelNode::Zero || one {
                let rule = if one {
                    "np-level-simp-imax-one"
                } else {
                    "np-level-simp-imax-z"
                };
                rows.row(rule, &[&[("l", l)], pair.as_slice()].concat());
                return rs;
            }
            match node(rows, rs) {
                LevelNode::Zero => ("np-level-simp-imax-rz", pair, rows.zero()),
                LevelNode::Succ { .. } => {
                    let out = comb(rows, ls, rs);
                    ("np-level-simp-imax-rsucc", pair, out)
                }
                _ => ("np-level-simp-imax-keep", pair, rows.imax(ls, rs)),
            }
        }
    };
    let fields = [&[("l", l), ("out", out)], fields.as_slice()].concat();
    rows.row(rule, &fields);
    out
}

// Generated inputs.

/// A small deterministic generator (xorshift), so that a failure reproduces.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }

    /// A level of depth at most `depth` over the parameters `0..params`.
    fn level(&mut self, depth: u32, params: u64) -> Cl {
        let pick = self.below(if depth == 0 { 2 } else { 5 });
        match pick {
            0 => Cl::Zero,
            1 => cl::param(self.below(params)),
            2 => cl::succ(self.level(depth - 1, params)),
            3 => cl::max(self.level(depth - 1, params), self.level(depth - 1, params)),
            _ => cl::imax(self.level(depth - 1, params), self.level(depth - 1, params)),
        }
    }

    /// A pair of levels, often equal or differing in one place, so that both verdicts occur.
    fn pair(&mut self, depth: u32) -> (Cl, Cl) {
        let l = self.level(depth, 3);
        let r = match self.below(3) {
            0 => l.clone(),
            1 => self.level(depth, 3),
            _ => cl::subst(&[self.below(3)], &[self.level(1, 3)], &l),
        };
        (l, r)
    }
}

const MISSING: &str = "missing structural premise NestedPublic(";

fn missing(bus: &str) -> String {
    format!("{MISSING}{bus}(")
}

// ClNeq.

#[test]
fn neq_kind() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    assert!(neq(&mut rows, z, p));
    rows.accept(&m);
    // Rejected: two stored copies of `zero` are one constructor.
    let mut rows = Rows::new();
    let z = rows.zero();
    let z2 = duplicate(&mut rows, z);
    rows.row("np-level-neq-kind", &[("l", z), ("r", z2)]);
    let air = air_of(&m, "np-level-neq-kind");
    rows.reject(&m, "of one constructor", Expect::Air(air), "kind on zero");
}

#[test]
fn neq_param() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (a, b) = (rows.param(0), rows.param(1));
    assert!(neq(&mut rows, a, b));
    rows.accept(&m);
    // Rejected: two stored copies of `param 1`.
    let b2 = duplicate(&mut rows, b);
    rows.row("np-level-neq-param", &[("l", b), ("r", b2)]);
    let air = air_of(&m, "np-level-neq-param");
    rows.reject(&m, "on one parameter", Expect::Air(air), "param on copies");
}

/// A rejected control of a recursive `neq` rule: the children at `side` are equal.
fn neq_child(rule: &str, build: fn(&mut Rows, u64, u64) -> u64, side: usize) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (l, r) = if side == 0 {
        (build(&mut rows, p, z), build(&mut rows, q, z))
    } else {
        (build(&mut rows, z, p), build(&mut rows, z, q))
    };
    assert!(neq(&mut rows, l, r));
    assert_eq!(rows.nth(rule, 0).rule, rule);
    rows.accept(&m);
    // Rejected: the other side differs, this one does not.
    let (l, r) = if side == 0 {
        (build(&mut rows, z, p), build(&mut rows, z, q))
    } else {
        (build(&mut rows, p, z), build(&mut rows, q, z))
    };
    rows.row(rule, &[("l", l), ("r", r)]);
    rows.reject(&m, &missing("ClNeq"), Expect::Bus(Bus::ClNeq), rule);
}

#[test]
fn neq_succ() {
    neq_child("np-level-neq-succ", |rows, a, _| rows.succ(a), 0);
    // Rejected: `succ` against `max` is not the `succ` case.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let (l, r) = (rows.succ(p), rows.max(z, p));
    assert!(neq(&mut rows, p, z));
    rows.row("np-level-neq-succ", &[("l", l), ("r", r)]);
    let air = air_of(&m, "np-level-neq-succ");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "succ against max");
}

#[test]
fn neq_max_l() {
    neq_child("np-level-neq-max-l", |rows, a, b| rows.max(a, b), 0);
}

#[test]
fn neq_max_r() {
    neq_child("np-level-neq-max-r", |rows, a, b| rows.max(a, b), 1);
}

#[test]
fn neq_imax_l() {
    neq_child("np-level-neq-imax-l", |rows, a, b| rows.imax(a, b), 0);
}

#[test]
fn neq_imax_r() {
    neq_child("np-level-neq-imax-r", |rows, a, b| rows.imax(a, b), 1);
}

/// On generated pairs, `ClNeq` is derived exactly when con-leche's structural equality fails,
/// and never for two stored copies of one level.
#[test]
fn neq_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let mut verdicts = [0; 2];
    for case in 0..48 {
        let (a, b) = rng.pair(3);
        let (l, r) = (store(&mut rows, &a), store(&mut rows, &b));
        let derived = neq(&mut rows, l, r);
        assert_eq!(derived, a != b, "case {case}: {a:?} {b:?}");
        verdicts[usize::from(derived)] += 1;
        let copy = duplicate(&mut rows, l);
        assert!(!neq(&mut rows, l, copy), "case {case}: copy of {a:?}");
    }
    assert!(verdicts[0] > 8 && verdicts[1] > 8, "{verdicts:?}");
    rows.accept(&m);
}

// NpLvNeqA.

#[test]
fn lvneqa_len() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let z = rows.zero();
    let (us, vs) = (rows.levels(&[z]), rows.levels(&[z, z]));
    assert!(lv_neq_a(&mut rows, us, vs));
    rows.accept(&m);
    // Rejected: two lists of one length.
    let p = rows.param(0);
    let vs = rows.levels(&[p]);
    rows.row("np-level-lvneqa-len", &[("us", us), ("vs", vs)]);
    let air = air_of(&m, "np-level-lvneqa-len");
    rows.reject(
        &m,
        "of one length",
        Expect::Air(air),
        "len on equal lengths",
    );
}

#[test]
fn lvneqa_at() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (us, vs) = (rows.levels(&[z, p]), rows.levels(&[z, q]));
    assert!(lv_neq_a(&mut rows, us, vs));
    rows.accept(&m);
    // Rejected: position 0 holds `zero` in both.
    lget(&mut rows, us, 0);
    lget(&mut rows, vs, 0);
    let fields = [("us", us), ("vs", vs), ("i", 0), ("a", z), ("b", z)];
    rows.row("np-level-lvneqa-at", &fields);
    rows.reject(
        &m,
        &missing("ClNeq"),
        Expect::Bus(Bus::ClNeq),
        "at on equal entries",
    );
    // Rejected: an entry that is not at the index.
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (us, vs) = (rows.levels(&[z, p]), rows.levels(&[z, q]));
    lget(&mut rows, us, 1);
    assert!(neq(&mut rows, p, q));
    let fields = [("us", us), ("vs", vs), ("i", 1), ("a", p), ("b", q)];
    rows.row("np-level-lvneqa-at", &fields);
    rows.reject(
        &m,
        "missing structural premise LGet",
        Expect::Bus(Bus::LGet),
        "at without lget",
    );
}

/// On generated pairs of lists, `NpLvNeqA` is derived exactly when the lists differ.
#[test]
fn lvneqa_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for case in 0..32 {
        let n = rng.below(3) as usize;
        let mut xs = Vec::new();
        let mut ys = Vec::new();
        for _ in 0..n {
            let (a, b) = rng.pair(2);
            xs.push(a);
            ys.push(if rng.below(4) == 0 {
                b
            } else {
                xs.last().unwrap().clone()
            });
        }
        if rng.below(5) == 0 {
            ys.push(Cl::Zero);
        }
        let us: Vec<_> = xs.iter().map(|l| store(&mut rows, l)).collect();
        let vs: Vec<_> = ys.iter().map(|l| store(&mut rows, l)).collect();
        let (us, vs) = (rows.levels(&us), rows.levels(&vs));
        assert_eq!(lv_neq_a(&mut rows, us, vs), xs != ys, "case {case}");
    }
    rows.accept(&m);
}

// NpLSubst.

#[test]
fn subst_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let us = rows.levels(&[p]);
    assert_eq!(subst(&mut rows, z, us), z);
    rows.accept(&m);
    // Rejected: `zero` is sent to a parameter.
    rows.row("np-level-subst-zero", &[("l", z), ("us", us), ("out", p)]);
    let air = air_of(&m, "np-level-subst-zero");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "zero to param");
}

#[test]
fn subst_succ() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let l = rows.succ(p);
    let us = rows.levels(&[z]);
    assert_eq!(subst(&mut rows, l, us), rows.succ(z));
    rows.accept(&m);
    // Rejected: the parameter under `succ` is kept.
    rows.row("np-level-subst-succ", &[("l", l), ("us", us), ("out", l)]);
    rows.reject(
        &m,
        &missing("NpLSubst"),
        Expect::Bus(Bus::NpLSubst),
        "succ keeps param",
    );
}

fn subst_binary(max: bool) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let build = |rows: &mut Rows, a, b| if max { rows.max(a, b) } else { rows.imax(a, b) };
    let l = build(&mut rows, p, q);
    let us = rows.levels(&[q, z]);
    let expected = build(&mut rows, q, z);
    assert_eq!(subst(&mut rows, l, us), expected);
    rows.accept(&m);
    // Rejected: the right side is not substituted.
    let rule = if max {
        "np-level-subst-max"
    } else {
        "np-level-subst-imax"
    };
    let out = build(&mut rows, q, q);
    rows.row(rule, &[("l", l), ("us", us), ("out", out)]);
    rows.reject(&m, &missing("NpLSubst"), Expect::Bus(Bus::NpLSubst), rule);
}

#[test]
fn subst_max() {
    subst_binary(true);
}

#[test]
fn subst_imax() {
    subst_binary(false);
}

#[test]
fn subst_hit() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(1));
    let one = rows.succ(z);
    let us = rows.levels(&[z, one]);
    assert_eq!(subst(&mut rows, p, us), one);
    rows.accept(&m);
    // Rejected: `param 1` against a one-entry list has no value.
    let us = rows.levels(&[z]);
    rows.row("np-level-subst-hit", &[("l", p), ("us", us), ("out", z)]);
    rows.reject(
        &m,
        "missing structural premise LGet",
        Expect::Bus(Bus::LGet),
        "hit past the list",
    );
}

#[test]
fn subst_keep() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(1));
    let us = rows.levels(&[z]);
    assert_eq!(subst(&mut rows, p, us), p);
    rows.accept(&m);
    // Rejected: `param 0` is kept although the list has a value for it.
    let p0 = rows.param(0);
    rows.row("np-level-subst-keep", &[("l", p0), ("us", us), ("out", p0)]);
    rows.reject(
        &m,
        "at a substituted position",
        Expect::Bus(Bus::Range12),
        "keep a hit",
    );
}

/// On generated levels and lists, `NpLSubst` gives con-leche's `subst` at the positional names.
#[test]
fn subst_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0xd1b5_4a32_d192_ed03);
    for case in 0..48 {
        let l = rng.level(3, 4);
        let vs: Vec<_> = (0..rng.below(4)).map(|_| rng.level(1, 2)).collect();
        let ks: Vec<_> = (0..vs.len() as u64).collect();
        let expected = cl::subst(&ks, &vs, &l);
        let us: Vec<_> = vs.iter().map(|v| store(&mut rows, v)).collect();
        let (l, us) = (store(&mut rows, &l), rows.levels(&us));
        let out = subst(&mut rows, l, us);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

// NpLSubstA.

#[test]
fn substa_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let z = rows.zero();
    let (nil, us) = (rows.levels(&[]), rows.levels(&[z]));
    assert_eq!(subst_a(&mut rows, nil, us), nil);
    rows.accept(&m);
    // Rejected: the image of `[]` has an entry.
    rows.row(
        "np-level-substa-nil",
        &[("vs", nil), ("us", us), ("out", us)],
    );
    let air = air_of(&m, "np-level-substa-nil");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "nil to a cell");
}

#[test]
fn substa_snoc() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (vs, us) = (rows.levels(&[q, p]), rows.levels(&[z]));
    let expected = rows.levels(&[q, z]);
    assert_eq!(subst_a(&mut rows, vs, us), expected);
    rows.accept(&m);
    // Rejected: the last entry is kept.
    rows.row(
        "np-level-substa-snoc",
        &[("vs", vs), ("us", us), ("out", vs)],
    );
    rows.reject(
        &m,
        &missing("NpLSubst"),
        Expect::Bus(Bus::NpLSubst),
        "snoc keeps entry",
    );
}

// NpLSubst1.

#[test]
fn subst1_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    assert_eq!(subst1(&mut rows, z, 0, p), z);
    rows.accept(&m);
    // Rejected: `zero` is sent to the value.
    let fields = [("l", z), ("p", 0), ("v", p), ("out", p)];
    rows.row("np-level-subst1-zero", &fields);
    let air = air_of(&m, "np-level-subst1-zero");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "zero to the value");
}

#[test]
fn subst1_succ() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(2));
    let l = rows.succ(p);
    assert_eq!(subst1(&mut rows, l, 2, z), rows.succ(z));
    rows.accept(&m);
    // Rejected: the parameter under `succ` is kept.
    let fields = [("l", l), ("p", 2), ("v", z), ("out", l)];
    rows.row("np-level-subst1-succ", &fields);
    rows.reject(
        &m,
        &missing("NpLSubst1"),
        Expect::Bus(Bus::NpLSubst1),
        "succ keeps p",
    );
}

fn subst1_binary(max: bool) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    let one = rows.succ(p);
    let build = |rows: &mut Rows, a, b| if max { rows.max(a, b) } else { rows.imax(a, b) };
    let l = build(&mut rows, p, q);
    let expected = build(&mut rows, p, one);
    assert_eq!(subst1(&mut rows, l, 1, one), expected);
    rows.accept(&m);
    // Rejected: the left side is substituted too, although it is another parameter.
    let rule = if max {
        "np-level-subst1-max"
    } else {
        "np-level-subst1-imax"
    };
    let out = build(&mut rows, one, one);
    rows.row(rule, &[("l", l), ("p", 1), ("v", one), ("out", out)]);
    rows.reject(&m, &missing("NpLSubst1"), Expect::Bus(Bus::NpLSubst1), rule);
}

#[test]
fn subst1_max() {
    subst1_binary(true);
}

#[test]
fn subst1_imax() {
    subst1_binary(false);
}

#[test]
fn subst1_hit() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(3));
    assert_eq!(subst1(&mut rows, p, 3, z), z);
    rows.accept(&m);
    // Rejected: `param 3` is not the parameter 2.
    rows.row("np-level-subst1-hit", &[("l", p), ("p", 2), ("v", z)]);
    let air = air_of(&m, "np-level-subst1-hit");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "hit another parameter",
    );
}

#[test]
fn subst1_keep() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(3));
    assert_eq!(subst1(&mut rows, p, 2, z), p);
    rows.accept(&m);
    // Rejected: `param 3` kept at `p = 3`.
    rows.row(
        "np-level-subst1-keep",
        &[("l", p), ("p", 3), ("v", z), ("out", p)],
    );
    let air = air_of(&m, "np-level-subst1-keep");
    rows.reject(
        &m,
        "at the substituted parameter",
        Expect::Air(air),
        "keep p",
    );
}

/// On generated levels, `NpLSubst1` gives con-leche's `subst [p] [v]`, at the two values
/// `byCases` substitutes.
#[test]
fn subst1_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x6a09_e667_f3bc_c908);
    for case in 0..48 {
        let l = rng.level(3, 3);
        let p = rng.below(3);
        let v = if case % 2 == 0 {
            Cl::Zero
        } else {
            cl::succ(cl::param(p))
        };
        let expected = cl::subst(&[p], std::slice::from_ref(&v), &l);
        let (l, v) = (store(&mut rows, &l), store(&mut rows, &v));
        let out = subst1(&mut rows, l, p, v);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

// ClComb.

#[test]
fn comb_zl() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    assert_eq!(comb(&mut rows, z, p), p);
    rows.accept(&m);
    // Rejected: `a` is not `zero`.
    rows.row("np-level-comb-zl", &[("a", p), ("b", z)]);
    let air = air_of(&m, "np-level-comb-zl");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "zl on a param");
}

#[test]
fn comb_zr() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    assert_eq!(comb(&mut rows, p, z), p);
    rows.accept(&m);
    // Rejected: `combining zero zero` is the first case.
    rows.row("np-level-comb-zr", &[("a", z), ("b", z)]);
    let air = air_of(&m, "np-level-comb-zr");
    rows.reject(&m, "earlier case", Expect::Air(air), "zr on two zeros");
}

#[test]
fn comb_succ() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    let (a, b) = (rows.succ(p), rows.succ(q));
    let inner = rows.max(p, q);
    assert_eq!(comb(&mut rows, a, b), rows.succ(inner));
    rows.accept(&m);
    // Rejected: the inner `combining` is claimed to be `max p p`.
    let wrong = rows.max(p, p);
    let out = rows.succ(wrong);
    rows.row("np-level-comb-succ", &[("a", a), ("b", b), ("out", out)]);
    rows.reject(
        &m,
        &missing("ClComb"),
        Expect::Bus(Bus::ClComb),
        "succ inner",
    );
}

#[test]
fn comb_max() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let a = rows.succ(z);
    assert_eq!(comb(&mut rows, a, p), rows.max(a, p));
    rows.accept(&m);
    // Rejected: two `succ`s go to the third case.
    let b = rows.succ(p);
    let out = rows.max(a, b);
    rows.row("np-level-comb-max", &[("a", a), ("b", b), ("out", out)]);
    let air = air_of(&m, "np-level-comb-max");
    rows.reject(&m, "earlier case", Expect::Air(air), "max of two succs");
}

/// On generated pairs, `ClComb` gives con-leche's `combining`.
#[test]
fn comb_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0xbb67_ae85_84ca_a73b);
    for case in 0..48 {
        let (a, b) = (rng.level(3, 3), rng.level(3, 3));
        let expected = cl::combining(a.clone(), b.clone());
        let (a, b) = (store(&mut rows, &a), store(&mut rows, &b));
        let out = comb(&mut rows, a, b);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}

// ClSimp.

#[test]
fn simp_zero() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    assert_eq!(simp(&mut rows, z), z);
    rows.accept(&m);
    // Rejected: `zero` simplifies to a parameter.
    rows.row("np-level-simp-zero", &[("l", z), ("out", p)]);
    let air = air_of(&m, "np-level-simp-zero");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "zero to param");
}

#[test]
fn simp_param() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    assert_eq!(simp(&mut rows, p), p);
    rows.accept(&m);
    // Rejected: another parameter.
    rows.row("np-level-simp-param", &[("l", p), ("out", q)]);
    let air = air_of(&m, "np-level-simp-param");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "param renamed");
}

#[test]
fn simp_succ() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let inner = rows.max(z, p);
    let l = rows.succ(inner);
    assert_eq!(simp(&mut rows, l), rows.succ(p));
    rows.accept(&m);
    // Rejected: the `max` under `succ` is kept.
    rows.row("np-level-simp-succ", &[("l", l), ("out", l)]);
    rows.reject(
        &m,
        &missing("ClSimp"),
        Expect::Bus(Bus::ClSimp),
        "succ keeps max",
    );
}

#[test]
fn simp_max() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let l = rows.max(p, z);
    assert_eq!(simp(&mut rows, l), p);
    rows.accept(&m);
    // Rejected: the `max` is kept although `combining` drops the `zero`.
    let fields = [("l", l), ("out", l), ("xs", p), ("ys", z)];
    rows.row("np-level-simp-max", &fields);
    rows.reject(&m, &missing("ClComb"), Expect::Bus(Bus::ClComb), "max kept");
}

/// An `imax` simplification control: `accepted` builds a level that `rule` simplifies, and
/// `rejected` one that `rule` must refuse at its AIR only.
fn simp_imax(rule: &str, accepted: fn(&mut Rows) -> u64, rejected: fn(&mut Rows) -> u64) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let l = accepted(&mut rows);
    simp(&mut rows, l);
    assert_eq!(rows.nth(rule, 0).rule, rule);
    rows.accept(&m);
    let l = rejected(&mut rows);
    let LevelNode::Imax { left, right } = node(&rows, l) else {
        unreachable!()
    };
    let (ls, rs) = (simp(&mut rows, left), simp(&mut rows, right));
    let mut fields = vec![("l", l), ("ls", ls), ("rs", rs)];
    if !rule.ends_with("-z") && !rule.ends_with("-one") {
        let out = match rule {
            "np-level-simp-imax-rz" => rows.zero(),
            "np-level-simp-imax-rsucc" => comb(&mut rows, ls, rs),
            _ => rows.imax(ls, rs),
        };
        fields.push(("out", out));
    }
    rows.row(rule, &fields);
    let air = air_of(&m, rule);
    let reason = if rule.ends_with("-z") || rule.ends_with("-one") {
        "shape mismatch"
    } else {
        "earlier case"
    };
    rows.reject(&m, reason, Expect::Air(air), rule);
}

#[test]
fn simp_imax_z() {
    // Accepted: `imax zero p`; rejected: `imax p q`, whose `ls` is not `zero`.
    simp_imax(
        "np-level-simp-imax-z",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            rows.imax(z, p)
        },
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            rows.imax(p, q)
        },
    );
}

#[test]
fn simp_imax_one() {
    // Rejected: `imax (succ (succ zero)) q`, whose `ls` is two.
    simp_imax(
        "np-level-simp-imax-one",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let one = rows.succ(z);
            rows.imax(one, p)
        },
        |rows| {
            let (z, q) = (rows.zero(), rows.param(1));
            let one = rows.succ(z);
            let two = rows.succ(one);
            rows.imax(two, q)
        },
    );
}

#[test]
fn simp_imax_rz() {
    // Rejected: `imax zero zero`, which the first case takes.
    simp_imax(
        "np-level-simp-imax-rz",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            rows.imax(p, z)
        },
        |rows| {
            let z = rows.zero();
            rows.imax(z, z)
        },
    );
}

#[test]
fn simp_imax_rsucc() {
    // Rejected: `imax (succ zero) (succ p)`, which the second case takes.
    simp_imax(
        "np-level-simp-imax-rsucc",
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            let r = rows.succ(q);
            rows.imax(p, r)
        },
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let (one, r) = (rows.succ(z), rows.succ(p));
            rows.imax(one, r)
        },
    );
}

#[test]
fn simp_imax_keep() {
    // Rejected: `imax p (succ q)`, which `combining` takes.
    simp_imax(
        "np-level-simp-imax-keep",
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            rows.imax(p, q)
        },
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            let r = rows.succ(q);
            rows.imax(p, r)
        },
    );
}

/// On generated levels, `ClSimp` gives con-leche's `simplify`.
#[test]
fn simp_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x3c6e_f372_fe94_f82b);
    for case in 0..48 {
        let l = rng.level(4, 3);
        let expected = cl::simplify(&l);
        let l = store(&mut rows, &l);
        let out = simp(&mut rows, l);
        assert_eq!(out, store(&mut rows, &expected), "case {case}");
    }
    rows.accept(&m);
}
