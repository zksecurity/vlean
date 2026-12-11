//! Controls of the `level` rules (`docs/nested-public/level.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror.
use std::rc::Rc;
use vlean_cert::{ArrayNode, Level as StoredLevel, LevelNode, Row};
use vlean_circuit::air::Bus;

use vlean_conleche::expr::{self as ce, Expr as ClExpr};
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
    "np-level-lvneqa-nil-cons",
    "np-level-lvneqa-cons-nil",
    "np-level-lvneqa-head",
    "np-level-lvneqa-tail",
    "np-level-lconcat-nil",
    "np-level-lconcat-snoc",
    "np-level-subst-zero",
    "np-level-subst-succ",
    "np-level-subst-max",
    "np-level-subst-imax",
    "np-level-subst-hit",
    "np-level-subst-keep",
    "np-level-substa-nil",
    "np-level-substa-cons",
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
    "np-level-leq-fuel0",
    "np-level-leq-ztrue",
    "np-level-leq-zfalse",
    "np-level-leq-pp",
    "np-level-leq-pz",
    "np-level-leq-zp",
    "np-level-leq-succl",
    "np-level-leq-succr",
    "np-level-leq-maxl-t",
    "np-level-leq-maxl-f",
    "np-level-leq-maxl-n",
    "np-level-leq-pmax-t",
    "np-level-leq-pmax-f",
    "np-level-leq-pmax-n",
    "np-level-leq-zmax-t",
    "np-level-leq-zmax-f",
    "np-level-leq-zmax-n",
    "np-level-leq-imaxeq",
    "np-level-leq-ir-ii",
    "np-level-leq-ir-im",
    "np-level-leq-ir-rii",
    "np-level-leq-ir-rim",
    "np-level-leq-ir-none",
    "np-level-leq-ir-pl",
    "np-level-leq-ir-pr",
    "np-level-bc-first-stop",
    "np-level-bc-second",
    "np-level-leqtop",
    "np-level-eq-id",
    "np-level-eq-simp",
    "np-level-eq-leq-t",
    "np-level-eq-leq-f",
    "np-level-eql-both-end",
    "np-level-eql-one-end",
    "np-level-eql-step-t",
    "np-level-eql-step-stop",
    "np-level-never",
    "np-level-lvleq-id",
    "np-level-lvleq-sort",
    "np-level-lvleq-const",
    "np-level-lvleq-app",
    "np-level-lvleq-lam",
    "np-level-lvleq-pi",
    "np-level-lvleq-let",
    "np-level-lvleq-proj",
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

/// Store a con-leche level (parameter names are raw indices, `docs/nested-public/contract.md` §0,
/// "Level representation").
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

/// Add the rows deriving `LConcat(a, b) = out` and return `out`.
fn lconcat(rows: &mut Rows, a: u64, b: u64) -> u64 {
    match cell(rows, b).0 {
        ArrayNode::Nil => {
            rows.row("np-level-lconcat-nil", &[("a", a), ("b", b)]);
            a
        }
        ArrayNode::Snoc { prefix, entry } => {
            let q = lconcat(rows, a, prefix);
            let mut items = entries(rows, q);
            items.push(entry);
            let out = rows.levels(&items);
            let fields = [
                ("a", a),
                ("b", b),
                ("p", prefix),
                ("q", q),
                ("out", out),
                ("x", entry),
            ];
            rows.row("np-level-lconcat-snoc", &fields);
            out
        }
    }
}

/// `xs = x :: tail`, with the `LConcat` rows: `[nil, [x], x, tail]`.
fn uncons(rows: &mut Rows, xs: u64) -> [u64; 4] {
    let items = entries(rows, xs);
    let nil = rows.levels(&[]);
    let (single, tail) = (rows.levels(&items[..1]), rows.levels(&items[1..]));
    assert_eq!(lconcat(rows, single, tail), xs);
    [nil, single, items[0], tail]
}

/// Add the rows deriving `NpLvNeqA(us, vs)` when the stored lists differ; return whether they do.
fn lv_neq_a(rows: &mut Rows, us: u64, vs: u64) -> bool {
    let base = [("us", us), ("vs", vs)];
    match (entries(rows, us).is_empty(), entries(rows, vs).is_empty()) {
        (true, true) => false,
        (true, false) => {
            rows.row("np-level-lvneqa-nil-cons", &base);
            true
        }
        (false, true) => {
            rows.row("np-level-lvneqa-cons-nil", &base);
            true
        }
        (false, false) => {
            let [nil, su, a, ru] = uncons(rows, us);
            let [_, sv, b, rv] = uncons(rows, vs);
            if neq(rows, a, b) {
                let parts = [("nil", nil), ("a", a), ("b", b), ("su", su), ("sv", sv)];
                let fields = [&base[..], &parts, &[("ru", ru), ("rv", rv)]].concat();
                rows.row("np-level-lvneqa-head", &fields);
                true
            } else if lv_neq_a(rows, ru, rv) {
                assert_eq!(a, b, "interned equal heads");
                let parts = [
                    ("nil", nil),
                    ("a", a),
                    ("single", su),
                    ("ru", ru),
                    ("rv", rv),
                ];
                rows.row("np-level-lvneqa-tail", &[&base[..], &parts].concat());
                true
            } else {
                false
            }
        }
    }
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
    if entries(rows, vs).is_empty() {
        let out = rows.levels(&[]);
        rows.row(
            "np-level-substa-nil",
            &[("vs", vs), ("us", us), ("out", out)],
        );
        return out;
    }
    let [nil, single, a, rest] = uncons(rows, vs);
    let a2 = subst(rows, a, us);
    let rest2 = subst_a(rows, rest, us);
    let single2 = rows.levels(&[a2]);
    let items = [vec![a2], entries(rows, rest2)].concat();
    let out = rows.levels(&items);
    assert_eq!(lconcat(rows, single2, rest2), out);
    let fields = [
        ("vs", vs),
        ("us", us),
        ("out", out),
        ("nil", nil),
        ("a", a),
        ("single", single),
        ("rest", rest),
        ("a_prime", a2),
        ("single_prime", single2),
        ("rest_prime", rest2),
    ];
    rows.row("np-level-substa-cons", &fields);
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

/// The offset of the `Int` encoding (`docs/nested-public/contract.md` §0).
const BIAS: i64 = 1 << 20;

/// The `Option Bool` code (`docs/nested-public/contract.md` §0) of a con-leche verdict.
fn code(verdict: Option<bool>) -> u64 {
    verdict.map_or(0, |v| 1 + u64::from(v))
}

/// Add the rows deriving `ClLeq(f, l, r, diff) = res` and return `res`, choosing the case as
/// `leqCore` does.
fn leq(rows: &mut Rows, f: u64, l: u64, r: u64, diff: i64) -> u64 {
    let d = (diff + BIAS) as u64;
    if f == 0 {
        rows.row("np-level-leq-fuel0", &[("l", l), ("r", r), ("diff", d)]);
        return 0;
    }
    let base = [("f", f), ("l", l), ("r", r), ("diff", d)];
    let push = |rows: &mut Rows, case: &str, extra: &[(&str, u64)]| {
        rows.row(
            &format!("np-level-leq-{case}"),
            &[&base[..], extra].concat(),
        );
    };
    let (ln, rn) = (node(rows, l), node(rows, r));
    if ln == LevelNode::Zero && diff >= 0 {
        push(rows, "ztrue", &[]);
        return 2;
    }
    if rn == LevelNode::Zero && diff < 0 {
        push(rows, "zfalse", &[]);
        return 1;
    }
    let fuel = f - 1;
    // `rest`, in source order.
    let (case, res) = match (ln.clone(), rn.clone()) {
        (LevelNode::Param { index: a }, LevelNode::Param { index: x }) => {
            let res = 1 + u64::from(a == x && diff >= 0);
            push(rows, "pp", &[("res", res)]);
            return res;
        }
        (LevelNode::Param { .. }, LevelNode::Zero) => ("pz", 1),
        (LevelNode::Zero, LevelNode::Param { .. }) => {
            let res = 1 + u64::from(diff >= 0);
            push(rows, "zp", &[("res", res)]);
            return res;
        }
        (LevelNode::Succ { level }, _) => {
            let res = leq(rows, fuel, level, r, diff - 1);
            push(rows, "succl", &[("res", res)]);
            return res;
        }
        (_, LevelNode::Succ { level }) => {
            let res = leq(rows, fuel, l, level, diff + 1);
            push(rows, "succr", &[("res", res)]);
            return res;
        }
        (LevelNode::Max { left, right }, _) => match leq(rows, fuel, left, r, diff) {
            2 => {
                let res = leq(rows, fuel, right, r, diff);
                push(rows, "maxl-t", &[("res", res)]);
                return res;
            }
            1 => ("maxl-f", 1),
            _ => ("maxl-n", 0),
        },
        (LevelNode::Param { .. } | LevelNode::Zero, LevelNode::Max { left, right }) => {
            let head = if ln == LevelNode::Zero {
                "zmax"
            } else {
                "pmax"
            };
            match leq(rows, fuel, l, left, diff) {
                2 => (if head == "zmax" { "zmax-t" } else { "pmax-t" }, 2),
                1 => {
                    let res = leq(rows, fuel, l, right, diff);
                    push(rows, &format!("{head}-f"), &[("res", res)]);
                    return res;
                }
                _ => (if head == "zmax" { "zmax-n" } else { "pmax-n" }, 0),
            }
        }
        (LevelNode::Imax { left: a, right: b }, LevelNode::Imax { left: x, right: y })
            if a == x && b == y && diff >= 0 =>
        {
            ("imaxeq", 2)
        }
        _ => return imax_rules(rows, f, l, r, diff),
    };
    push(rows, case, &[]);
    res
}

/// Add the rows deriving `ClByCases(f, p, l, r, diff) = res` and return `res`: both calls at
/// fuel `f`, the second only after `some true`.
fn by_cases(rows: &mut Rows, f: u64, p: u64, l: u64, r: u64, diff: i64) -> u64 {
    let z = rows.zero();
    let (l0, r0) = (subst1(rows, l, p, z), subst1(rows, r, p, z));
    let (ls0, rs0) = (simp(rows, l0), simp(rows, r0));
    let first = leq(rows, f, ls0, rs0, diff);
    let d = (diff + BIAS) as u64;
    let base = [("f", f), ("p", p), ("l", l), ("r", r), ("diff", d)];
    let zero = [("z", z), ("l0", l0), ("r0", r0), ("ls0", ls0), ("rs0", rs0)];
    if first != 2 {
        let fields = [&base[..], &zero, &[("res", first)]].concat();
        rows.row("np-level-bc-first-stop", &fields);
        return first;
    }
    let q = rows.param(p);
    let sp = rows.succ(q);
    let (l1, r1) = (subst1(rows, l, p, sp), subst1(rows, r, p, sp));
    let (ls1, rs1) = (simp(rows, l1), simp(rows, r1));
    let res = leq(rows, f, ls1, rs1, diff);
    let succ = [
        ("sp", sp),
        ("l1", l1),
        ("r1", r1),
        ("ls1", ls1),
        ("rs1", rs1),
    ];
    let fields = [&base[..], &zero, &succ, &[("res", res)]].concat();
    rows.row("np-level-bc-second", &fields);
    res
}

/// `imaxRules` (see [`leq`]).
fn imax_rules(rows: &mut Rows, f: u64, l: u64, r: u64, diff: i64) -> u64 {
    let (ln, rn) = (node(rows, l), node(rows, r));
    let w = match (ln.clone(), rn.clone()) {
        (LevelNode::Imax { left: a, right: b }, LevelNode::Imax { left: x, right: y }) => {
            if neq(rows, a, x) {
                1
            } else if neq(rows, b, y) {
                2
            } else {
                3
            }
        }
        _ => 0,
    };
    let right = |rows: &Rows, n: &LevelNode| match *n {
        LevelNode::Imax { left, right } => Some((left, node(rows, right))),
        _ => None,
    };
    let (lr, rr) = (right(rows, &ln), right(rows, &rn));
    let fuel = f - 1;
    let d = (diff + BIAS) as u64;
    let base = [("f", f), ("l", l), ("r", r), ("diff", d), ("w", w)];
    let push = |rows: &mut Rows, case: &str, extra: &[(&str, u64)]| {
        rows.row(
            &format!("np-level-leq-{case}"),
            &[&base[..], extra].concat(),
        );
    };
    let pair = |rows: &mut Rows, [p, q, s, t]: [u64; 4]| {
        let (i1, i2) = (rows.imax(p, q), rows.imax(s, t));
        rows.max(i1, i2)
    };
    match (lr, rr) {
        (Some((_, LevelNode::Param { index: p })), _) => {
            let res = by_cases(rows, fuel, p, l, r, diff);
            push(rows, "ir-pl", &[("res", res)]);
            res
        }
        (_, Some((_, LevelNode::Param { index: p }))) => {
            let res = by_cases(rows, fuel, p, l, r, diff);
            push(rows, "ir-pr", &[("res", res)]);
            res
        }
        (Some((a, LevelNode::Imax { left: x, right: y })), _) => {
            let l2 = pair(rows, [a, y, x, y]);
            let res = leq(rows, fuel, l2, r, diff);
            push(rows, "ir-ii", &[("res", res), ("l2", l2)]);
            res
        }
        (Some((a, LevelNode::Max { left: x, right: y })), _) => {
            let m = pair(rows, [a, x, a, y]);
            let ms = simp(rows, m);
            let res = leq(rows, fuel, ms, r, diff);
            push(rows, "ir-im", &[("res", res), ("m", m), ("ms", ms)]);
            res
        }
        (_, Some((x, LevelNode::Imax { left: j, right: k }))) => {
            let r2 = pair(rows, [x, k, j, k]);
            let res = leq(rows, fuel, l, r2, diff);
            push(rows, "ir-rii", &[("res", res), ("r2", r2)]);
            res
        }
        (_, Some((x, LevelNode::Max { left: j, right: k }))) => {
            let m = pair(rows, [x, j, x, k]);
            let ms = simp(rows, m);
            let res = leq(rows, fuel, l, ms, diff);
            push(rows, "ir-rim", &[("res", res), ("m", m), ("ms", ms)]);
            res
        }
        _ => {
            push(rows, "ir-none", &[]);
            0
        }
    }
}

/// Add the rows deriving `ClLeqTop(l, r) = res` and return `res`.
fn leq_top(rows: &mut Rows, l: u64, r: u64) -> u64 {
    let (ls, rs) = (simp(rows, l), simp(rows, r));
    let res = leq(rows, 10000, ls, rs, 0);
    let fields = [("l", l), ("r", r), ("ls", ls), ("rs", rs), ("res", res)];
    rows.row("np-level-leqtop", &fields);
    res
}

/// Add the rows deriving `ClEq(l, r) = res` and return `res`.
fn eq(rows: &mut Rows, l: u64, r: u64) -> u64 {
    if l == r {
        rows.row("np-level-eq-id", &[("l", l), ("r", r)]);
        return 2;
    }
    let (ls, rs) = (simp(rows, l), simp(rows, r));
    if ls == rs {
        rows.row("np-level-eq-simp", &[("l", l), ("r", r), ("s", ls)]);
        return 2;
    }
    assert!(neq(rows, ls, rs));
    let first = leq_top(rows, l, r);
    let (rule, res) = if first == 2 {
        ("np-level-eq-leq-t", leq_top(rows, r, l))
    } else {
        ("np-level-eq-leq-f", first)
    };
    let fields = [("l", l), ("r", r), ("ls", ls), ("rs", rs), ("res", res)];
    rows.row(rule, &fields);
    res
}

/// Add the rows deriving `ClEqL(us, vs, j) = res` and return `res`.
fn eq_l(rows: &mut Rows, us: u64, vs: u64, j: u64) -> u64 {
    let (xs, ys) = (entries(rows, us), entries(rows, vs));
    let base = [("us", us), ("vs", vs), ("j", j)];
    match (xs.get(j as usize), ys.get(j as usize)) {
        (None, None) => {
            rows.row("np-level-eql-both-end", &base);
            2
        }
        (Some(&a), Some(&b)) => {
            lget(rows, us, j);
            lget(rows, vs, j);
            let first = eq(rows, a, b);
            let (rule, res) = if first == 2 {
                ("np-level-eql-step-t", eq_l(rows, us, vs, j + 1))
            } else {
                ("np-level-eql-step-stop", first)
            };
            let fields = [&base[..], &[("a", a), ("b", b), ("res", res)]].concat();
            rows.row(rule, &fields);
            res
        }
        (x, _) => {
            let side = u64::from(x.is_some());
            let fields = [&base[..], &[("side", side)]].concat();
            rows.row("np-level-eql-one-end", &fields);
            1
        }
    }
}

/// Add the rows deriving `NpLvlEq(a, b)` when `Expr.lvlEq a b` holds; return whether it does
///.
fn lvl_eq(rows: &mut Rows, a: u64, b: u64) -> bool {
    if a == b {
        rows.row("np-level-lvleq-id", &[("a", a), ("b", b)]);
        return true;
    }
    let pairs = |rows: &mut Rows, pairs: &[(u64, u64)]| -> bool {
        for &(x, y) in pairs {
            if !lvl_eq(rows, x, y) {
                return false;
            }
        }
        true
    };
    let (x, y) = (rows.expr(a).node.clone(), rows.expr(b).node.clone());
    let (rule, holds) = match (x, y) {
        (ExprNode::Sort { level: u }, ExprNode::Sort { level: v }) => ("sort", eq(rows, u, v) == 2),
        (
            ExprNode::Const {
                slot: c,
                levels: us,
            },
            ExprNode::Const {
                slot: d,
                levels: vs,
            },
        ) => ("const", c == d && eq_l(rows, us, vs, 0) == 2),
        (
            ExprNode::App {
                function: f,
                argument: x,
            },
            ExprNode::App {
                function: g,
                argument: y,
            },
        ) => ("app", pairs(rows, &[(f, g), (x, y)])),
        (ExprNode::Lam { domain: t, body: x }, ExprNode::Lam { domain: u, body: y }) => {
            ("lam", pairs(rows, &[(t, u), (x, y)]))
        }
        (ExprNode::Pi { domain: t, body: x }, ExprNode::Pi { domain: u, body: y }) => {
            ("pi", pairs(rows, &[(t, u), (x, y)]))
        }
        (
            ExprNode::Let {
                ty: t,
                value: v,
                body: x,
            },
            ExprNode::Let {
                ty: u,
                value: w,
                body: y,
            },
        ) => ("let", pairs(rows, &[(t, u), (v, w), (x, y)])),
        (
            ExprNode::Proj {
                structure: s,
                index: i,
                target: x,
            },
            ExprNode::Proj {
                structure: t,
                index: j,
                target: y,
            },
        ) => ("proj", s == t && i == j && lvl_eq(rows, x, y)),
        _ => return false,
    };
    if holds {
        rows.row(&format!("np-level-lvleq-{rule}"), &[("a", a), ("b", b)]);
    }
    holds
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
    // Rejected: this side does not differ (for `-l` the right side does; for `-r`, whose left
    // sides must be one id, nothing differs).
    let (l, r) = if side == 0 {
        (build(&mut rows, z, p), build(&mut rows, z, q))
    } else {
        (build(&mut rows, p, z), build(&mut rows, p, z))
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
fn lvneqa_nil_cons() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let z = rows.zero();
    let (us, vs) = (rows.levels(&[]), rows.levels(&[z]));
    assert!(lv_neq_a(&mut rows, us, vs));
    rows.accept(&m);
    // Rejected: `us` is not empty.
    rows.row("np-level-lvneqa-nil-cons", &[("us", vs), ("vs", vs)]);
    let air = air_of(&m, "np-level-lvneqa-nil-cons");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "nil-cons on two cells",
    );
}

#[test]
fn lvneqa_cons_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let z = rows.zero();
    let (us, vs) = (rows.levels(&[z]), rows.levels(&[]));
    assert!(lv_neq_a(&mut rows, us, vs));
    rows.accept(&m);
    // Rejected: both lists are empty.
    rows.row("np-level-lvneqa-cons-nil", &[("us", vs), ("vs", vs)]);
    let air = air_of(&m, "np-level-lvneqa-cons-nil");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "cons-nil on two nils",
    );
}

#[test]
fn lvneqa_head() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    // The heads decide before the lengths are compared.
    let (us, vs) = (rows.levels(&[z, p]), rows.levels(&[p]));
    assert!(lv_neq_a(&mut rows, us, vs));
    assert_eq!(count(&rows, "np-level-lvneqa-head"), 1);
    rows.accept(&m);
    // Rejected: both heads are `zero`.
    let vs = rows.levels(&[z, q]);
    let [nil, su, a, ru] = uncons(&mut rows, us);
    let [_, sv, b, rv] = uncons(&mut rows, vs);
    let fields = [
        ("us", us),
        ("vs", vs),
        ("nil", nil),
        ("a", a),
        ("b", b),
        ("su", su),
        ("sv", sv),
        ("ru", ru),
        ("rv", rv),
    ];
    rows.row("np-level-lvneqa-head", &fields);
    rows.reject(
        &m,
        &missing("ClNeq"),
        Expect::Bus(Bus::ClNeq),
        "head on equal heads",
    );
}

#[test]
fn lvneqa_tail() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (us, vs) = (rows.levels(&[z, p]), rows.levels(&[z, q]));
    assert!(lv_neq_a(&mut rows, us, vs));
    assert_eq!(count(&rows, "np-level-lvneqa-tail"), 1);
    rows.accept(&m);
    // Rejected: equal tails.
    let [nil, single, a, ru] = uncons(&mut rows, us);
    let fields = [
        ("us", us),
        ("vs", us),
        ("nil", nil),
        ("a", a),
        ("single", single),
        ("ru", ru),
        ("rv", ru),
    ];
    rows.row("np-level-lvneqa-tail", &fields);
    let reason = "missing structural premise NestedPublic(NpLvNeqA(";
    rows.reject(
        &m,
        reason,
        Expect::Bus(Bus::NpLvNeqA),
        "tail on equal tails",
    );
    // Rejected: different heads read as one: `[p, zero]` against `[q, succ zero]`.
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let one = rows.succ(z);
    let (us, vs) = (rows.levels(&[p, z]), rows.levels(&[q, one]));
    let [nil, single, a, ru] = uncons(&mut rows, us);
    let [_, _, _, rv] = uncons(&mut rows, vs);
    assert!(lv_neq_a(&mut rows, ru, rv));
    let fields = [
        ("us", us),
        ("vs", vs),
        ("nil", nil),
        ("a", a),
        ("single", single),
        ("ru", ru),
        ("rv", rv),
    ];
    rows.row("np-level-lvneqa-tail", &fields);
    let reason = "missing structural premise NestedPublic(LConcat(";
    rows.reject(
        &m,
        reason,
        Expect::Bus(Bus::LConcat),
        "tail on different heads",
    );
}

// LConcat.

#[test]
fn lconcat_nil() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let z = rows.zero();
    let (a, b) = (rows.levels(&[z]), rows.levels(&[]));
    assert_eq!(lconcat(&mut rows, a, b), a);
    rows.accept(&m);
    // Rejected: `b` has an entry.
    rows.row("np-level-lconcat-nil", &[("a", a), ("b", a)]);
    let air = air_of(&m, "np-level-lconcat-nil");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "nil on a cell");
}

#[test]
fn lconcat_snoc() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (a, b) = (rows.levels(&[z]), rows.levels(&[p, q]));
    assert_eq!(lconcat(&mut rows, a, b), rows.levels(&[z, p, q]));
    rows.accept(&m);
    // Rejected: the last entry of `out` is not `b`'s.
    let (prefix, q2) = (rows.levels(&[p]), rows.levels(&[z, p]));
    let out = rows.levels(&[z, p, z]);
    let fields = [
        ("a", a),
        ("b", b),
        ("p", prefix),
        ("q", q2),
        ("out", out),
        ("x", q),
    ];
    rows.row("np-level-lconcat-snoc", &fields);
    let air = air_of(&m, "np-level-lconcat-snoc");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "snoc changes the entry",
    );
}

/// On generated pairs of level arrays, `LConcat` gives list append.
#[test]
fn lconcat_agrees_with_append() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x2b99_2ddf_a232_49d6);
    for case in 0..32 {
        let xs: Vec<_> = (0..rng.below(4)).map(|_| rng.level(1, 3)).collect();
        let ys: Vec<_> = (0..rng.below(4)).map(|_| rng.level(1, 3)).collect();
        let appended: Vec<_> = xs.iter().chain(&ys).map(|l| store(&mut rows, l)).collect();
        let xs: Vec<_> = xs.iter().map(|l| store(&mut rows, l)).collect();
        let ys: Vec<_> = ys.iter().map(|l| store(&mut rows, l)).collect();
        let (a, b) = (rows.levels(&xs), rows.levels(&ys));
        assert_eq!(
            lconcat(&mut rows, a, b),
            rows.levels(&appended),
            "case {case}"
        );
    }
    rows.accept(&m);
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
fn substa_cons() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let (vs, us) = (rows.levels(&[q, p]), rows.levels(&[z]));
    let expected = rows.levels(&[q, z]);
    assert_eq!(subst_a(&mut rows, vs, us), expected);
    rows.accept(&m);
    // Rejected: the tail `[p]` is kept.
    let [nil, single, a, rest] = uncons(&mut rows, vs);
    let fields = [
        ("vs", vs),
        ("us", us),
        ("out", vs),
        ("nil", nil),
        ("a", a),
        ("single", single),
        ("rest", rest),
        ("a_prime", a),
        ("single_prime", single),
        ("rest_prime", rest),
    ];
    rows.row("np-level-substa-cons", &fields);
    let reason = "missing structural premise NestedPublic(NpLSubstA(";
    rows.reject(
        &m,
        reason,
        Expect::Bus(Bus::NpLSubstA),
        "cons keeps the tail",
    );
}

/// `max-r`/`imax-r` need the left sides to be one id: `(isFalse h, _)` is tried first.
#[test]
fn neq_right_needs_equal_left() {
    let m = Mutations::new();
    for (rule, max) in [("np-level-neq-max-r", true), ("np-level-neq-imax-r", false)] {
        let mut rows = Rows::new();
        let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
        let one = rows.succ(z);
        let build = |rows: &mut Rows, a, b| if max { rows.max(a, b) } else { rows.imax(a, b) };
        let (l, r) = (build(&mut rows, p, z), build(&mut rows, q, one));
        assert!(neq(&mut rows, z, one));
        rows.row(rule, &[("l", l), ("r", r)]);
        let air = air_of(&m, rule);
        rows.reject(&m, "shape mismatch", Expect::Air(air), rule);
    }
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

// ClLeq.

/// A `ClLeq` row as `leq` writes it, for a rejected control: `f`, `l`, `r`, `diff` and `extra`.
fn leq_row(rows: &mut Rows, case: &str, f: u64, l: u64, r: u64, diff: i64, extra: &[(&str, u64)]) {
    let d = (diff + BIAS) as u64;
    let base = [("f", f), ("l", l), ("r", r), ("diff", d)];
    rows.row(
        &format!("np-level-leq-{case}"),
        &[&base[..], extra].concat(),
    );
}

/// One `ClLeq` control: `accept` derives a verdict through `case` and checks it; `reject` adds
/// a row that must fail exactly at `expected`, with `reason` from the replay.
fn leq_control(
    case: &str,
    accept: impl Fn(&mut Rows) -> (u64, u64),
    reject: impl Fn(&mut Rows),
    reason: &str,
    expected: impl Fn(&Mutations) -> Expect,
) {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (verdict, expected_verdict) = accept(&mut rows);
    assert_eq!(verdict, expected_verdict, "{case}");
    let rule = format!("np-level-leq-{case}");
    assert_eq!(rows.nth(&rule, 0).rule, rule);
    rows.accept(&m);
    reject(&mut rows);
    let expected = expected(&m);
    rows.reject(&m, reason, expected, case);
}

fn range12(_: &Mutations) -> Expect {
    Expect::Bus(Bus::Range12)
}

fn missing_leq(_: &Mutations) -> Expect {
    Expect::Bus(Bus::ClLeq)
}

fn air(case: &'static str) -> impl Fn(&Mutations) -> Expect {
    move |m| Expect::Air(air_of(m, &format!("np-level-leq-{case}")))
}

const MISSING_LEQ: &str = "missing structural premise NestedPublic(ClLeq(";

#[test]
fn leq_fuel0() {
    leq_control(
        "fuel0",
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            (leq(rows, 0, p, q, 0), 0)
        },
        // Rejected: the encoded diff 0 stands for `-2^20`, outside the encoding.
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            rows.row("np-level-leq-fuel0", &[("l", p), ("r", q), ("diff", 0)]);
        },
        "outside the Int encoding",
        range12,
    );
}

#[test]
fn leq_ztrue() {
    leq_control(
        "ztrue",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            (leq(rows, 1, z, p, 0), 2)
        },
        // Rejected: `diff < 0`.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            leq_row(rows, "ztrue", 1, z, p, -1, &[]);
        },
        "guard fails",
        range12,
    );
}

#[test]
fn leq_zfalse() {
    leq_control(
        "zfalse",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            (leq(rows, 1, p, z, -1), 1)
        },
        // Rejected: `diff ≥ 0`.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            leq_row(rows, "zfalse", 1, p, z, 0, &[]);
        },
        "guard fails",
        range12,
    );
}

#[test]
fn leq_pp() {
    leq_control(
        "pp",
        |rows| {
            let p = rows.param(0);
            (leq(rows, 1, p, p, 0), 2)
        },
        // Rejected: two parameters claimed equal.
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            leq_row(rows, "pp", 1, p, q, 0, &[("res", 2)]);
        },
        "shape mismatch",
        air("pp"),
    );
}

#[test]
fn leq_pz() {
    leq_control(
        "pz",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            (leq(rows, 1, p, z, 0), 1)
        },
        // Rejected: at `diff < 0` the zero shortcut answers.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            leq_row(rows, "pz", 1, p, z, -1, &[]);
        },
        "guard fails",
        range12,
    );
}

#[test]
fn leq_zp() {
    leq_control(
        "zp",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            (leq(rows, 1, z, p, -1), 1)
        },
        // Rejected: at `diff ≥ 0` the zero shortcut answers.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            leq_row(rows, "zp", 1, z, p, 0, &[("res", 2)]);
        },
        "guard fails",
        range12,
    );
}

#[test]
fn leq_succl() {
    leq_control(
        "succl",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let one = rows.succ(z);
            (leq(rows, 2, one, p, 0), 1)
        },
        // Rejected: `succ zero ≤ p` claimed.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let one = rows.succ(z);
            leq_row(rows, "succl", 2, one, p, 0, &[("res", 2)]);
        },
        MISSING_LEQ,
        missing_leq,
    );
}

#[test]
fn leq_succr() {
    leq_control(
        "succr",
        |rows| {
            let p = rows.param(0);
            let r = rows.succ(p);
            (leq(rows, 2, p, r, 0), 2)
        },
        // Rejected: a `succ` on the left is the earlier case.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let (l, r) = (rows.succ(z), rows.succ(p));
            let res = leq(rows, 1, l, p, 1);
            leq_row(rows, "succr", 2, l, r, 0, &[("res", res)]);
        },
        "guard fails",
        air("succr"),
    );
}

/// `max a b`.
fn mx(rows: &mut Rows, a: u64, b: u64) -> u64 {
    rows.max(a, b)
}

#[test]
fn leq_maxl_t() {
    leq_control(
        "maxl-t",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let l = mx(rows, z, z);
            (leq(rows, 2, l, p, 0), 2)
        },
        // Rejected: the first call gives `some false`.
        |rows| {
            let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
            let l = mx(rows, p, z);
            leq(rows, 1, p, q, 0);
            let res = leq(rows, 1, z, q, 0);
            leq_row(rows, "maxl-t", 2, l, q, 0, &[("res", res)]);
        },
        MISSING_LEQ,
        missing_leq,
    );
}

#[test]
fn leq_maxl_f() {
    leq_control(
        "maxl-f",
        |rows| {
            let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
            let l = mx(rows, p, z);
            (leq(rows, 2, l, q, 0), 1)
        },
        // Rejected: the first call gives `some true`.
        |rows| {
            let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
            let l = mx(rows, z, p);
            leq(rows, 1, z, q, 0);
            leq_row(rows, "maxl-f", 2, l, q, 0, &[]);
        },
        MISSING_LEQ,
        missing_leq,
    );
}

#[test]
fn leq_maxl_n() {
    leq_control(
        "maxl-n",
        |rows| {
            let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
            let l = mx(rows, p, z);
            (leq(rows, 1, l, q, 0), 0)
        },
        // Rejected: with fuel left, the first call answers.
        |rows| {
            let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
            let l = mx(rows, p, z);
            leq(rows, 1, p, q, 0);
            leq_row(rows, "maxl-n", 2, l, q, 0, &[]);
        },
        MISSING_LEQ,
        missing_leq,
    );
}

/// The left side of the `pmax`/`zmax` controls and its `diff` (`zero` needs `diff < 0`).
fn left(rows: &mut Rows, head: &str) -> (u64, i64) {
    if head == "pmax" {
        (rows.param(0), 0)
    } else {
        (rows.zero(), -1)
    }
}

/// `x` with `l ≤ x` true at the controls' `diff`, and `y` with it false.
fn sides(rows: &mut Rows, head: &str) -> (u64, u64) {
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    if head == "pmax" {
        (p, q)
    } else {
        (rows.succ(z), p)
    }
}

fn leq_rmax(head: &'static str, out: &'static str) {
    let case = format!("{head}-{out}");
    let case: &'static str = case.leak();
    leq_control(
        case,
        |rows| {
            let (l, diff) = left(rows, head);
            let (yes, no) = sides(rows, head);
            match out {
                "t" => {
                    let r = mx(rows, yes, no);
                    (leq(rows, 3, l, r, diff), 2)
                }
                "f" => {
                    let r = mx(rows, no, yes);
                    (leq(rows, 3, l, r, diff), 2)
                }
                _ => {
                    let r = mx(rows, no, yes);
                    (leq(rows, 1, l, r, diff), 0)
                }
            }
        },
        // Rejected: the first call gives another verdict than the rule's.
        |rows| {
            let (l, diff) = left(rows, head);
            let (yes, no) = sides(rows, head);
            let r = if out == "f" {
                mx(rows, yes, no)
            } else {
                mx(rows, no, yes)
            };
            let first = if out == "f" { yes } else { no };
            leq(rows, 2, l, first, diff);
            let extra = if out == "f" {
                vec![("res", leq(rows, 2, l, no, diff))]
            } else {
                vec![]
            };
            leq_row(rows, case, 3, l, r, diff, &extra);
        },
        MISSING_LEQ,
        missing_leq,
    );
}

#[test]
fn leq_pmax_t() {
    leq_rmax("pmax", "t");
}

#[test]
fn leq_pmax_f() {
    leq_rmax("pmax", "f");
}

#[test]
fn leq_pmax_n() {
    leq_rmax("pmax", "n");
}

#[test]
fn leq_zmax_t() {
    leq_rmax("zmax", "t");
}

#[test]
fn leq_zmax_f() {
    leq_rmax("zmax", "f");
}

#[test]
fn leq_zmax_n() {
    leq_rmax("zmax", "n");
}

#[test]
fn leq_zmax_needs_a_negative_diff() {
    // Rejected: at `diff ≥ 0` the zero shortcut answers before `zmax`.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let one = rows.succ(z);
    let r = mx(&mut rows, one, p);
    assert_eq!(leq(&mut rows, 2, z, one, 0), 2);
    leq_row(&mut rows, "zmax-t", 3, z, r, 0, &[]);
    rows.reject(
        &m,
        "guard fails",
        Expect::Bus(Bus::Range12),
        "zmax at diff 0",
    );
}

#[test]
fn leq_imaxeq() {
    leq_control(
        "imaxeq",
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            let l = rows.imax(p, q);
            (leq(rows, 1, l, l, 0), 2)
        },
        // Rejected: the left sides differ.
        |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            let (l, r) = (rows.imax(p, q), rows.imax(q, q));
            leq_row(rows, "imaxeq", 1, l, r, 0, &[]);
        },
        "shape mismatch",
        air("imaxeq"),
    );
}

/// `imax zero (imax zero (succ zero))`, `imax zero (max (succ zero) (succ zero))` and their
/// mirrors on the right: inputs of the four distributing `imaxRules` cases.
fn nested(rows: &mut Rows, inner_max: bool) -> u64 {
    let z = rows.zero();
    let one = rows.succ(z);
    let inner = if inner_max {
        rows.max(one, one)
    } else {
        rows.imax(z, one)
    };
    rows.imax(z, inner)
}

fn leq_distribute(case: &'static str, verdict: u64) {
    let on_left = case == "ir-ii" || case == "ir-im";
    let inner_max = case.ends_with('m');
    let other = |rows: &mut Rows| if on_left { rows.zero() } else { rows.param(0) };
    leq_control(
        case,
        |rows| {
            let (n, o) = (nested(rows, inner_max), other(rows));
            let (l, r) = if on_left { (n, o) } else { (o, n) };
            (leq(rows, 4, l, r, 0), verdict)
        },
        // Rejected: a `succ` on the other side is an earlier case of `rest`.
        |rows| {
            let n = nested(rows, inner_max);
            let z = rows.zero();
            let o = rows.succ(z);
            let (l, r) = if on_left { (n, o) } else { (o, n) };
            // The distributed side is the accepted row's: it depends on the nested side only.
            let image = rows.nth(&format!("np-level-leq-{case}"), 0).clone();
            let field = |name: &str| match image.fields.get(name) {
                Some(Field::Integer(v)) => *v,
                _ => panic!("{name}"),
            };
            let mut extra = vec![("w", 0)];
            let (target, names): (u64, &[&str]) = match case {
                "ir-ii" => (field("l2"), &["l2"]),
                "ir-rii" => (field("r2"), &["r2"]),
                _ => (field("ms"), &["m", "ms"]),
            };
            for name in names {
                extra.push((name, field(name)));
            }
            let res = if on_left {
                leq(rows, 3, target, r, 0)
            } else {
                leq(rows, 3, l, target, 0)
            };
            extra.push(("res", res));
            leq_row(rows, case, 4, l, r, 0, &extra);
        },
        "guard fails",
        air(case),
    );
}

#[test]
fn leq_ir_ii() {
    leq_distribute("ir-ii", 0);
}

#[test]
fn leq_ir_im() {
    leq_distribute("ir-im", 1);
}

#[test]
fn leq_ir_rii() {
    leq_distribute("ir-rii", 0);
}

#[test]
fn leq_ir_rim() {
    leq_distribute("ir-rim", 1);
}

#[test]
fn leq_ir_none() {
    leq_control(
        "ir-none",
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let one = rows.succ(z);
            let l = rows.imax(p, one);
            (leq(rows, 1, l, z, 0), 0)
        },
        // Rejected: `imax p (imax p (succ zero))` is the `ir-ii` case.
        |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let one = rows.succ(z);
            let inner = rows.imax(p, one);
            let l = rows.imax(p, inner);
            leq_row(rows, "ir-none", 1, l, z, 0, &[("w", 0)]);
        },
        "guard fails",
        air("ir-none"),
    );
    // Two `imax`: `w` must name a failing conjunct of the `imaxeq` guard.
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let one = rows.succ(z);
    let (l, r) = (rows.imax(p, one), rows.imax(q, one));
    assert_eq!(leq(&mut rows, 1, l, r, 0), 0);
    assert_eq!(
        rows.nth("np-level-leq-ir-none", 0).fields["w"],
        Field::Integer(1)
    );
    rows.accept(&m);
    leq_row(&mut rows, "ir-none", 1, l, r, 0, &[("w", 0)]);
    let air = air_of(&m, "np-level-leq-ir-none");
    rows.reject(
        &m,
        "guard fails",
        Expect::Air(air),
        "two imax without a conjunct",
    );
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let one = rows.succ(z);
    let l = rows.imax(p, one);
    leq_row(&mut rows, "ir-none", 1, l, l, -1, &[("w", 1)]);
    rows.reject(
        &m,
        &missing("ClNeq"),
        Expect::Bus(Bus::ClNeq),
        "equal left sides as a conjunct",
    );
}

/// The number of rows of `rule`.
fn count(rows: &Rows, rule: &str) -> usize {
    rows.certificate()
        .rules
        .iter()
        .filter(|row| row.rule == rule)
        .count()
}

/// Every `byCases` rule occurs among the rows: the comparisons reach both branches through both
/// `imaxRules` cases.
fn assert_by_cases(rows: &Rows) {
    for case in ["leq-ir-pl", "leq-ir-pr", "bc-first-stop", "bc-second"] {
        let rule = format!("np-level-{case}");
        assert!(count(rows, &rule) >= 2, "{rule}: {}", count(rows, &rule));
    }
}

/// On generated pairs, at fuels from exhausted to ample and small `diff`s, `ClLeq` gives
/// `leqCore`'s verdict, `none` included, through `byCases` too.
#[test]
fn leq_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x510e_527f_ade6_82d1);
    let mut verdicts = [0; 3];
    for case in 0..160 {
        let (a, b) = rng.pair(3);
        let f = [0, 1, 2, 3, 5, 10000][case % 6];
        let diff = rng.below(5) as i64 - 2;
        let expected = code(cl::leq_core(f, &a, &b, diff));
        let (l, r) = (store(&mut rows, &a), store(&mut rows, &b));
        let res = leq(&mut rows, f, l, r, diff);
        assert_eq!(res, expected, "case {case}: {f} {a:?} {b:?} {diff}");
        verdicts[res as usize] += 1;
    }
    assert!(verdicts.iter().all(|&n| n >= 10), "{verdicts:?}");
    assert_by_cases(&rows);
    rows.accept(&m);
}

// ClLeqTop.

#[test]
fn leqtop() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let p = rows.param(0);
    let r = rows.succ(p);
    assert_eq!(leq_top(&mut rows, p, r), 2);
    rows.accept(&m);
    // Rejected: `p ≤ succ p` claimed false.
    let fields = [("l", p), ("r", r), ("ls", p), ("rs", r), ("res", 1)];
    rows.row("np-level-leqtop", &fields);
    rows.reject(&m, MISSING_LEQ, Expect::Bus(Bus::ClLeq), "leqtop false");
}

/// On generated pairs, `ClLeqTop` gives con-leche's `leq`, through `byCases` too.
#[test]
fn leqtop_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x9b05_688c_2b3e_6c1f);
    let mut verdicts = [0; 3];
    for case in 0..96 {
        let (a, b) = if case % 2 == 0 {
            (rng.level(3, 3), rng.level(3, 3))
        } else {
            rng.pair(3)
        };
        let expected = code(cl::leq(&a, &b));
        let (l, r) = (store(&mut rows, &a), store(&mut rows, &b));
        let res = leq_top(&mut rows, l, r);
        assert_eq!(res, expected, "case {case}: {a:?} {b:?}");
        verdicts[res as usize] += 1;
    }
    assert!(verdicts[1] >= 8 && verdicts[2] >= 8, "{verdicts:?}");
    assert_by_cases(&rows);
    rows.accept(&m);
}

// ClEq.

#[test]
fn eq_id() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let p = rows.param(0);
    assert_eq!(eq(&mut rows, p, p), 2);
    rows.accept(&m);
    // Rejected: two stored copies are two ids; `l == r` is read as id equality.
    let copy = duplicate(&mut rows, p);
    rows.row("np-level-eq-id", &[("l", p), ("r", copy)]);
    let air = air_of(&m, "np-level-eq-id");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "id on copies");
}

#[test]
fn eq_simp() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let l = rows.max(p, z);
    assert_eq!(eq(&mut rows, l, p), 2);
    assert_eq!(rows.nth("np-level-eq-simp", 0).rule, "np-level-eq-simp");
    rows.accept(&m);
    // Rejected: `q` does not simplify to `p`.
    simp(&mut rows, q);
    rows.row("np-level-eq-simp", &[("l", p), ("r", q), ("s", p)]);
    rows.reject(
        &m,
        &missing("ClSimp"),
        Expect::Bus(Bus::ClSimp),
        "simp of another",
    );
}

#[test]
fn eq_leq_t() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    let (l, r) = (rows.max(p, q), rows.max(q, p));
    assert_eq!(eq(&mut rows, l, r), 2);
    assert_eq!(rows.nth("np-level-eq-leq-t", 0).rule, "np-level-eq-leq-t");
    rows.accept(&m);
    // Rejected: `p ≤ q` does not hold.
    assert!(neq(&mut rows, p, q));
    let res = leq_top(&mut rows, q, p);
    let fields = [("l", p), ("r", q), ("ls", p), ("rs", q), ("res", res)];
    rows.row("np-level-eq-leq-t", &fields);
    let reason = "missing structural premise NestedPublic(ClLeqTop(";
    rows.reject(&m, reason, Expect::Bus(Bus::ClLeqTop), "leq-t on p q");
}

#[test]
fn eq_leq_f() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    assert_eq!(eq(&mut rows, p, q), 1);
    rows.accept(&m);
    // Rejected: `leq` gives `some true`, which is not a stopping verdict.
    let (l, r) = (rows.max(p, q), rows.max(q, p));
    assert_eq!(eq(&mut rows, l, r), 2);
    let fields = [("l", l), ("r", r), ("ls", l), ("rs", r), ("res", 2)];
    rows.row("np-level-eq-leq-f", &fields);
    let air = air_of(&m, "np-level-eq-leq-f");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "leq-f on true");
}

/// On generated pairs, `ClEq` gives con-leche's `isEquiv`, through `byCases` too.
#[test]
fn eq_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x1f83_d9ab_fb41_bd6b);
    let mut verdicts = [0; 3];
    for case in 0..48 {
        let (a, b) = if case % 2 == 0 {
            let a = rng.level(3, 3);
            let b = match rng.below(3) {
                0 => cl::max(a.clone(), Cl::Zero),
                1 => a.clone(),
                _ => rng.level(3, 3),
            };
            (a, b)
        } else {
            rng.pair(3)
        };
        let expected = code(cl::is_equiv(&a, &b));
        let (l, r) = (store(&mut rows, &a), store(&mut rows, &b));
        let res = eq(&mut rows, l, r);
        assert_eq!(res, expected, "case {case}: {a:?} {b:?}");
        verdicts[res as usize] += 1;
    }
    assert!(verdicts[1] >= 8 && verdicts[2] >= 8, "{verdicts:?}");
    assert_by_cases(&rows);
    rows.accept(&m);
}

// ClEqL.

#[test]
fn eql_both_end() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let p = rows.param(0);
    let us = rows.levels(&[p]);
    assert_eq!(eq_l(&mut rows, us, us, 1), 2);
    rows.accept(&m);
    // Rejected: at `j = 0` both lists still have an entry.
    rows.row("np-level-eql-both-end", &[("us", us), ("vs", us), ("j", 0)]);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "both-end early",
    );
}

#[test]
fn eql_one_end() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    let (us, vs) = (rows.levels(&[p]), rows.levels(&[p, q]));
    assert_eq!(eq_l(&mut rows, us, vs, 1), 1);
    rows.accept(&m);
    // Rejected: both lists end at `j = 1`.
    let fields = [("us", us), ("vs", us), ("j", 1), ("side", 0)];
    rows.row("np-level-eql-one-end", &fields);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Bus(Bus::Range12),
        "one-end at both ends",
    );
}

#[test]
fn eql_step_t() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    let us = rows.levels(&[p, q]);
    assert_eq!(eq_l(&mut rows, us, us, 0), 2);
    rows.accept(&m);
    // Rejected: `p` and `q` are not equivalent.
    let (us, vs) = (rows.levels(&[p]), rows.levels(&[q]));
    assert_eq!(eq_l(&mut rows, us, vs, 1), 2);
    lget(&mut rows, us, 0);
    lget(&mut rows, vs, 0);
    let fields = [
        ("us", us),
        ("vs", vs),
        ("j", 0),
        ("a", p),
        ("b", q),
        ("res", 2),
    ];
    rows.row("np-level-eql-step-t", &fields);
    rows.reject(
        &m,
        &missing("ClEq"),
        Expect::Bus(Bus::ClEq),
        "step-t on p q",
    );
}

#[test]
fn eql_step_stop() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (p, q) = (rows.param(0), rows.param(1));
    // The first non-true entry decides before the length mismatch is seen.
    let (us, vs) = (rows.levels(&[p, q]), rows.levels(&[q]));
    assert_eq!(eq_l(&mut rows, us, vs, 0), 1);
    assert_eq!(
        rows.nth("np-level-eql-step-stop", 0).rule,
        "np-level-eql-step-stop"
    );
    rows.accept(&m);
    // Rejected: `p` against itself does not stop.
    let us = rows.levels(&[p]);
    lget(&mut rows, us, 0);
    let fields = [
        ("us", us),
        ("vs", us),
        ("j", 0),
        ("a", p),
        ("b", p),
        ("res", 1),
    ];
    rows.row("np-level-eql-step-stop", &fields);
    rows.reject(
        &m,
        &missing("ClEq"),
        Expect::Bus(Bus::ClEq),
        "stop on equal entries",
    );
}

/// On generated list pairs and every start `j`, `ClEqL` gives con-leche's `isEquivList` on the
/// dropped lists.
#[test]
fn eql_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x5be0_cd19_137e_2179);
    let mut verdicts = [0; 3];
    for case in 0..32 {
        let n = rng.below(4) as usize;
        let xs: Vec<_> = (0..n).map(|_| rng.level(2, 3)).collect();
        let mut ys: Vec<_> = xs
            .iter()
            .map(|x| match rng.below(4) {
                0 => rng.level(2, 3),
                1 => cl::max(x.clone(), Cl::Zero),
                _ => x.clone(),
            })
            .collect();
        match rng.below(4) {
            0 => ys.push(Cl::Zero),
            1 => {
                ys.pop();
            }
            _ => {}
        }
        let us: Vec<_> = xs.iter().map(|l| store(&mut rows, l)).collect();
        let vs: Vec<_> = ys.iter().map(|l| store(&mut rows, l)).collect();
        let (us, vs) = (rows.levels(&us), rows.levels(&vs));
        for j in 0..=n + 1 {
            let drop = |list: &[Cl]| list[j.min(list.len())..].to_vec();
            let expected = code(cl::is_equiv_list(&drop(&xs), &drop(&ys)));
            let res = eq_l(&mut rows, us, vs, j as u64);
            assert_eq!(res, expected, "case {case}, j = {j}: {xs:?} {ys:?}");
            verdicts[res as usize] += 1;
        }
    }
    assert!(verdicts[1] >= 8 && verdicts[2] >= 8, "{verdicts:?}");
    rows.accept(&m);
}

// ClNever.

#[test]
fn never() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let one = rows.succ(z);
    let (a, b) = (rows.max(p, one), rows.imax(one, p));
    for (l, bit) in [(z, 0), (p, 0), (one, 1), (a, 1), (b, 0)] {
        rows.row("np-level-never", &[("l", l), ("bit", bit)]);
    }
    rows.accept(&m);
    // Rejected: `imax (succ zero) p` can be zero.
    rows.row("np-level-never", &[("l", b), ("bit", 1)]);
    let air = air_of(&m, "np-level-never");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "never on imax");
}

/// On generated levels, `ClNever` gives con-leche's `isNeverZero`.
#[test]
fn never_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0x428a_2f98_d728_ae22);
    let mut bits = [0; 2];
    for _ in 0..48 {
        let l = rng.level(3, 3);
        let bit = u64::from(cl::is_never_zero(&l));
        bits[bit as usize] += 1;
        let l = store(&mut rows, &l);
        rows.row("np-level-never", &[("l", l), ("bit", bit)]);
    }
    assert!(bits[0] >= 8 && bits[1] >= 8, "{bits:?}");
    rows.accept(&m);
}

// NpLvlEq.

/// Rows over a certificate with inductive slots, and two of them (`proj` needs an inductive).
fn with_slots() -> (Rows, [u64; 2]) {
    let cert = emit(INDUCTIVES, &["Nat"]);
    let slots = ["Nat", "Nat.zero"].map(|name| nested::slot_named(&cert, name) as u64);
    (Rows::from_certificate(cert), slots)
}

/// Store a con-leche term; the name `n` of a constant or projection is the slot `slots[n]`.
fn term(rows: &mut Rows, e: &ClExpr, slots: &[u64; 2]) -> u64 {
    match e {
        ClExpr::BVar(i) => rows.bvar(*i),
        ClExpr::FVar(i, ty) => {
            let ty = term(rows, ty, slots);
            rows.fvar(*i, ty)
        }
        ClExpr::Sort(l) => {
            let l = store(rows, l);
            rows.sort(l)
        }
        ClExpr::Const(n, us) => {
            let us: Vec<_> = us.iter().map(|u| store(rows, u)).collect();
            let us = rows.levels(&us);
            rows.cnst(slots[*n as usize], us)
        }
        ClExpr::App(f, a) => {
            let (f, a) = (term(rows, f, slots), term(rows, a, slots));
            rows.app(f, a)
        }
        ClExpr::Lam(t, b) => {
            let (t, b) = (term(rows, t, slots), term(rows, b, slots));
            rows.lam(t, b)
        }
        ClExpr::ForallE(t, b) => {
            let (t, b) = (term(rows, t, slots), term(rows, b, slots));
            rows.pi(t, b)
        }
        ClExpr::LetE(t, x, b) => {
            let (t, x, b) = (
                term(rows, t, slots),
                term(rows, x, slots),
                term(rows, b, slots),
            );
            rows.let_(t, x, b)
        }
        ClExpr::Proj(n, i, x) => {
            let x = term(rows, x, slots);
            rows.proj(slots[*n as usize], *i, x)
        }
        ClExpr::Lit(_) => unreachable!("no literals are generated"),
    }
}

impl Rng {
    /// A term of depth at most `depth`.
    fn term(&mut self, depth: u32) -> ClExpr {
        let child = |rng: &mut Self| Rc::new(rng.term(depth - 1));
        match self.below(if depth == 0 { 4 } else { 9 }) {
            0 => ce::bvar(self.below(2)),
            1 => ClExpr::Sort(self.level(2, 3)),
            2 => {
                let us = (0..self.below(3)).map(|_| self.level(1, 3)).collect();
                ClExpr::Const(self.below(2), us)
            }
            3 => ce::fvar(self.below(2), ce::sort0()),
            4 => ClExpr::App(child(self), child(self)),
            5 => ClExpr::Lam(child(self), child(self)),
            6 => ClExpr::ForallE(child(self), child(self)),
            7 => ClExpr::LetE(child(self), child(self), child(self)),
            _ => ClExpr::Proj(0, self.below(2), child(self)),
        }
    }

    /// `e` with some levels replaced by equivalent ones (`max u zero`), by different ones
    /// (`succ u`), and some parts by fresh terms.
    fn twin(&mut self, e: &ClExpr) -> ClExpr {
        let level = |rng: &mut Self, u: &Cl| match rng.below(4) {
            0 => cl::max(u.clone(), Cl::Zero),
            1 if rng.below(3) == 0 => cl::succ(u.clone()),
            _ => u.clone(),
        };
        let child = |rng: &mut Self, x: &Rc<ClExpr>| Rc::new(rng.twin(x));
        if self.below(16) == 0 {
            return self.term(1);
        }
        match e {
            ClExpr::Sort(u) => ClExpr::Sort(level(self, u)),
            ClExpr::Const(n, us) => {
                let mut us: Vec<_> = us.iter().map(|u| level(self, u)).collect();
                if self.below(12) == 0 {
                    us.push(Cl::Zero);
                }
                ClExpr::Const(*n, us)
            }
            ClExpr::App(f, a) => ClExpr::App(child(self, f), child(self, a)),
            ClExpr::Lam(t, b) => ClExpr::Lam(child(self, t), child(self, b)),
            ClExpr::ForallE(t, b) => ClExpr::ForallE(child(self, t), child(self, b)),
            ClExpr::LetE(t, x, b) => ClExpr::LetE(child(self, t), child(self, x), child(self, b)),
            ClExpr::Proj(n, i, x) => ClExpr::Proj(*n, *i, child(self, x)),
            _ => e.clone(),
        }
    }
}

#[test]
fn lvleq_id() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let e = rows.bvar(0);
    assert!(lvl_eq(&mut rows, e, e));
    rows.accept(&m);
    // Rejected: two different variables.
    let f = rows.bvar(1);
    rows.row("np-level-lvleq-id", &[("a", e), ("b", f)]);
    let air = air_of(&m, "np-level-lvleq-id");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "id on two terms");
}

#[test]
fn lvleq_sort() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let u = rows.max(p, z);
    let (a, b) = (rows.sort(u), rows.sort(p));
    assert!(lvl_eq(&mut rows, a, b));
    rows.accept(&m);
    // Rejected: `Sort p` and `Sort (succ p)`.
    let v = rows.succ(p);
    let c = rows.sort(v);
    assert_eq!(eq(&mut rows, p, v), 1);
    rows.row("np-level-lvleq-sort", &[("a", b), ("b", c)]);
    rows.reject(&m, &missing("ClEq"), Expect::Bus(Bus::ClEq), "sorts apart");
}

#[test]
fn lvleq_const() {
    let m = Mutations::new();
    let (mut rows, [nat, zero]) = with_slots();
    let (z, p) = (rows.zero(), rows.param(0));
    let u = rows.max(z, p);
    let (us, vs) = (rows.levels(&[u]), rows.levels(&[p]));
    let (a, b) = (rows.cnst(nat, us), rows.cnst(nat, vs));
    assert!(lvl_eq(&mut rows, a, b));
    rows.accept(&m);
    // Rejected: another constant at the same levels.
    let c = rows.cnst(zero, vs);
    rows.row("np-level-lvleq-const", &[("a", a), ("b", c)]);
    let air = air_of(&m, "np-level-lvleq-const");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "const of another slot",
    );
}

/// A binary or ternary `lvleq` control: `build` makes the node from its parts. Accepted: the
/// parts are `Sort (max p zero)` against `Sort p`; rejected, once per part: that part is
/// `Sort (succ p)`.
fn lvleq_parts(rule: &str, build: fn(&mut Rows, &[u64]) -> u64, parts: usize) {
    let m = Mutations::new();
    for broken in 0..parts {
        let mut rows = Rows::new();
        let (z, p) = (rows.zero(), rows.param(0));
        let (u, v) = (rows.max(p, z), rows.succ(p));
        let (su, sp, sv) = (rows.sort(u), rows.sort(p), rows.sort(v));
        let (a, b) = (
            build(&mut rows, &vec![su; parts]),
            build(&mut rows, &vec![sp; parts]),
        );
        assert!(lvl_eq(&mut rows, a, b));
        assert_eq!(rows.nth(rule, 0).rule, rule);
        if broken == 0 {
            rows.accept(&m);
        }
        let mut other = vec![sp; parts];
        other[broken] = sv;
        let c = build(&mut rows, &other);
        assert!(!lvl_eq(&mut rows, su, sv));
        rows.row(rule, &[("a", a), ("b", c)]);
        let reason = "missing structural premise NestedPublic(NpLvlEq(";
        let label = format!("{rule} part {broken}");
        rows.reject(&m, reason, Expect::Bus(Bus::NpLvlEq), &label);
    }
}

#[test]
fn lvleq_app() {
    lvleq_parts("np-level-lvleq-app", |rows, x| rows.app(x[0], x[1]), 2);
}

#[test]
fn lvleq_lam() {
    lvleq_parts("np-level-lvleq-lam", |rows, x| rows.lam(x[0], x[1]), 2);
}

#[test]
fn lvleq_pi() {
    lvleq_parts("np-level-lvleq-pi", |rows, x| rows.pi(x[0], x[1]), 2);
}

#[test]
fn lvleq_let() {
    lvleq_parts(
        "np-level-lvleq-let",
        |rows, x| rows.let_(x[0], x[1], x[2]),
        3,
    );
}

#[test]
fn lvleq_proj() {
    let m = Mutations::new();
    let (mut rows, [nat, _]) = with_slots();
    let (z, p) = (rows.zero(), rows.param(0));
    let u = rows.max(p, z);
    let (su, sp) = (rows.sort(u), rows.sort(p));
    let (a, b) = (rows.proj(nat, 0, su), rows.proj(nat, 0, sp));
    assert!(lvl_eq(&mut rows, a, b));
    rows.accept(&m);
    // Rejected: another field index.
    let c = rows.proj(nat, 1, sp);
    rows.row("np-level-lvleq-proj", &[("a", a), ("b", c)]);
    let air = air_of(&m, "np-level-lvleq-proj");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "proj of another field",
    );
}

/// On generated term pairs, `NpLvlEq` is derived exactly when con-leche's `Expr.lvlEq` holds.
#[test]
fn lvleq_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_slots();
    let mut rng = Rng(0x7137_4491_23ef_65cd);
    let mut verdicts = [0; 2];
    for case in 0..48 {
        let a = rng.term(3);
        let b = rng.twin(&a);
        let expected = ce::lvl_eq(&a, &b);
        let (x, y) = (term(&mut rows, &a, &slots), term(&mut rows, &b, &slots));
        let holds = lvl_eq(&mut rows, x, y);
        assert_eq!(holds, expected, "case {case}: {a:?} {b:?}");
        verdicts[usize::from(holds)] += 1;
    }
    assert!(verdicts[0] >= 8 && verdicts[1] >= 8, "{verdicts:?}");
    rows.accept(&m);
}

/// On generated lists, `NpLSubstA` gives `vs.map (Level.subst ks us)` at the positional names.
#[test]
fn substa_agrees_with_conleche() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let mut rng = Rng(0xa54f_f53a_5f1d_36f1);
    for case in 0..32 {
        let xs: Vec<_> = (0..rng.below(4)).map(|_| rng.level(2, 4)).collect();
        let vs: Vec<_> = (0..rng.below(4)).map(|_| rng.level(1, 2)).collect();
        let ks: Vec<_> = (0..vs.len() as u64).collect();
        let expected: Vec<_> = xs.iter().map(|x| cl::subst(&ks, &vs, x)).collect();
        let xs: Vec<_> = xs.iter().map(|x| store(&mut rows, x)).collect();
        let us: Vec<_> = vs.iter().map(|v| store(&mut rows, v)).collect();
        let (xs, us) = (rows.levels(&xs), rows.levels(&us));
        let out = subst_a(&mut rows, xs, us);
        let expected: Vec<_> = expected.iter().map(|x| store(&mut rows, x)).collect();
        assert_eq!(out, rows.levels(&expected), "case {case}");
    }
    rows.accept(&m);
}

/// The four distributing `imaxRules` rules refuse a distributed node with its two `max`
/// children swapped (`.max (.imax x y) (.imax a y)` for `ir-ii`, and so on), even with every
/// premise on that node derived.
#[test]
fn leq_distribute_swapped() {
    let m = Mutations::new();
    for case in ["ir-ii", "ir-im", "ir-rii", "ir-rim"] {
        let rule = format!("np-level-leq-{case}");
        let on_left = case == "ir-ii" || case == "ir-im";
        let mut rows = Rows::new();
        let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
        let one = rows.succ(z);
        let two = rows.succ(one);
        // The nested side `imax p inner`, with distinct parts so that a swap changes the node.
        let inner = if case.ends_with('m') {
            rows.max(one, two)
        } else {
            rows.imax(z, one)
        };
        let nested = rows.imax(p, inner);
        let (l, r) = if on_left { (nested, z) } else { (q, nested) };
        leq(&mut rows, 4, l, r, 0);
        let at = |row: &&RuleInstance, key: &str, v: u64| {
            row.fields.get(key) == Some(&Field::Integer(v))
        };
        let honest = rows
            .certificate()
            .rules
            .iter()
            .find(|row| row.rule == rule && at(row, "f", 4) && at(row, "l", l) && at(row, "r", r))
            .unwrap_or_else(|| panic!("no {rule} row"))
            .clone();
        let field = |name: &str| match honest.fields.get(name) {
            Some(Field::Integer(v)) => *v,
            _ => panic!("{name}"),
        };
        let node_name = match case {
            "ir-ii" => "l2",
            "ir-rii" => "r2",
            _ => "m",
        };
        let LevelNode::Max { left, right } = node(&rows, field(node_name)) else {
            unreachable!()
        };
        let swapped = rows.max(right, left);
        let mut extra = vec![("w", 0), (node_name, swapped)];
        let target = if node_name == "m" {
            let ms = simp(&mut rows, swapped);
            extra.push(("ms", ms));
            ms
        } else {
            swapped
        };
        let res = if on_left {
            leq(&mut rows, 3, target, r, 0)
        } else {
            leq(&mut rows, 3, l, target, 0)
        };
        extra.push(("res", res));
        leq_row(&mut rows, case, 4, l, r, 0, &extra);
        let air = air_of(&m, &rule);
        rows.reject(&m, "shape mismatch", Expect::Air(air), case);
    }
}

/// `ir-none` on two `imax` with the conjunct `w = 2` (`b ≠ y`) and `w = 3` (`diff < 0`): accepted
/// when the conjunct holds, refused when it does not.
#[test]
fn leq_ir_none_conjuncts() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let one = rows.succ(z);
    let two = rows.succ(one);
    let (l, r) = (rows.imax(p, one), rows.imax(p, two));
    assert_eq!(leq(&mut rows, 1, l, r, 0), 0);
    assert_eq!(
        rows.nth("np-level-leq-ir-none", 0).fields["w"],
        Field::Integer(2)
    );
    assert_eq!(leq(&mut rows, 1, l, l, -1), 0);
    assert_eq!(
        rows.nth("np-level-leq-ir-none", 1).fields["w"],
        Field::Integer(3)
    );
    rows.accept(&m);
    // Rejected: `w = 2` where the right sides are one level.
    let mut bad = Rows::new();
    let (z, p) = (bad.zero(), bad.param(0));
    let one = bad.succ(z);
    let l = bad.imax(p, one);
    leq_row(&mut bad, "ir-none", 1, l, l, -1, &[("w", 2)]);
    bad.reject(
        &m,
        &missing("ClNeq"),
        Expect::Bus(Bus::ClNeq),
        "w = 2 on equal right sides",
    );
    // Rejected: `w = 3` at `diff ≥ 0`, where `imaxeq` answers.
    let mut bad = Rows::new();
    let (z, p) = (bad.zero(), bad.param(0));
    let one = bad.succ(z);
    let l = bad.imax(p, one);
    leq_row(&mut bad, "ir-none", 1, l, l, 0, &[("w", 3)]);
    bad.reject(
        &m,
        "guard fails",
        Expect::Bus(Bus::Range12),
        "w = 3 at diff 0",
    );
}

/// A `leq` row's `l`, `r`, `diff` and other fields.
type FuelCase = fn(&mut Rows) -> (u64, u64, i64, Vec<(&'static str, u64)>);

/// Every `leq` rule but `fuel0` needs `f ≥ 1`: at fuel 0 it would give a second result beside
/// `fuel0`'s `none`. Checked on the rules without premises.
#[test]
fn leq_needs_fuel() {
    let m = Mutations::new();
    let cases: [(&str, FuelCase); 7] = [
        ("ztrue", |rows| (rows.zero(), rows.param(0), 0, vec![])),
        ("zfalse", |rows| (rows.param(0), rows.zero(), -1, vec![])),
        ("pp", |rows| {
            (rows.param(0), rows.param(0), 0, vec![("res", 2)])
        }),
        ("pz", |rows| (rows.param(0), rows.zero(), 0, vec![])),
        ("zp", |rows| {
            (rows.zero(), rows.param(0), -1, vec![("res", 1)])
        }),
        ("imaxeq", |rows| {
            let (p, q) = (rows.param(0), rows.param(1));
            let l = rows.imax(p, q);
            (l, l, 0, vec![])
        }),
        ("ir-none", |rows| {
            let (z, p) = (rows.zero(), rows.param(0));
            let one = rows.succ(z);
            (rows.imax(p, one), z, 0, vec![("w", 0)])
        }),
    ];
    for (case, build) in cases {
        let mut rows = Rows::new();
        let (l, r, diff, extra) = build(&mut rows);
        leq_row(&mut rows, case, 1, l, r, diff, &extra);
        rows.accept(&m);
        rows.nth(&format!("np-level-leq-{case}"), 0)
            .fields
            .insert("f".into(), Field::Integer(0));
        rows.reject(&m, "at fuel 0", Expect::Bus(Bus::Range12), case);
    }
}

/// `eq-leq-t` and `eq-leq-f` need `ClNeq(ls, rs)`: on `max p zero` against `p`, which simplify
/// to one level, neither rule may fire. `leq-t` has every other premise and fails at `ClNeq`
/// alone; `leq-f` also lacks its `ClLeqTop` verdict (`leq` gives `some true` on equal forms),
/// so its traces fail at both buses.
#[test]
fn eq_leq_needs_neq() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let l = rows.max(p, z);
    assert_eq!(leq_top(&mut rows, l, p), 2);
    assert_eq!(leq_top(&mut rows, p, l), 2);
    let fields = [("l", l), ("r", p), ("ls", p), ("rs", p), ("res", 2)];
    rows.row("np-level-eq-leq-t", &fields);
    rows.reject(
        &m,
        &missing("ClNeq"),
        Expect::Bus(Bus::ClNeq),
        "leq-t on equal forms",
    );
    let mut rows = Rows::new();
    let (z, p) = (rows.zero(), rows.param(0));
    let l = rows.max(p, z);
    assert_eq!(simp(&mut rows, l), p);
    simp(&mut rows, p);
    let fields = [("l", l), ("r", p), ("ls", p), ("rs", p), ("res", 1)];
    rows.row("np-level-eq-leq-f", &fields);
    let replay = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rows.accept(&m)));
    let error = panic_message(&*replay.expect_err("leq-f on equal forms")).to_string();
    assert!(error.contains(&missing("ClNeq")), "{error}");
    let traces = rows.traces(&m);
    super::harness::reject_exact(
        &m,
        &traces,
        &[],
        &[Bus::ClNeq, Bus::ClLeqTop],
        "leq-f on equal forms",
    );
}

// ClByCases and the two `imaxRules` cases that call it.

/// `imax q p`, the left side of the `byCases` controls (`p = param 0`, `q = param 1`).
fn imax_qp(rows: &mut Rows) -> u64 {
    let (p, q) = (rows.param(0), rows.param(1));
    rows.imax(q, p)
}

#[test]
fn leq_ir_pl() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (l, z) = (imax_qp(&mut rows), rows.zero());
    let expected = code(cl::leq_core(
        3,
        &cl::imax(cl::param(1), cl::param(0)),
        &Cl::Zero,
        0,
    ));
    assert_eq!(leq(&mut rows, 3, l, z, 0), expected);
    assert_eq!(count(&rows, "np-level-leq-ir-pl"), 1);
    rows.accept(&m);
    // Rejected: a verdict `byCases` does not give.
    leq_row(
        &mut rows,
        "ir-pl",
        3,
        l,
        z,
        0,
        &[("w", 0), ("res", 3 - expected)],
    );
    let reason = missing("ClByCases");
    rows.reject(&m, &reason, Expect::Bus(Bus::ClByCases), "ir-pl verdict");
}

#[test]
fn leq_ir_pr() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let r = rows.imax(z, p);
    let expected = code(cl::leq_core(
        3,
        &cl::param(1),
        &cl::imax(Cl::Zero, cl::param(0)),
        0,
    ));
    assert_eq!(leq(&mut rows, 3, q, r, 0), expected);
    assert_eq!(count(&rows, "np-level-leq-ir-pr"), 1);
    rows.accept(&m);
    // Rejected: the left side is `imax _ (param p)`, so the first case applies.
    let l = imax_qp(&mut rows);
    assert!(neq(&mut rows, q, z));
    let res = by_cases(&mut rows, 2, 0, l, r, 0);
    leq_row(&mut rows, "ir-pr", 3, l, r, 0, &[("w", 1), ("res", res)]);
    let air = air_of(&m, "np-level-leq-ir-pr");
    rows.reject(&m, "guard fails", Expect::Air(air), "ir-pr after ir-pl");
}

/// The `byCases` row of `rule` with its fields replaced by `changes`.
fn bc_row(rows: &mut Rows, rule: &str, changes: &[(&str, u64)]) {
    let mut row = rows.nth(rule, 0).clone();
    for &(key, value) in changes {
        row.fields.insert(key.into(), Field::Integer(value));
    }
    let fields: Vec<_> = row
        .fields
        .iter()
        .map(|(key, value)| match value {
            Field::Integer(v) => (key.as_str(), *v),
            _ => unreachable!(),
        })
        .collect();
    rows.row(rule, &fields);
}

#[test]
fn bc_first_stop() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let r = rows.imax(z, p);
    // `q ≤ imax zero p` at `p = 0` is `q ≤ zero`: `some false`, which stops.
    assert_eq!(by_cases(&mut rows, 2, 0, q, r, 0), 1);
    assert_eq!(count(&rows, "np-level-bc-first-stop"), 1);
    rows.accept(&m);
    // Rejected: the first call substitutes `succ zero` instead of `zero`.
    let one = rows.succ(z);
    let (l0, r0) = (subst1(&mut rows, q, 0, one), subst1(&mut rows, r, 0, one));
    let (ls0, rs0) = (simp(&mut rows, l0), simp(&mut rows, r0));
    let res = leq(&mut rows, 2, ls0, rs0, 0);
    assert!(res <= 1);
    let changes = [
        ("z", one),
        ("l0", l0),
        ("r0", r0),
        ("ls0", ls0),
        ("rs0", rs0),
        ("res", res),
    ];
    bc_row(&mut rows, "np-level-bc-first-stop", &changes);
    let air = air_of(&m, "np-level-bc-first-stop");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "first call at succ zero",
    );
}

#[test]
fn bc_second() {
    let m = Mutations::new();
    let mut rows = Rows::new();
    let (l, z) = (imax_qp(&mut rows), rows.zero());
    let expected = code(cl::by_cases(
        2,
        0,
        &cl::imax(cl::param(1), cl::param(0)),
        &Cl::Zero,
        0,
    ));
    assert_eq!(by_cases(&mut rows, 2, 0, l, z, 0), expected);
    assert_eq!(count(&rows, "np-level-bc-second"), 1);
    rows.accept(&m);
    // Rejected: the second call substitutes `succ (param 1)` for `param 0`.
    let q = rows.param(1);
    let sp = rows.succ(q);
    let (l1, r1) = (subst1(&mut rows, l, 0, sp), subst1(&mut rows, z, 0, sp));
    let (ls1, rs1) = (simp(&mut rows, l1), simp(&mut rows, r1));
    let res = leq(&mut rows, 2, ls1, rs1, 0);
    let changes = [
        ("sp", sp),
        ("l1", l1),
        ("r1", r1),
        ("ls1", ls1),
        ("rs1", rs1),
        ("res", res),
    ];
    bc_row(&mut rows, "np-level-bc-second", &changes);
    let air = air_of(&m, "np-level-bc-second");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "second call at another param",
    );
    // Rejected: no short-circuit skipped: `bc-second` where the first call gives `some false`.
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let r = rows.imax(z, p);
    assert_eq!(by_cases(&mut rows, 2, 0, q, r, 0), 1);
    let stop = rows.nth("np-level-bc-first-stop", 0).clone();
    let field = |key: &str| match stop.fields[key] {
        Field::Integer(v) => v,
        _ => unreachable!(),
    };
    let sp = rows.succ(p);
    let (l1, r1) = (subst1(&mut rows, q, 0, sp), subst1(&mut rows, r, 0, sp));
    let (ls1, rs1) = (simp(&mut rows, l1), simp(&mut rows, r1));
    let res = leq(&mut rows, 2, ls1, rs1, 0);
    let mut fields: Vec<_> = ["f", "p", "l", "r", "diff", "z", "l0", "r0", "ls0", "rs0"]
        .map(|key| (key, field(key)))
        .to_vec();
    fields.extend([
        ("sp", sp),
        ("l1", l1),
        ("r1", r1),
        ("ls1", ls1),
        ("rs1", rs1),
        ("res", res),
    ]);
    rows.row("np-level-bc-second", &fields);
    rows.reject(
        &m,
        MISSING_LEQ,
        Expect::Bus(Bus::ClLeq),
        "second after some false",
    );
}

// Guards the second review named as the weakest controls: each row below is honest except for
// the one guard it breaks, with every premise derived, so it fails at that guard alone.

/// A fresh row set over `zero`, `p = param 0`, `q = param 1`, `one`, `two`.
fn base() -> (Rows, [u64; 5]) {
    let mut rows = Rows::new();
    let (z, p, q) = (rows.zero(), rows.param(0), rows.param(1));
    let one = rows.succ(z);
    let two = rows.succ(one);
    (rows, [z, p, q, one, two])
}

/// `max (imax x y) (imax s t)`.
fn distributed(rows: &mut Rows, [x, y, s, t]: [u64; 4]) -> u64 {
    let (i1, i2) = (rows.imax(x, y), rows.imax(s, t));
    rows.max(i1, i2)
}

/// `ir-ii`/`ir-im` where the right side is `imax _ (param p)`: `ir-pr` comes first.
#[test]
fn leq_ir_left_after_ir_pr() {
    let m = Mutations::new();
    for case in ["ir-ii", "ir-im"] {
        let (mut rows, [z, p, _, one, _]) = base();
        let inner = if case == "ir-ii" {
            rows.imax(z, one)
        } else {
            rows.max(one, one)
        };
        let (l, r) = (rows.imax(z, inner), rows.imax(z, p));
        assert!(neq(&mut rows, inner, p));
        let mut extra = vec![("w", 2)];
        let target = if case == "ir-ii" {
            let l2 = distributed(&mut rows, [z, one, z, one]);
            extra.push(("l2", l2));
            l2
        } else {
            let m2 = distributed(&mut rows, [z, one, z, one]);
            let ms = simp(&mut rows, m2);
            extra.extend([("m", m2), ("ms", ms)]);
            ms
        };
        extra.push(("res", leq(&mut rows, 2, target, r, 0)));
        leq_row(&mut rows, case, 3, l, r, 0, &extra);
        let air = air_of(&m, &format!("np-level-leq-{case}"));
        rows.reject(&m, "guard fails", Expect::Air(air), case);
    }
}

/// `ir-rii`/`ir-rim` where the left side is `imax _ (param p)`, `imax _ (imax …)` or
/// `imax _ (max …)`: `ir-pl`, `ir-ii` or `ir-im` comes first.
#[test]
fn leq_ir_right_after_left_cases() {
    let m = Mutations::new();
    for case in ["ir-rii", "ir-rim"] {
        for left in 0..3 {
            let (mut rows, [z, p, _, one, _]) = base();
            let left_inner = [p, rows.imax(z, one), rows.max(one, one)][left];
            let right_inner = if case == "ir-rii" {
                rows.imax(z, one)
            } else {
                rows.max(one, one)
            };
            let (l, r) = (rows.imax(z, left_inner), rows.imax(z, right_inner));
            let w = if neq(&mut rows, left_inner, right_inner) {
                2
            } else {
                3
            };
            let (diff, mut extra) = (if w == 3 { -1 } else { 0 }, vec![("w", w)]);
            let target = if case == "ir-rii" {
                let r2 = distributed(&mut rows, [z, one, z, one]);
                extra.push(("r2", r2));
                r2
            } else {
                let m2 = distributed(&mut rows, [z, one, z, one]);
                let ms = simp(&mut rows, m2);
                extra.extend([("m", m2), ("ms", ms)]);
                ms
            };
            extra.push(("res", leq(&mut rows, 2, l, target, diff)));
            leq_row(&mut rows, case, 3, l, r, diff, &extra);
            let air = air_of(&m, &format!("np-level-leq-{case}"));
            rows.reject(
                &m,
                "guard fails",
                Expect::Air(air),
                &format!("{case} left {left}"),
            );
        }
    }
}

/// `ir-pl`'s own guards: `l` is `imax _ (param p)`, `r` is not `succ`, a `zero` on the right
/// needs `diff ≥ 0`, and two `imax` need a failing conjunct `w`.
#[test]
fn leq_ir_pl_guards() {
    let m = Mutations::new();
    let air = air_of(&m, "np-level-leq-ir-pl");
    // `l`'s right side is `succ zero`: the rule reads its child id as `p`.
    let (mut rows, [z, p, q, one, _]) = base();
    let l = rows.imax(q, one);
    let res = by_cases(&mut rows, 2, z, l, p, 0);
    leq_row(&mut rows, "ir-pl", 3, l, p, 0, &[("w", 0), ("res", res)]);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "ir-pl without a param",
    );
    // `r` is `succ zero`: `succr` comes first.
    let (mut rows, [_, p, q, one, _]) = base();
    let l = rows.imax(q, p);
    let res = by_cases(&mut rows, 2, 0, l, one, 0);
    leq_row(&mut rows, "ir-pl", 3, l, one, 0, &[("w", 0), ("res", res)]);
    rows.reject(&m, "guard fails", Expect::Air(air), "ir-pl on a succ");
    // `r` is `zero` at `diff < 0`: the zero shortcut answers.
    let (mut rows, [z, p, q, _, _]) = base();
    let l = rows.imax(q, p);
    let res = by_cases(&mut rows, 2, 0, l, z, -1);
    leq_row(&mut rows, "ir-pl", 3, l, z, -1, &[("w", 0), ("res", res)]);
    rows.reject(
        &m,
        "guard fails",
        Expect::Bus(Bus::Range12),
        "ir-pl on zero below",
    );
    // Two `imax` with `w = 1` but equal left sides.
    let (mut rows, [_, p, q, _, _]) = base();
    let l = rows.imax(q, p);
    let res = by_cases(&mut rows, 2, 0, l, l, -1);
    leq_row(&mut rows, "ir-pl", 3, l, l, -1, &[("w", 1), ("res", res)]);
    rows.reject(
        &m,
        &missing("ClNeq"),
        Expect::Bus(Bus::ClNeq),
        "ir-pl w on equal sides",
    );
}

/// `bc-first-stop` with `res = 2`, where the first call does give `some true`.
#[test]
fn bc_first_stop_not_true() {
    let m = Mutations::new();
    let (mut rows, [z, p, q, _, _]) = base();
    let l = rows.imax(q, p);
    let (l0, r0) = (subst1(&mut rows, l, 0, z), subst1(&mut rows, z, 0, z));
    let (ls0, rs0) = (simp(&mut rows, l0), simp(&mut rows, r0));
    assert_eq!(leq(&mut rows, 2, ls0, rs0, 0), 2);
    let fields = [
        ("f", 2),
        ("p", 0),
        ("l", l),
        ("r", z),
        ("diff", BIAS as u64),
        ("res", 2),
        ("z", z),
        ("l0", l0),
        ("r0", r0),
        ("ls0", ls0),
        ("rs0", rs0),
    ];
    rows.row("np-level-bc-first-stop", &fields);
    let air = air_of(&m, "np-level-bc-first-stop");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "first-stop on true");
}

/// `eql-step-stop` with `res = 2` (equal heads), and with `res = 0` where the heads give `some
/// false` before the length mismatch.
#[test]
fn eql_step_stop_results() {
    let m = Mutations::new();
    let step = |rows: &mut Rows, us, vs, a, b, res| {
        lget(rows, us, 0);
        lget(rows, vs, 0);
        let fields = [
            ("us", us),
            ("vs", vs),
            ("j", 0),
            ("a", a),
            ("b", b),
            ("res", res),
        ];
        rows.row("np-level-eql-step-stop", &fields);
    };
    let (mut rows, [_, p, _, _, _]) = base();
    let us = rows.levels(&[p]);
    assert_eq!(eq(&mut rows, p, p), 2);
    step(&mut rows, us, us, p, p, 2);
    let air = air_of(&m, "np-level-eql-step-stop");
    rows.reject(&m, "shape mismatch", Expect::Air(air), "stop on true");
    let (mut rows, [_, p, q, _, _]) = base();
    let (us, vs) = (rows.levels(&[p, q]), rows.levels(&[q]));
    assert_eq!(eq(&mut rows, p, q), 1);
    step(&mut rows, us, vs, p, q, 0);
    rows.reject(
        &m,
        &missing("ClEq"),
        Expect::Bus(Bus::ClEq),
        "stop with none",
    );
}

/// The zero guards: `succl` and `maxl-*` at `r = zero`, `diff < 0` (the `zfalse` shortcut),
/// `succr` at `l = zero`, `diff ≥ 0` (`ztrue`), and `maxl-*` with a `succ` on the right.
#[test]
fn leq_zero_and_succ_guards() {
    let m = Mutations::new();
    let (mut rows, [z, _, _, one, _]) = base();
    let res = leq(&mut rows, 1, z, z, -2);
    leq_row(&mut rows, "succl", 2, one, z, -1, &[("res", res)]);
    rows.reject(
        &m,
        "guard fails",
        Expect::Bus(Bus::Range12),
        "succl past zfalse",
    );
    for (case, f) in [("maxl-f", 2), ("maxl-n", 1)] {
        let (mut rows, [z, _, _, _, _]) = base();
        let l = rows.max(z, z);
        leq(&mut rows, f - 1, z, z, -1);
        leq_row(&mut rows, case, f, l, z, -1, &[]);
        rows.reject(&m, "guard fails", Expect::Bus(Bus::Range12), case);
    }
    let (mut rows, [z, _, _, one, _]) = base();
    let l = rows.max(z, z);
    assert_eq!(leq(&mut rows, 1, z, one, 0), 2);
    leq_row(&mut rows, "maxl-t", 2, l, one, 0, &[("res", 2)]);
    let air = air_of(&m, "np-level-leq-maxl-t");
    rows.reject(&m, "guard fails", Expect::Air(air), "maxl on a succ");
    let (mut rows, [z, _, _, one, _]) = base();
    let res = leq(&mut rows, 1, z, z, 1);
    leq_row(&mut rows, "succr", 2, z, one, 0, &[("res", res)]);
    rows.reject(
        &m,
        "guard fails",
        Expect::Bus(Bus::Range12),
        "succr past ztrue",
    );
}

/// `fuel0` at the excluded upper end of the encoding, `diff = 2^20`.
#[test]
fn leq_fuel0_upper_bound() {
    let m = Mutations::new();
    let (mut rows, [_, p, q, _, _]) = base();
    let d = 2 * BIAS as u64;
    rows.row("np-level-leq-fuel0", &[("l", p), ("r", q), ("diff", d)]);
    rows.reject(
        &m,
        "outside the Int encoding",
        Expect::Bus(Bus::Range12),
        "diff 2^20",
    );
}

/// `imaxeq` with `b ≠ y`, and at `diff < 0`.
#[test]
fn leq_imaxeq_guards() {
    let m = Mutations::new();
    let (mut rows, [_, p, q, _, _]) = base();
    let (l, r) = (rows.imax(p, q), rows.imax(p, p));
    leq_row(&mut rows, "imaxeq", 1, l, r, 0, &[]);
    let air = air_of(&m, "np-level-leq-imaxeq");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "imaxeq on other right sides",
    );
    let (mut rows, [_, p, q, _, _]) = base();
    let l = rows.imax(p, q);
    leq_row(&mut rows, "imaxeq", 1, l, l, -1, &[]);
    rows.reject(&m, "guard fails", Expect::Bus(Bus::Range12), "imaxeq below");
}

/// `eql-one-end` with `side = 2`. Its `boolean(side)` equation fails, and the range lookups gated
/// by `side` and `1 - side` then have counts 2 and -1, so `Range12` is unbalanced too: the
/// control fails at both, not at one alone.
#[test]
fn eql_one_end_side() {
    let m = Mutations::new();
    let (mut rows, [_, p, q, _, _]) = base();
    let (us, vs) = (rows.levels(&[p]), rows.levels(&[p, q]));
    let fields = [("us", us), ("vs", vs), ("j", 1), ("side", 2)];
    rows.row("np-level-eql-one-end", &fields);
    let replay = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| rows.accept(&m)));
    let error = panic_message(&*replay.expect_err("side 2")).to_string();
    assert!(error.contains("shape mismatch"), "{error}");
    let air = air_of(&m, "np-level-eql-one-end");
    let traces = rows.traces(&m);
    super::harness::reject_exact(&m, &traces, &[air], &[Bus::Range12], "side 2");
}

/// `lvleq-const` at non-equivalent levels; `lvleq-proj` with another structure and with
/// targets that are not `lvlEq`.
#[test]
fn lvleq_const_and_proj_guards() {
    let m = Mutations::new();
    let cert = emit(INDUCTIVES, &["Nat", "True"]);
    let [nat, truth] = ["Nat", "True"].map(|name| nested::slot_named(&cert, name) as u64);
    let rows_of = || Rows::from_certificate(cert.clone());
    let mut rows = rows_of();
    let (p, q) = (rows.param(0), rows.param(1));
    let (us, vs) = (rows.levels(&[p]), rows.levels(&[q]));
    let (a, b) = (rows.cnst(nat, us), rows.cnst(nat, vs));
    assert_eq!(eq_l(&mut rows, us, vs, 0), 1);
    rows.row("np-level-lvleq-const", &[("a", a), ("b", b)]);
    rows.reject(
        &m,
        &missing("ClEqL"),
        Expect::Bus(Bus::ClEqL),
        "const at p, q",
    );
    let mut rows = rows_of();
    let s = rows.sort_zero();
    let (a, b) = (rows.proj(nat, 0, s), rows.proj(truth, 0, s));
    assert!(lvl_eq(&mut rows, s, s));
    rows.row("np-level-lvleq-proj", &[("a", a), ("b", b)]);
    let air = air_of(&m, "np-level-lvleq-proj");
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air),
        "proj of another structure",
    );
    let mut rows = rows_of();
    let (z, p) = (rows.zero(), rows.param(0));
    let one = rows.succ(z);
    let (sp, so) = (rows.sort(p), rows.sort(one));
    let (a, b) = (rows.proj(nat, 0, sp), rows.proj(nat, 0, so));
    assert!(!lvl_eq(&mut rows, sp, so));
    rows.row("np-level-lvleq-proj", &[("a", a), ("b", b)]);
    let reason = "missing structural premise NestedPublic(NpLvlEq(";
    rows.reject(
        &m,
        reason,
        Expect::Bus(Bus::NpLvlEq),
        "proj of other targets",
    );
}
