//! Controls of the `walk` rules (`docs/nested-public/walk.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation that
//! mirrors a con-leche function with its `vlean-conleche` mirror.
use std::collections::HashSet;
use std::rc::Rc;

use vlean_cert::ArrayNode;
use vlean_circuit::air::Bus;
use vlean_conleche::env::{ConstantInfo, ConstantVal, IndCaps};
use vlean_conleche::expr::{self as cl, Expr as Cl};
use vlean_conleche::level::Level as ClLevel;
use vlean_conleche::positivity::{self as pos, NestCtx};

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/walk.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-walk-entry-ok",
    "np-walk-entry-none-name",
    "np-walk-entry-none-head",
    "np-walk-entry-none-short",
    "np-walk-entry-none-kind",
    "np-walk-container-start",
    "np-walk-container-keep",
    "np-walk-container-skip",
    "np-walk-container-res-empty",
    "np-walk-container-res-some",
];

/// A row set over a certificate with a few slots, with base-relation rows and hand-stated facts
/// added at most once.
struct W {
    rows: Rows,
    done: HashSet<String>,
    /// The key `K = (block, first)` of the rows.
    block: u64,
    first: u64,
}

impl W {
    fn new() -> Self {
        let cert = emit(INDUCTIVES, &["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]);
        assert!(cert.slots.rows.len() >= 4);
        let mut rows = Rows::from_certificate(cert);
        let block = rows.exprs(&[]);
        Self {
            rows,
            done: HashSet::new(),
            block,
            first: 1,
        }
    }

    /// Four distinct slots.
    fn slots(&self) -> [u64; 4] {
        [0, 1, 2, 3]
    }

    /// `fields` with the key in front.
    fn keyed<'a>(&self, fields: &[(&'a str, u64)]) -> Vec<(&'a str, u64)> {
        [&[("block", self.block), ("first", self.first)], fields].concat()
    }

    /// Add a keyed row of this family.
    fn row(&mut self, rule: &str, fields: &[(&str, u64)]) {
        let fields = self.keyed(fields);
        self.rows.row(rule, &fields);
    }

    /// Add a row once.
    fn once(&mut self, rule: &str, fields: &[(&str, u64)]) {
        if self.done.insert(format!("{rule}{fields:?}")) {
            self.rows.row(rule, fields);
        }
    }

    /// State a fact of another family once.
    fn assume(&mut self, bus: Bus, values: &[u64]) {
        if self.done.insert(format!("{bus:?}{values:?}")) {
            self.rows.assume(bus, values);
        }
    }

    /// `K` followed by `values`.
    fn k(&self, values: &[u64]) -> Vec<u64> {
        [&[self.block, self.first], values].concat()
    }

    /// Derive `Spine(e, head, args)` and return `(head, args)`.
    fn spine(&mut self, e: u64) -> (u64, u64) {
        match self.rows.expr(e).node.clone() {
            ExprNode::App { function, argument } => {
                let (head, args) = self.spine(function);
                let mut entries = self.entries(args);
                entries.push(argument);
                let out = self.rows.exprs(&entries);
                let fields = [
                    ("e", e),
                    ("f", function),
                    ("a", argument),
                    ("h", head),
                    ("as", args),
                    ("as_prime", out),
                ];
                self.once("spine-app", &fields);
                (head, out)
            }
            _ => {
                let nil = self.rows.exprs(&[]);
                self.once("spine-head", &[("e", e), ("as", nil)]);
                (e, nil)
            }
        }
    }

    /// The entries of an expression array of these rows.
    fn entries(&self, a: u64) -> Vec<u64> {
        let mut out = Vec::new();
        let mut a = a;
        let arrays = &self.rows.certificate().stores.expression_arrays;
        loop {
            let row = arrays
                .rows
                .iter()
                .find(|row| row.id(arrays.providers) == Some(a))
                .unwrap();
            match row.node.node {
                ArrayNode::Nil => break,
                ArrayNode::Snoc { prefix, entry } => {
                    out.push(entry);
                    a = prefix;
                }
            }
        }
        out.reverse();
        out
    }

    /// Derive `Get(entries, i, entries[i])`.
    fn get(&mut self, entries: &[u64], i: usize) -> u64 {
        let n = entries.len();
        let (a, p) = (self.rows.exprs(entries), self.rows.exprs(&entries[..n - 1]));
        if i + 1 == n {
            self.once(
                "get-last",
                &[("a", a), ("p", p), ("e", entries[i]), ("i", i as u64)],
            );
        } else {
            self.get(&entries[..n - 1], i);
            let fields = [
                ("a", a),
                ("p", p),
                ("e", entries[i]),
                ("tail", entries[n - 1]),
                ("i", i as u64),
            ];
            self.once("get-prev", &fields);
        }
        entries[i]
    }

    /// Store a con-leche term (slot names, levels without parameters beyond `Param`).
    fn store(&mut self, e: &Cl) -> u64 {
        let rows = &mut self.rows;
        match e {
            Cl::BVar(i) => rows.bvar(*i),
            Cl::FVar(i, ty) => {
                let ty = self.store(ty);
                self.rows.fvar(*i, ty)
            }
            Cl::Sort(l) => {
                let l = self.level(l);
                self.rows.sort(l)
            }
            Cl::Const(n, us) => {
                let us: Vec<_> = us.iter().map(|u| self.level(u)).collect();
                let us = self.rows.levels(&us);
                self.rows.cnst(*n, us)
            }
            Cl::App(f, a) => {
                let (f, a) = (self.store(f), self.store(a));
                self.rows.app(f, a)
            }
            Cl::Lam(t, b) => {
                let (t, b) = (self.store(t), self.store(b));
                self.rows.lam(t, b)
            }
            Cl::ForallE(t, b) => {
                let (t, b) = (self.store(t), self.store(b));
                self.rows.pi(t, b)
            }
            Cl::LetE(t, x, b) => {
                let (t, x, b) = (self.store(t), self.store(x), self.store(b));
                self.rows.let_(t, x, b)
            }
            _ => unreachable!("no literal or projection is generated"),
        }
    }

    fn level(&mut self, l: &ClLevel) -> u64 {
        match l {
            ClLevel::Zero => self.rows.zero(),
            ClLevel::Param(p) => self.rows.param(*p),
            ClLevel::Succ(u) => {
                let u = self.level(u);
                self.rows.succ(u)
            }
            ClLevel::Max(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                self.rows.max(a, b)
            }
            ClLevel::IMax(a, b) => {
                let (a, b) = (self.level(a), self.level(b));
                self.rows.imax(a, b)
            }
        }
    }

    fn stores(&mut self, es: &[Cl]) -> u64 {
        let ids: Vec<_> = es.iter().map(|e| self.store(e)).collect();
        self.rows.exprs(&ids)
    }

    /// `const(k, [])`.
    fn name(&mut self, k: u64) -> u64 {
        self.store(&cl::cnst(k, vec![]))
    }

    /// The array of `const(k, [])` for `ks`.
    fn names(&mut self, ks: &[u64]) -> u64 {
        let names: Vec<_> = ks.iter().map(|&k| self.name(k)).collect();
        self.rows.exprs(&names)
    }
}

// The source records of the views, stated by hand (stream B).

/// `NpViewCtor(K, 0, k, 0, ty, np, nf, parent)` with `ty` stored.
fn view_ctor(w: &mut W, k: u64, ty: &Cl, np: u64, nf: u64, parent: u64) -> u64 {
    let ty = w.store(ty);
    let values = w.k(&[0, k, 0, ty, np, nf, parent]);
    w.assume(Bus::NpViewCtor, &values);
    ty
}

/// `NpViewInd(K, 0, c, 0, Sort 0, nparams, 0, [], ctors)`; returns the stored `ctors`.
fn view_ind(w: &mut W, c: u64, nparams: u64, ctors: &[u64]) -> (u64, u64) {
    let ty = w.store(&cl::sort0());
    let names: Vec<_> = ctors.iter().map(|&k| w.name(k)).collect();
    let (all, ctors) = (w.rows.exprs(&[]), w.rows.exprs(&names));
    let values = w.k(&[0, c, 0, ty, nparams, 0, all, ctors]);
    w.assume(Bus::NpViewInd, &values);
    (ty, ctors)
}

// `nestCtorEntry`.

/// The case of `nestCtorEntry C (find k)` for a constructor record, with its rows; returns
/// `(ok, nPc, nF)`. `NpStrip` and `NpPiAll` (stream A2) are stated by hand.
fn entry_ctor(w: &mut W, container: u64, k: u64, ty: &Cl, np: u64, nf: u64) -> (u64, u64, u64) {
    let parent = container;
    let tyid = view_ctor(w, k, ty, np, nf, parent);
    let view = [
        ("container", container),
        ("k", k),
        ("arity", 0),
        ("ty", tyid),
        ("np", np),
        ("nf", nf),
        ("parent", parent),
    ];
    let Some((doms, body)) = cl::strip_pis(np + nf, ty) else {
        let (doms, res) = cl::pi_binders(ty);
        let (ds, res) = (w.stores(&doms), w.store(&res));
        let count = doms.len() as u64;
        w.assume(Bus::NpPiAll, &[tyid, count, ds, res]);
        let fields = [&view[..], &[("n", count), ("ds", ds), ("res", res)]].concat();
        w.row("np-walk-entry-none-short", &fields);
        return (0, 0, 0);
    };
    let (ds, body) = (w.stores(&doms), w.store(&body));
    w.assume(Bus::NpStrip, &[tyid, np + nf, ds, body]);
    let (head, args) = w.spine(body);
    let fields = [
        &view[..],
        &[("ds", ds), ("body", body), ("head", head), ("args", args)],
    ]
    .concat();
    match w.rows.expr(head).node {
        ExprNode::Const { slot, .. } if slot == container => {
            w.row("np-walk-entry-ok", &fields);
            (1, np, nf)
        }
        ExprNode::Const { .. } => {
            w.row("np-walk-entry-none-name", &fields);
            (0, 0, 0)
        }
        _ => {
            w.row("np-walk-entry-none-head", &fields);
            (0, 0, 0)
        }
    }
}

/// `nestCtorEntry C (find k)` when `k` has no constructor record.
fn entry_not(w: &mut W, container: u64, k: u64) -> (u64, u64, u64) {
    let values = w.k(&[k, 2]);
    w.assume(Bus::NpViewNot, &values);
    w.row(
        "np-walk-entry-none-kind",
        &[("container", container), ("k", k)],
    );
    (0, 0, 0)
}

/// `Π (_ : Sort 0)^n, body`.
fn pis(n: u64, body: Cl) -> Cl {
    (0..n).fold(body, |b, _| cl::pi(cl::sort0(), b))
}

/// `H (bvar 0)`.
fn headed(h: u64) -> Cl {
    cl::app(cl::cnst(h, vec![]), cl::bvar(0))
}

const MISSING: &str = "missing structural premise NestedPublic(";

#[test]
fn entry_ok() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k, d, _] = w.slots();
    assert_eq!(
        entry_ctor(&mut w, c, k, &pis(2, headed(c)), 1, 1),
        (1, 1, 1)
    );
    w.rows.accept(&m);
    // Rejected: the result is headed by `d`, not by the container.
    let mut w = W::new();
    entry_ctor(&mut w, c, k, &pis(2, headed(d)), 1, 1);
    w.rows.nth("np-walk-entry-none-name", 0).rule = "np-walk-entry-ok".into();
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-entry-ok")),
        "ok with another head",
    );
}

#[test]
fn entry_none_name() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k, d, _] = w.slots();
    assert_eq!(
        entry_ctor(&mut w, c, k, &pis(1, headed(d)), 1, 0),
        (0, 0, 0)
    );
    w.rows.accept(&m);
    // Rejected: the head is the container.
    let mut w = W::new();
    entry_ctor(&mut w, c, k, &pis(1, headed(c)), 1, 0);
    w.rows.nth("np-walk-entry-ok", 0).rule = "np-walk-entry-none-name".into();
    w.rows.reject(
        &m,
        "names the container",
        Expect::Air(air_of(&m, "np-walk-entry-none-name")),
        "none-name at the container",
    );
}

#[test]
fn entry_none_head() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k, ..] = w.slots();
    let body = cl::app(cl::bvar(0), cl::sort0());
    assert_eq!(entry_ctor(&mut w, c, k, &pis(1, body), 0, 1), (0, 0, 0));
    w.rows.accept(&m);
    // Rejected: a constant head.
    let mut w = W::new();
    let [c, k, d, _] = w.slots();
    entry_ctor(&mut w, c, k, &pis(1, headed(d)), 0, 1);
    w.rows.nth("np-walk-entry-none-name", 0).rule = "np-walk-entry-none-head".into();
    w.rows.reject(
        &m,
        "has a constant head",
        Expect::Air(air_of(&m, "np-walk-entry-none-head")),
        "none-head at a constant",
    );
}

#[test]
fn entry_none_short() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k, ..] = w.slots();
    assert_eq!(
        entry_ctor(&mut w, c, k, &pis(1, headed(c)), 1, 1),
        (0, 0, 0)
    );
    w.rows.accept(&m);
    // Rejected: two binders are enough for `nPc + nF = 2`.
    let mut w = W::new();
    let ty = pis(2, headed(c));
    let tyid = view_ctor(&mut w, k, &ty, 1, 1, c);
    let (doms, res) = cl::pi_binders(&ty);
    let (ds, res) = (w.stores(&doms), w.store(&res));
    w.assume(Bus::NpPiAll, &[tyid, 2, ds, res]);
    let fields = [
        ("container", c),
        ("k", k),
        ("arity", 0),
        ("ty", tyid),
        ("np", 1),
        ("nf", 1),
        ("parent", c),
        ("n", 2),
        ("ds", ds),
        ("res", res),
    ];
    w.row("np-walk-entry-none-short", &fields);
    w.rows.reject(
        &m,
        "has enough binders",
        Expect::Bus(Bus::Range12),
        "none-short with enough binders",
    );
}

#[test]
fn entry_none_kind() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k, ..] = w.slots();
    assert_eq!(entry_not(&mut w, c, k), (0, 0, 0));
    w.rows.accept(&m);
    // Rejected: no record says `k` is no constructor.
    let mut w = W::new();
    w.row("np-walk-entry-none-kind", &[("container", c), ("k", k)]);
    w.rows.reject(
        &m,
        &format!("{MISSING}NpViewNot"),
        Expect::Bus(Bus::NpViewNot),
        "none-kind without its record",
    );
}

// `nestContainer`.

/// The rows of `nestContainer ctx c` over `ctors`, given each constructor's `nestCtorEntry`
/// (already derived or stated); returns `(nPc, cs)` with `cs` the kept constructors' slots.
fn container(
    w: &mut W,
    c: u64,
    nparams: u64,
    ctors: &[u64],
    entries: &[(u64, u64, u64)],
) -> (u64, Vec<u64>) {
    let (ty, ctors_id) = view_ind(w, c, nparams, ctors);
    let all = w.rows.exprs(&[]);
    let view = [
        ("container", c),
        ("arity", 0),
        ("ty", ty),
        ("nparams", nparams),
        ("n_idx", 0),
        ("all", all),
        ("ctors", ctors_id),
    ];
    let names: Vec<_> = ctors.iter().map(|&k| w.name(k)).collect();
    let mut kept: Vec<u64> = Vec::new();
    let mut first_pc = 0;
    let nil = w.rows.exprs(&[]);
    w.row(
        "np-walk-container-start",
        &[&view[..], &[("acc", nil)]].concat(),
    );
    for (i, (&k, &(ok, np, nf))) in ctors.iter().zip(entries).enumerate() {
        let x = w.get(&names, i);
        let acc = w.names(&kept);
        let step = [
            ("i", i as u64),
            ("acc", acc),
            ("first_pc", first_pc),
            ("x", x),
            ("k", k),
        ];
        if ok == 1 {
            let lnil = w.rows.levels(&[]);
            let entry = w.rows.cnst(k, lnil);
            let first2 = if kept.is_empty() { np } else { first_pc };
            kept.push(k);
            let acc2 = w.names(&kept);
            let keep = [
                ("np", np),
                ("nf", nf),
                ("entry", entry),
                ("lnil", lnil),
                ("acc_prime", acc2),
                ("first_pc_prime", first2),
            ];
            w.row(
                "np-walk-container-keep",
                &[&view[..], &step, &keep].concat(),
            );
            first_pc = first2;
        } else {
            w.row("np-walk-container-skip", &[&view[..], &step].concat());
        }
    }
    let acc = w.names(&kept);
    let end = [
        ("i", ctors.len() as u64),
        ("acc", acc),
        ("first_pc", first_pc),
    ];
    if kept.is_empty() {
        w.row("np-walk-container-res-empty", &[&view[..], &end].concat());
        (nparams, kept)
    } else {
        w.row("np-walk-container-res-some", &[&view[..], &end].concat());
        (first_pc, kept)
    }
}

/// State `NpCtorEntry(K, c, k, entry…)` by hand.
fn assume_entry(w: &mut W, c: u64, k: u64, entry: (u64, u64, u64)) {
    let values = w.k(&[c, k, entry.0, entry.1, entry.2]);
    w.assume(Bus::NpCtorEntry, &values);
}

/// A container `c` with constructors `ks` whose entries are stated by hand.
fn container_stated(
    w: &mut W,
    c: u64,
    nparams: u64,
    ks: &[(u64, (u64, u64, u64))],
) -> (u64, Vec<u64>) {
    for &(k, e) in ks {
        assume_entry(w, c, k, e);
    }
    let (ctors, entries): (Vec<_>, Vec<_>) = ks.iter().copied().unzip();
    container(w, c, nparams, &ctors, &entries)
}

#[test]
fn container_start_and_res_empty() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, ..] = w.slots();
    // No constructor: the recorded parameter count.
    assert_eq!(container_stated(&mut w, c, 3, &[]), (3, vec![]));
    w.rows.accept(&m);
    // Rejected: `start` with a nonempty accumulator.
    let mut w = W::new();
    let (ty, ctors) = view_ind(&mut w, c, 3, &[]);
    let (all, acc) = (w.rows.exprs(&[]), w.names(&[c]));
    let view = [
        ("container", c),
        ("arity", 0),
        ("ty", ty),
        ("nparams", 3),
        ("n_idx", 0),
        ("all", all),
        ("ctors", ctors),
        ("acc", acc),
    ];
    w.row("np-walk-container-start", &view);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-container-start")),
        "start with an entry",
    );
    // Rejected: `res-empty` before the last constructor is read.
    let mut w = W::new();
    let [c, k, ..] = w.slots();
    container_stated(&mut w, c, 3, &[(k, (0, 0, 0))]);
    w.rows.set("np-walk-container-res-empty", 0, "i", 0);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-container-res-empty")),
        "res-empty early",
    );
}

#[test]
fn container_keep_skip_res_some() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k1, k2, k3] = w.slots();
    let ks = [(k1, (1, 2, 1)), (k2, (0, 0, 0)), (k3, (1, 2, 0))];
    assert_eq!(container_stated(&mut w, c, 5, &ks), (2, vec![k1, k3]));
    w.rows.accept(&m);
    // Rejected: `keep` records another first parameter count.
    let mut w = W::new();
    container_stated(&mut w, c, 5, &ks);
    w.rows.set("np-walk-container-keep", 0, "first_pc_prime", 4);
    w.rows.set("np-walk-container-skip", 0, "first_pc", 4);
    w.rows.set("np-walk-container-keep", 1, "first_pc", 4);
    w.rows.set("np-walk-container-keep", 1, "first_pc_prime", 4);
    w.rows.set("np-walk-container-res-some", 0, "first_pc", 4);
    w.rows.reject(
        &m,
        "wrong first nPc",
        Expect::Air(air_of(&m, "np-walk-container-keep")),
        "keep with another nPc",
    );
    // Rejected: `skip` drops a constructor whose entry is kept.
    let mut w = W::new();
    assume_entry(&mut w, c, k1, (1, 2, 1));
    container(&mut w, c, 5, &[k1], &[(0, 0, 0)]);
    w.rows.reject(
        &m,
        &format!("{MISSING}NpCtorEntry"),
        Expect::Bus(Bus::NpCtorEntry),
        "skip a kept constructor",
    );
    // Rejected: `res-some` with an empty accumulator.
    let mut w = W::new();
    container_stated(&mut w, c, 5, &[(k2, (0, 0, 0))]);
    w.rows.nth("np-walk-container-res-empty", 0).rule = "np-walk-container-res-some".into();
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-container-res-some")),
        "res-some with nothing kept",
    );
}

/// A small generator (a linear congruential generator).
fn pick(seed: &mut u64, n: u64) -> u64 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*seed >> 33) % n
}

/// On 36 generated containers, whose constructor names resolve to no constructor, or to a
/// constructor whose result is headed by the container, by another constant, by a variable, or
/// lies beyond its binders, the rows derive `nestCtorEntry` and `nestContainer` exactly as
/// con-leche computes them, and both checkers accept the derivations.
#[test]
fn entry_and_container_agree_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 11;
    for case in 0..36 {
        w.first = case + 1;
        let [c, others @ ..] = w.slots();
        let count = pick(&mut seed, 4) as usize;
        let ks = &others[..count.min(3)];
        let nparams = pick(&mut seed, 3);
        let mut infos = Vec::new();
        for &k in ks {
            let (np, nf) = (pick(&mut seed, 3), pick(&mut seed, 2));
            let head = match pick(&mut seed, 4) {
                0 => headed(c),
                1 => headed(others[0]),
                2 => cl::app(cl::bvar(0), cl::sort0()),
                _ => cl::cnst(c, vec![]),
            };
            let binders = (np + nf + pick(&mut seed, 2)).saturating_sub(pick(&mut seed, 2));
            let ty = pis(binders, head);
            let info = match pick(&mut seed, 5) {
                0 => None,
                _ => Some((ty, np, nf)),
            };
            infos.push((k, info));
        }
        let records = infos.clone();
        let ctors: Vec<u64> = ks.to_vec();
        let ind = ConstantInfo::IndInfo(
            ConstantVal {
                name: c,
                level_params: vec![],
                ty: cl::sort0(),
            },
            IndCaps {
                eta: false,
                all: vec![],
                nparams,
                n_idx: 0,
                ctors: ctors.clone(),
                never_zero: false,
            },
        );
        let find = move |n: u64| -> Option<ConstantInfo> {
            if n == c {
                return Some(ind.clone());
            }
            let (_, info) = records.iter().find(|(k, _)| *k == n)?;
            let (ty, np, nf) = info.clone()?;
            Some(ConstantInfo::CtorInfo(
                ConstantVal {
                    name: n,
                    level_params: vec![],
                    ty,
                },
                np,
                nf,
                c,
            ))
        };
        let ctx = NestCtx {
            names: vec![],
            lps: vec![],
            n_p: 0,
            n_idxs: vec![],
            params: vec![],
            sort: ClLevel::Zero,
            find: Rc::new(find),
            formers: vec![],
        };
        let expected = pos::nest_container(&ctx, c).unwrap();
        let mut entries = Vec::new();
        for (k, info) in &infos {
            let entry = match info {
                None => entry_not(&mut w, c, *k),
                Some((ty, np, nf)) => entry_ctor(&mut w, c, *k, ty, *np, *nf),
            };
            let reference = (ctx.find)(*k).and_then(|ci| pos::nest_ctor_entry(c, &ci));
            let reference = reference.map_or((0, 0, 0), |(_, np, nf)| (1, np, nf));
            assert_eq!(entry, reference, "case {case} entry {k}");
            entries.push(entry);
        }
        let (n_pc, cs) = container(&mut w, c, nparams, &ctors, &entries);
        let names: Vec<_> = expected.1.iter().map(|(cv, _)| cv.name).collect();
        assert_eq!((n_pc, cs), (expected.0, names), "case {case}");
    }
    reaches(&w, "np-walk-entry-", 5);
    reaches(&w, "np-walk-container-", 5);
    w.rows.accept(&m);
}

/// The rows use `count` distinct rules named with `prefix`.
fn reaches(w: &W, prefix: &str, count: usize) {
    let rules: HashSet<_> = w
        .rows
        .certificate()
        .rules
        .iter()
        .filter(|row| row.rule.starts_with(prefix))
        .map(|row| row.rule.as_str())
        .collect();
    assert_eq!(rules.len(), count, "{prefix}: {rules:?}");
}
