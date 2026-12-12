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
    "np-walk-const",
    "np-walk-pi",
    "np-walk-hole",
    "np-walk-frame-hole",
    "np-walk-cont-app-flat",
    "np-walk-cont-app-stack",
    "np-walk-cont-let-flat",
    "np-walk-cont-let-stack",
    "np-walk-fvball-nil",
    "np-walk-fvball-cons",
    "np-walk-seedmap-nil",
    "np-walk-seedmap-cons",
    "np-walk-seed",
    "np-walk-frame",
    "np-walk-ctors-nil",
    "np-walk-ctors-cons",
    "np-walk-tele-nil",
    "np-walk-tele-cons",
    "np-walk-notin-nil",
    "np-walk-notin-cons",
    "np-walk-site-none",
    "np-walk-site-pi",
    "np-walk-site-let",
    "np-walk-site-fvar",
    "np-walk-site-ind",
    "np-walk-sites-nil",
    "np-walk-sites-step",
    "np-walk-instlit",
    "np-walk-instbind-nil",
    "np-walk-instbind-step",
    "np-walk-keyat",
    "np-walk-groupctors-nil",
    "np-walk-groupctors-cons-eq",
    "np-walk-groupctors-cons-empty",
    "np-walk-mates-start",
    "np-walk-mates-keep",
    "np-walk-mates-dup",
    "np-walk-filterne-nil",
    "np-walk-filterne-keep",
    "np-walk-filterne-drop",
    "np-walk-crest",
    "np-walk-img-nil",
    "np-walk-img-member",
    "np-walk-img-frame",
    "np-walk-img-none",
    "np-walk-ctornf",
    "np-walk-uniform",
    "np-walk-fields-nil",
    "np-walk-fields-step-type",
    "np-walk-fields-step-small",
    "np-walk-fields-step-zero",
    "np-walk-fields-step-index",
    "np-walk-holes-nil",
    "np-walk-holes-step",
    "np-walk-seedfuel-nil",
    "np-walk-seedfuel-step",
    "np-walk-absctor",
    "np-walk-roottele",
    "np-walk-rootfuel-nil",
    "np-walk-rootfuel-step",
    "np-walk-rootwalk",
    "np-walk-rootwalkall-nil",
    "np-walk-rootwalkall-step",
    "np-walk-rootloop-nil",
    "np-walk-rootloop-step",
    "np-walk-rootloop-next",
    "np-walk-root",
    "np-walk-grpcheck-nil",
    "np-walk-grpcheck-step-head",
    "np-walk-grpcheck-step-tail",
    "np-walk-grpnews-nil",
    "np-walk-grpnews-cons",
    "np-walk-u4-nil",
    "np-walk-u4-ord",
    "np-walk-u4-rec",
    "np-walk-u4-rec-short",
    "np-walk-progscoped-nil",
    "np-walk-progscoped-cons",
    "np-walk-entry-ok",
    "np-walk-entry-none-name",
    "np-walk-entry-none-head",
    "np-walk-entry-none-short",
    "np-walk-entry-none-kind",
    "np-walk-container-nil",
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
        let names = [
            "Nat",
            "Nat.zero",
            "Nat.succ",
            "Nat.rec",
            "True",
            "True.intro",
            "True.rec",
            "Empty",
            "Empty.rec",
        ];
        let cert = emit(INDUCTIVES, &names);
        assert!(cert.slots.rows.len() >= 9);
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

    /// Derive `Concat(a, b, a ++ b)` and return `a ++ b`.
    fn concat(&mut self, a: &[u64], b: &[u64]) -> u64 {
        let (aid, bid) = (self.rows.exprs(a), self.rows.exprs(b));
        let Some((&x, prefix)) = b.split_last() else {
            self.once("concat-nil", &[("a", aid), ("b", bid)]);
            return aid;
        };
        let q = self.concat(a, prefix);
        let p = self.rows.exprs(prefix);
        let out = self.rows.exprs(&[a, b].concat());
        let fields = [
            ("a", aid),
            ("b", bid),
            ("p", p),
            ("out", out),
            ("q", q),
            ("x", x),
        ];
        self.once("concat-snoc", &fields);
        out
    }

    /// Derive `Apps(f, xs, mkAppN f xs)` and return the application.
    fn apps(&mut self, f: u64, xs: &[u64]) -> u64 {
        let xsid = self.rows.exprs(xs);
        let Some((&x, prefix)) = xs.split_last() else {
            self.once("apps-nil", &[("f", f), ("xs", xsid)]);
            return f;
        };
        let g = self.apps(f, prefix);
        let p = self.rows.exprs(prefix);
        let out = self.rows.app(g, x);
        let fields = [
            ("f", f),
            ("xs", xsid),
            ("p", p),
            ("x", x),
            ("g", g),
            ("out", out),
        ];
        self.once("apps-snoc", &fields);
        out
    }

    /// Derive `IndMember(c, [const t | t ∈ slots], bit)` and return the bit.
    fn member(&mut self, c: u64, slots: &[u64]) -> u64 {
        let block = self.names(slots);
        let Some((&t, prefix)) = slots.split_last() else {
            self.once("ind-member-nil", &[("block", block), ("c", c)]);
            return 0;
        };
        let inner = self.member(c, prefix);
        let bit = u64::from(t == c) | inner;
        let (p, entry) = (self.names(prefix), self.name(t));
        let fields = [
            ("bit", bit),
            ("block", block),
            ("c", c),
            ("entry", entry),
            ("inner", inner),
            ("p", p),
            ("t", t),
        ];
        self.once("ind-member-snoc", &fields);
        bit
    }

    /// Derive `Contains(entries, x, bit)` (by id) and return the bit.
    fn contains(&mut self, entries: &[u64], x: u64) -> u64 {
        let xs = self.rows.exprs(entries);
        let Some((&tail, prefix)) = entries.split_last() else {
            self.once("contains-nil", &[("x", x), ("xs", xs)]);
            return 0;
        };
        let inner = self.contains(prefix, x);
        let bit = u64::from(tail == x) | inner;
        let p = self.rows.exprs(prefix);
        let fields = [
            ("x", x),
            ("xs", xs),
            ("p", p),
            ("tail", tail),
            ("inner", inner),
            ("bit", bit),
        ];
        self.once("contains-snoc", &fields);
        bit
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

// The source records of the views, stated by hand (`view`).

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
/// `(ok, nPc, nF)`. `NpStrip` and `NpPiAll` (`tele`) are stated by hand.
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
    // `filterMap` from the last constructor: the kept suffix and its head's `nPc`.
    let mut kept: Vec<u64> = Vec::new();
    let mut first_pc = 0;
    let nil = w.rows.exprs(&[]);
    let end = [("i", ctors.len() as u64), ("acc", nil)];
    w.row("np-walk-container-nil", &[&view[..], &end].concat());
    for (i, (&k, &(ok, np, nf))) in ctors.iter().zip(entries).enumerate().rev() {
        let x = w.get(&names, i);
        let rest = w.names(&kept);
        let step = [("i", i as u64), ("x", x), ("k", k)];
        if ok == 1 {
            let lnil = w.rows.levels(&[]);
            let entry = w.rows.cnst(k, lnil);
            let rest_ids: Vec<_> = kept.iter().map(|&t| w.name(t)).collect();
            let acc = w.concat(&[entry], &rest_ids);
            let sx = w.rows.exprs(&[entry]);
            let keep = [
                ("acc", acc),
                ("np", np),
                ("nf", nf),
                ("entry", entry),
                ("lnil", lnil),
                ("nil", nil),
                ("sx", sx),
                ("acc_prime", rest),
                ("first_pc_prime", first_pc),
            ];
            w.row(
                "np-walk-container-keep",
                &[&view[..], &step, &keep].concat(),
            );
            kept.insert(0, k);
            first_pc = np;
        } else {
            let skip = [("acc", rest), ("first_pc", first_pc)];
            w.row(
                "np-walk-container-skip",
                &[&view[..], &step, &skip].concat(),
            );
        }
    }
    let acc = w.names(&kept);
    let end = [("acc", acc), ("first_pc", first_pc)];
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
fn container_nil_and_res_empty() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, ..] = w.slots();
    // No constructor: the recorded parameter count.
    assert_eq!(container_stated(&mut w, c, 3, &[]), (3, vec![]));
    w.rows.accept(&m);
    // Rejected: `nil` with a nonempty list.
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
        ("i", 0),
        ("acc", acc),
    ];
    w.row("np-walk-container-nil", &view);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-container-nil")),
        "nil with an entry",
    );
    // Rejected: `nil` before the last constructor is read.
    let mut w = W::new();
    let [c, k, ..] = w.slots();
    container_stated(&mut w, c, 3, &[(k, (0, 0, 0))]);
    w.rows.set("np-walk-container-nil", 0, "i", 0);
    w.rows.remove("np-walk-container-skip", 0);
    w.rows.reject(
        &m,
        "has a constructor left",
        Expect::Air(air_of(&m, "np-walk-container-nil")),
        "container-nil early",
    );
}

#[test]
fn container_keep_skip_res_some() {
    let m = Mutations::new();
    let mut w = W::new();
    let [c, k1, k2, k3] = w.slots();
    let ks = [(k1, (1, 2, 1)), (k2, (0, 0, 0)), (k3, (1, 3, 0))];
    // The head's `nPc` is the first kept constructor's.
    assert_eq!(container_stated(&mut w, c, 5, &ks), (2, vec![k1, k3]));
    w.rows.accept(&m);
    // Rejected: `res-some` reading another head `nPc` than `keep` gives.
    let mut w = W::new();
    container_stated(&mut w, c, 5, &ks);
    w.rows.set("np-walk-container-res-some", 0, "first_pc", 3);
    w.rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpContainer),
        "res-some with another nPc",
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
    // Rejected: `res-some` with an empty list.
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

// `WalkAt`.

/// The walk context of the controls: one member (slot 0), `nP = 1`, so `ctx.hiAt 0 = 2`. States
/// `NpHdr` and `NpHdrA` (`header`) and returns the header fields of a row.
fn hdr(w: &mut W) -> Vec<(&'static str, u64)> {
    let nil = w.rows.exprs(&[]);
    hdr_with(w, nil)
}

/// [`hdr`] with the header's member holes `holes`.
fn hdr_with(w: &mut W, holes: u64) -> Vec<(&'static str, u64)> {
    let (nil, lnil, zero) = (w.rows.exprs(&[]), w.rows.levels(&[]), w.rows.zero());
    let names = w.names(&[0]);
    let params = w.stores(&[cl::fvar(0, cl::sort0())]);
    let mut scalars = vec![0; 16];
    scalars[2] = 1;
    scalars[13] = zero;
    let values = w.k(&scalars);
    w.assume(Bus::NpHdr, &values);
    let arrays = [
        params, holes, nil, nil, nil, lnil, lnil, lnil, zero, names, nil, nil,
    ];
    let values = w.k(&arrays);
    w.assume(Bus::NpHdrA, &values);
    let hdr = [
        "hq",
        "hnu",
        "n_p",
        "hlarge",
        "hk",
        "hnrecs",
        "hnaux",
        "hnslots",
        "hncls",
        "hnminors",
        "hnrules",
        "hntbls",
        "hrecpre",
        "hsort",
        "hisprop",
        "hrecursive",
    ];
    let hdra = [
        "hparams", "hholes", "hth", "hphs", "hchs", "hidlv", "hshlv", "hreclv", "helim", "names",
        "hrecs", "hmapps",
    ];
    hdr.into_iter()
        .zip(scalars)
        .chain(hdra.into_iter().zip(arrays))
        .collect()
}

/// The walk parameters `h, n` and an empty `act` and `prog`.
fn wp(w: &mut W, h: u64, n: u64) -> Vec<(&'static str, u64)> {
    let nil = w.rows.exprs(&[]);
    vec![
        ("h", h),
        ("n", n),
        ("act", nil),
        ("p_k", nil),
        ("p_h", nil),
        ("p_b", nil),
    ]
}

/// `NpOcc(x, names, 1, hi, bit)` and `NpOccAny(xs, names, 1, hi, 0, 0)` by hand (`occur`).
fn occ(w: &mut W, x: u64, hi: u64, bit: u64) {
    let names = w.names(&[0]);
    w.assume(Bus::NpOcc, &[x, names, 1, hi, bit]);
}
fn occ_none(w: &mut W, xs: u64, hi: u64) {
    let names = w.names(&[0]);
    w.assume(Bus::NpOccAny, &[xs, names, 1, hi, 0, 0]);
}

fn fields(parts: &[&[(&'static str, u64)]]) -> Vec<(&'static str, u64)> {
    parts.concat()
}

#[test]
fn walk_const() {
    let m = Mutations::new();
    // `bit` is `w`'s stated occurrence bit; `other` records another form.
    let build = |n: u64, bit: u64, other: bool| {
        let mut w = W::new();
        let e = w.store(&cl::sort0());
        let values = w.k(&[1, 0, e, e]);
        w.assume(Bus::NpNorm, &values);
        occ(&mut w, e, 2, bit);
        let nf = if other {
            w.store(&cl::fvar(0, cl::sort0()))
        } else {
            e
        };
        let row = fields(&[
            &wp(&mut w, 0, n),
            &hdr(&mut w),
            &[
                ("dep", 2),
                ("kb", 0),
                ("e", e),
                ("w", e),
                ("hn", 0),
                ("bit_e", bit),
                ("nf", nf),
            ],
        ]);
        w.row("np-walk-const", &row);
        w
    };
    build(1, 0, false).rows.accept(&m);
    build(0, 0, false).rows.reject(
        &m,
        "at fuel 0",
        Expect::Bus(Bus::Range12),
        "const at fuel 0",
    );
    // Rejected: a normal form with an occurrence (`occ w = 0` read, `1` stated).
    build(1, 1, false).rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpOcc),
        "const with an occurrence",
    );
    // Rejected: a recorded form that is neither `e` nor `w`.
    build(1, 0, true).rows.reject(
        &m,
        "records the wrong form",
        Expect::Air(air_of(&m, "np-walk-const")),
        "const recording another form",
    );
}

#[test]
fn walk_pi() {
    let m = Mutations::new();
    // `dom` is the domain's stated occurrence bit.
    let build = |m_fuel: u64, dom: u64| {
        let mut w = W::new();
        let a = w.store(&cl::sort0());
        let body = cl::app(cl::cnst(0, vec![]), cl::bvar(0));
        let fv_cl = cl::fvar(2, cl::sort0());
        let b = w.store(&body);
        let e = w.rows.pi(a, b);
        let fv = w.store(&fv_cl);
        let b2 = w.store(&cl::instantiate1(&body, &fv_cl, 0));
        let values = w.k(&[1, 0, 0, e, e]);
        w.assume(Bus::NpHN, &values);
        occ(&mut w, e, 2, 1);
        occ(&mut w, a, 2, dom);
        w.assume(Bus::NpInst1, &[b, fv, 0, b2]);
        let nil = w.rows.exprs(&[]);
        let values = w.k(&[0, m_fuel, nil, nil, nil, nil, 3, 1, b2, 1, b2]);
        w.assume(Bus::NpWalkField, &values);
        let abs = w.store(&body);
        w.assume(Bus::NpAbs1, &[b2, 2, 0, abs]);
        let nf = w.rows.pi(a, abs);
        let row = fields(&[
            &wp(&mut w, 1, 1),
            &hdr(&mut w),
            &[
                ("dep", 2),
                ("kb", 0),
                ("e", e),
                ("a", a),
                ("b", b),
                ("hh", 0),
                ("fv", fv),
            ],
            &[
                ("b_prime", b2),
                ("h_prime", 0),
                ("m", m_fuel),
                ("code", 1),
                ("nb", b2),
            ],
            &[("abs", abs), ("nf", nf)],
        ]);
        w.row("np-walk-pi", &row);
        w
    };
    build(0, 0).rows.accept(&m);
    build(1, 0).rows.reject(
        &m,
        "does not lower the fuel",
        Expect::Bus(Bus::Range12),
        "pi at the same fuel",
    );
    // Rejected (`ha`): an occurrence in the domain.
    build(0, 1).rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpOcc),
        "pi with a domain occurrence",
    );
}

#[test]
fn walk_hole() {
    let m = Mutations::new();
    // `n_idx` is the member's recorded index count.
    let build = |i: u64, n_idx: u64| {
        let mut w = W::new();
        let ty = w.store(&cl::sort0());
        let x = w.store(&cl::sort0());
        let f = w.rows.fvar(i, ty);
        let e = w.rows.app(f, x);
        let values = w.k(&[1, 0, 0, e, e]);
        w.assume(Bus::NpHN, &values);
        occ(&mut w, e, 2, 1);
        let (head, args) = w.spine(e);
        let values = w.k(&[i - 1, 0, n_idx, 0, ty, ty]);
        w.assume(Bus::NpMem, &values);
        occ_none(&mut w, args, 2);
        let row = fields(&[
            &wp(&mut w, 0, 1),
            &hdr(&mut w),
            &[
                ("dep", 2),
                ("kb", 0),
                ("e", e),
                ("w", e),
                ("hh", 0),
                ("head", head),
            ],
            &[
                ("args", args),
                ("i", i),
                ("ty", ty),
                ("mem_slot", 0),
                ("mem_n_idx", n_idx),
            ],
            &[("mem_n_ctors", 0), ("mem_ty", ty), ("mem_ty_r", ty)],
        ]);
        w.row("np-walk-hole", &row);
        w
    };
    build(1, 1).rows.accept(&m);
    build(2, 1).rows.reject(
        &m,
        "is no member hole",
        Expect::Bus(Bus::Range12),
        "hole above the members",
    );
    // Rejected (`hlen`): the member's index count is not the argument count.
    build(1, 2).rows.reject(
        &m,
        "has the wrong arity",
        Expect::Air(air_of(&m, "np-walk-hole")),
        "hole at the wrong arity",
    );
    // The kind code `c + 8t` stays below 2^28: `t < 2^25`. No control can hold 2^25 member
    // names, so the bound is checked at the AIR on the accepted row moved to member `t`.
    let moved = |t: u64| {
        let mut traces = build(1, 1).rows.traces(&m);
        hole_moved(&m, &mut traces, t);
        let failing = m.failing_airs(&traces);
        let out_of_range = super::harness::unbalanced_messages(&m, &traces)
            .into_iter()
            .any(|(bus, message)| bus == Bus::Range12.index() && message[0] >= 1 << 12);
        (failing, out_of_range)
    };
    assert_eq!(moved(0), (Default::default(), false), "hole moved in place");
    assert_eq!(
        moved((1 << 25) - 1),
        (Default::default(), false),
        "hole below the bound"
    );
    assert_eq!(
        moved(1 << 25),
        (Default::default(), true),
        "hole at the bound"
    );
    // `8t ≡ -1 (mod p)`: the recursive code would wrap to `ordinary`.
    assert_eq!(
        moved(251_658_240),
        (Default::default(), true),
        "hole at the wrap"
    );
}

/// Move the `np-walk-hole` row of [`walk_hole`]'s accepted control (`nP = 1`) to member `t`:
/// its variable `fvar (1 + t)` and a `names` of length `t + 1`, every range-check limb of the
/// row recomputed. Only the row's lookups change (its records, member and occurrence facts and
/// range limbs), so its own equations still hold.
fn hole_moved(m: &Mutations, traces: &mut Traces, t: u64) {
    use p3_field::PrimeField32;
    use vlean_circuit::air::{Cell, Column};
    let rule = "np-walk-hole";
    let (air, rows) = rule_rows(&m.circuit, traces, rule);
    let vlean_circuit::Table::Group(group) = &m.circuit.tables()[air - IMPORTS_AIR] else {
        panic!("{rule} is grouped");
    };
    let member = m.circuit.locate(rule).unwrap().1.unwrap();
    let spec = &group.members()[member];
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let width = matrix.width;
    let row = &mut matrix.values[rows[0] * width..(rows[0] + 1) * width];
    let mut local: Vec<F> = group
        .member_columns(member)
        .iter()
        .map(|&i| row[i])
        .collect();
    let record = |id: &str, bus: Bus, offset: usize| {
        let key = spec.clone().input(id);
        spec.columns()
            .iter()
            .position(
                |c| matches!(c, Column::Record(b, e, i) if *b == bus && *e == key && *i == offset),
            )
            .unwrap()
    };
    let i = spec.input_column("i").unwrap();
    local[i] = F::from_u64(1 + t);
    local[record("head", Bus::Expr, 1)] = F::from_u64(1 + t);
    local[record("names", Bus::ExprArray, 3)] = F::from_u64(t + 1);
    for (k, column) in spec.columns().iter().enumerate() {
        if let Column::Low(v) = column {
            let value = v
                .eval(|cell| match cell {
                    Cell::Local(j) => local[j],
                    _ => unreachable!("a row-local range check"),
                })
                .as_canonical_u32();
            let high = spec
                .columns()
                .iter()
                .position(|c| matches!(c, Column::High(w) if w == v))
                .unwrap();
            local[k] = F::from_u32(value & 0xffff);
            local[high] = F::from_u32(value >> 16);
        }
    }
    for (&column, value) in group.member_columns(member).iter().zip(local) {
        row[column] = value;
    }
}

#[test]
fn walk_frame_hole() {
    let m = Mutations::new();
    let build = |arity: usize, n: u64| {
        let mut w = W::new();
        let hty_cl = cl::pi(cl::sort0(), cl::sort0());
        let hty = w.store(&hty_cl);
        let x = w.store(&cl::sort0());
        let f = w.rows.fvar(2, hty);
        let e = (0..arity).fold(f, |g, _| w.rows.app(g, x));
        let values = w.k(&[1, 0, 0, e, e]);
        w.assume(Bus::NpHN, &values);
        occ(&mut w, e, 3, 1);
        let (head, args) = w.spine(e);
        let hv = f;
        w.get(&[hv], 0);
        let (doms, res) = cl::pi_binders(&hty_cl);
        let (pds, pres) = (w.stores(&doms), w.store(&res));
        w.assume(Bus::NpPiAll, &[hty, 1, pds, pres]);
        occ_none(&mut w, args, 3);
        let key = w.store(&cl::cnst(1, vec![]));
        let (pk, ph, pb) = (
            w.rows.exprs(&[key]),
            w.rows.exprs(&[hv]),
            w.rows.exprs(&[x]),
        );
        let mut p = wp(&mut w, 0, n);
        p[3].1 = pk;
        p[4].1 = ph;
        p[5].1 = pb;
        let row = fields(&[
            &p,
            &hdr(&mut w),
            &[
                ("dep", 2),
                ("kb", 0),
                ("e", e),
                ("w", e),
                ("hh", 0),
                ("head", head),
            ],
            &[
                ("args", args),
                ("i", 2),
                ("ty", hty),
                ("hv", hv),
                ("hidx", 2),
                ("hty", hty),
            ],
            &[("pn", 1), ("pds", pds), ("pres", pres)],
        ]);
        w.row("np-walk-frame-hole", &row);
        w
    };
    build(1, 1).rows.accept(&m);
    build(2, 1).rows.reject(
        &m,
        "has the wrong arity",
        Expect::Air(air_of(&m, "np-walk-frame-hole")),
        "frame hole with an extra argument",
    );
    build(1, 0).rows.reject(
        &m,
        "at fuel 0",
        Expect::Bus(Bus::Range12),
        "frame hole at fuel 0",
    );
}

/// A `WalkAt.cont` control: the rule's `literal` disjunct and stack branch, whether the
/// container's parameter `d` reaches the frame stack, and what to break.
#[derive(Clone, Copy, Default)]
struct Cont {
    /// The identity `let` (`let-*`) rather than the literal head (`app-*`).
    by_let: bool,
    /// The rule's branch: `stack` (`NpFvbAll = 0`) rather than `flat` (`= 1`).
    stack: bool,
    /// `d = fvar 2` (one frame on the stack, `ctx.hiAt 0 = 2 < fvarB d = 3`), else `d = Sort 0`.
    deep: bool,
    /// `act` holds the instantiation's key already.
    act_key: bool,
    /// `act` holds another key.
    act_other: bool,
    /// The container is the member (slot 0) rather than slot 1.
    member: bool,
    /// A hand-stated premise left out.
    skip: Option<Bus>,
    /// The `let`'s body is `bvar 1`.
    body1: bool,
    /// The `let`'s value is headed by another constant.
    v_other: bool,
}

/// The rows of `WalkAt.cont` over the container application `C d`, `nPc = 1`, no index.
fn cont(o: Cont) -> W {
    let mut w = W::new();
    let cc = if o.member { 0 } else { 1 };
    let ty = w.store(&cl::sort0());
    let d = if o.deep {
        w.store(&cl::fvar(2, cl::sort0()))
    } else {
        ty
    };
    let us = w.rows.levels(&[]);
    let head = w.rows.cnst(cc, us);
    let app = w.rows.app(head, d);
    let bz = w.rows.bvar(u64::from(o.body1));
    let v = if o.v_other {
        let other = w.rows.cnst(3, us);
        w.rows.app(other, d)
    } else {
        app
    };
    let e = if o.by_let {
        w.rows.let_(ty, v, bz)
    } else {
        app
    };
    // The stack: one frame when `d` is deep, so `ctx.hiAt prog.length = 3`.
    let nil = w.rows.exprs(&[]);
    let (p_k, p_h, p_b, hi) = if o.deep {
        let (kt, hv, bv) = (w.name(3), w.rows.fvar(2, ty), w.rows.bvar(2));
        let arrays = (
            w.rows.exprs(&[kt]),
            w.rows.exprs(&[hv]),
            w.rows.exprs(&[bv]),
        );
        (arrays.0, arrays.1, arrays.2, 3)
    } else {
        (nil, nil, nil, 2)
    };
    let values = w.k(&[1, 0, 0, e, app]);
    w.assume(Bus::NpHN, &values);
    occ(&mut w, app, hi, 1);
    let (hd, xargs) = w.spine(if o.by_let { v } else { app });
    w.spine(app);
    w.member(cc, &[0]);
    let (args, ds, idx, cs) = (xargs, w.rows.exprs(&[d]), w.rows.exprs(&[]), w.names(&[2]));
    let state = |w: &mut W, bus: Bus, values: Vec<u64>| {
        if o.skip != Some(bus) {
            w.assume(bus, &values);
        }
    };
    let values = w.k(&[cc, 1, cs]);
    state(&mut w, Bus::NpContainerRes, values);
    state(&mut w, Bus::NpDropL, vec![args, 1, idx]);
    occ_none(&mut w, idx, hi);
    state(&mut w, Bus::NpTake, vec![args, 1, ds]);
    state(&mut w, Bus::NpScopeA, vec![ds, hi, 0]);
    state(&mut w, Bus::NpWscA, vec![ds, hi, 0]);
    let values = w.k(&[p_k, hi, 0]);
    state(&mut w, Bus::NpProgScoped, values);
    let values = w.k(&[hi, cc, us, ds, 0, ty]);
    state(&mut w, Bus::NpInstLit, values);
    let keyt = w.apps(head, &[d]);
    let act = if o.act_key {
        w.rows.exprs(&[keyt])
    } else if o.act_other {
        let other = w.name(3);
        w.rows.exprs(&[other])
    } else {
        nil
    };
    if !o.act_key {
        let values = w.k(&[act, keyt, 0]);
        state(&mut w, Bus::NpNotIn, values);
    }
    let g0 = w.name(cc);
    let (g_n, g_t) = (w.rows.exprs(&[g0]), w.rows.exprs(&[ty]));
    w.get(&[g0], 0);
    fvball(&mut w, &[d], 2);
    let frame = if o.stack { [p_k, p_h, p_b] } else { [nil; 3] };
    let values = w.k(&[0, 0, act, frame[0], frame[1], frame[2], us, ds, g_n, g_t]);
    w.assume(Bus::NpWalkFrame, &values);
    let mut row = fields(&[
        &[
            ("h", 1),
            ("n", 1),
            ("act", act),
            ("p_k", p_k),
            ("p_h", p_h),
            ("p_b", p_b),
        ],
        &hdr(&mut w),
        &[("dep", 2), ("kb", 1), ("e", e), ("w", app), ("hh", 0)],
        &[("hd", hd), ("xargs", xargs), ("c", cc), ("us", us)],
        &[
            ("head", head),
            ("args", args),
            ("n_pc", 1),
            ("cs", cs),
            ("n_i", 0),
        ],
        &[
            ("ds", ds),
            ("idx", idx),
            ("cty", ty),
            ("keyt", keyt),
            ("g_n", g_n),
            ("g_t", g_t),
        ],
        &[("g0", g0), ("h_prime", 0), ("m", 0)],
    ]);
    if o.by_let {
        row.extend([("lty", ty), ("v", v), ("bz", bz)]);
    }
    if !o.stack {
        row.push(("nil", nil));
    }
    let rule = match (o.by_let, o.stack) {
        (false, false) => "np-walk-cont-app-flat",
        (false, true) => "np-walk-cont-app-stack",
        (true, false) => "np-walk-cont-let-flat",
        (true, true) => "np-walk-cont-let-stack",
    };
    w.row(rule, &row);
    w
}

#[test]
fn walk_cont() {
    let m = Mutations::new();
    let honest = |by_let, deep| Cont {
        by_let,
        stack: deep,
        deep,
        ..Cont::default()
    };
    for by_let in [false, true] {
        for deep in [false, true] {
            cont(honest(by_let, deep)).rows.accept(&m);
        }
    }
    let air = |rule| Expect::Air(air_of(&m, rule));
    // Rejected: each branch of `nestWalkStack` against the other's `NpFvbAll`.
    cont(Cont {
        stack: true,
        ..honest(false, false)
    })
    .rows
    .reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpFvbAll),
        "cont keeping the stack",
    );
    cont(Cont {
        stack: false,
        ..honest(true, true)
    })
    .rows
    .reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpFvbAll),
        "cont dropping the stack",
    );
    // Rejected: the `let` disjunct inside a frame (`act ≠ []`).
    cont(Cont {
        act_other: true,
        ..honest(true, false)
    })
    .rows
    .reject(
        &m,
        "shape mismatch",
        air("np-walk-cont-let-flat"),
        "cont let in a frame",
    );
    // Rejected: the `let` disjunct with a body that is not `bvar 0`, or a value headed by
    // another constant.
    for (o, label) in [
        (
            Cont {
                body1: true,
                ..honest(true, false)
            },
            "cont let with body bvar 1",
        ),
        (
            Cont {
                v_other: true,
                ..honest(true, false)
            },
            "cont let with another head",
        ),
    ] {
        cont(o)
            .rows
            .reject(&m, "shape mismatch", air("np-walk-cont-let-flat"), label);
    }
    // Rejected (`hact`): the key already in `act`; no `NpNotIn` holds of it.
    cont(Cont {
        act_key: true,
        ..honest(false, false)
    })
    .rows
    .reject(&m, MISSING, Expect::Bus(Bus::NpNotIn), "cont key in act");
    // Rejected (`hnm`): a member as the container.
    cont(Cont {
        member: true,
        ..honest(false, false)
    })
    .rows
    .reject(
        &m,
        "missing structural premise Member(",
        Expect::Bus(Bus::IndMember),
        "cont member as container",
    );
    // Rejected: `hds`, `hdsw`, `hsc` and `hnI` each unstated.
    for (bus, label) in [
        (Bus::NpScopeA, "cont without hds"),
        (Bus::NpWscA, "cont without hdsw"),
        (Bus::NpProgScoped, "cont without hsc"),
        (Bus::NpInstLit, "cont without InstLit"),
    ] {
        cont(Cont {
            skip: Some(bus),
            ..honest(false, true)
        })
        .rows
        .reject(&m, MISSING, Expect::Bus(bus), label);
    }
}

/// Derive `NpFvbAll(xs, d, 0, res)` for the stored terms `xs` and return `res`.
fn fvball(w: &mut W, xs: &[u64], d: u64) -> u64 {
    let xsid = w.rows.exprs(xs);
    let nil = [("xs", xsid), ("d", d), ("j", xs.len() as u64), ("res", 1)];
    w.once("np-walk-fvball-nil", &nil);
    let mut res = 1;
    for (j, &a) in xs.iter().enumerate().rev() {
        w.get(xs, j);
        let below = u64::from(w.rows.expr(a).fvb <= d);
        let step = [
            ("xs", xsid),
            ("d", d),
            ("j", j as u64),
            ("res", below * res),
            ("a", a),
            ("res_prime", res),
        ];
        w.once("np-walk-fvball-cons", &step);
        res *= below;
    }
    res
}

#[test]
fn fvball_rules() {
    let m = Mutations::new();
    let mut w = W::new();
    let xs = [
        cl::sort0(),
        cl::fvar(3, cl::sort0()),
        cl::fvar(1, cl::sort0()),
    ];
    let ids: Vec<_> = xs.iter().map(|x| w.store(x)).collect();
    assert_eq!(fvball(&mut w, &ids, 2), 0);
    assert_eq!(fvball(&mut w, &ids, 4), 1);
    w.rows.accept(&m);
    // Rejected: a `cons` step claiming `true` over a variable above the bound.
    let mut w = W::new();
    let above = w.store(&cl::fvar(3, cl::sort0()));
    fvball(&mut w, &[above], 2);
    w.rows.set("np-walk-fvball-cons", 0, "res", 1);
    w.rows.reject(
        &m,
        "has the wrong value",
        Expect::Air(air_of(&m, "np-walk-fvball-cons")),
        "fvball true above the bound",
    );
    // Rejected: a `cons` step claiming `true` over a tail whose result is `false`.
    let mut w = W::new();
    let ids: Vec<_> = [cl::sort0(), cl::fvar(3, cl::sort0())]
        .iter()
        .map(|x| w.store(x))
        .collect();
    fvball(&mut w, &ids, 2);
    w.rows.set("np-walk-fvball-cons", 1, "res", 1);
    w.rows.reject(
        &m,
        "has the wrong value",
        Expect::Air(air_of(&m, "np-walk-fvball-cons")),
        "fvball true over a false tail",
    );
    // Rejected: `nil` claiming `false`.
    let mut w = W::new();
    let xsid = w.rows.exprs(&[]);
    w.rows.row(
        "np-walk-fvball-nil",
        &[("xs", xsid), ("d", 2), ("j", 0), ("res", 0)],
    );
    w.rows.reject(
        &m,
        "is not true",
        Expect::Air(air_of(&m, "np-walk-fvball-nil")),
        "fvball nil false",
    );
}

/// On 40 generated parameter lists, `NpFvbAll(ds, hiAt 0, 0, ·)` is `1` exactly when
/// con-leche's `nestWalkStack` empties a non-empty stack.
#[test]
fn fvball_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 5;
    let ctx = walk_ctx();
    let hole = pos::NestHole {
        key: pos::NestKey {
            cname: 3,
            lvls: vec![],
            ds: vec![],
        },
        base: 2,
        n_idx: 0,
    };
    let mut kept = 0;
    for _ in 0..40 {
        let ds: Vec<Cl> = (0..pick(&mut seed, 4))
            .map(|_| match pick(&mut seed, 3) {
                0 => cl::sort0(),
                k => cl::app(
                    cl::cnst(1, vec![]),
                    cl::fvar(pick(&mut seed, 2) + k, cl::sort0()),
                ),
            })
            .collect();
        let ids: Vec<_> = ds.iter().map(|x| w.store(x)).collect();
        let stack = pos::nest_walk_stack(&ctx, std::slice::from_ref(&hole), &ds);
        let res = fvball(&mut w, &ids, pos::hi_at(&ctx, 0));
        assert_eq!(res == 1, stack.is_empty(), "{ds:?}");
        kept += u64::from(res == 0);
    }
    assert!(kept > 4 && kept < 36, "{kept} of 40 keep the stack");
    w.rows.accept(&m);
}

/// A `WalkAt.frame` control over `ds = [Sort 0]` at `ctx.hiAt 0 = 2`: the group `grp` (head
/// first, every member typed `Sort 0`) of a container whose recorded block is `all` and whose
/// `nestContainer` parameter count is `nparams`, walked at `fuel`.
fn frame_ctl(grp: &[u64], all: &[u64], nparams: u64, fuel: u64) -> W {
    frame_with(grp, all, nparams, fuel, FrameBreak::None)
}

/// What a rejected `frame` control breaks about `grpHoles` (`NpMap` op 12).
#[derive(Clone, Copy, PartialEq)]
enum FrameBreak {
    None,
    /// Op 12 read and stated at a nonempty level array.
    Levels,
    /// The frame's first hole at another level than `hi`, op 12 stated as `grpHoles`.
    HoleLevel,
    /// The frame's first hole of another type than its member's.
    HoleType,
    /// One hole more than members.
    HoleLength,
    /// The holes and the op-12 fact at `hi + 1` rather than the frame's `hi`.
    Hi,
}

/// [`frame_ctl`] with `broken`.
fn frame_with(grp: &[u64], all: &[u64], nparams: u64, fuel: u64, broken: FrameBreak) -> W {
    let mut w = W::new();
    let (cc, ty) = (grp[0], w.store(&cl::sort0()));
    let us = w.rows.levels(&[]);
    let (nil, ds) = (w.rows.exprs(&[]), w.rows.exprs(&[ty]));
    let names: Vec<_> = grp.iter().map(|&g| w.name(g)).collect();
    let g0 = names[0];
    let g_n = w.rows.exprs(&names);
    let g_t = w.rows.exprs(&vec![ty; grp.len()]);
    w.get(&names, 0);
    w.member(cc, &[0]);
    let (cs0, cs) = (w.names(&[7]), w.names(&[7]));
    let values = w.k(&[cc, nparams, cs0]);
    w.assume(Bus::NpContainerRes, &values);
    let values = w.k(&[2, us, ds, g_n, g_t, 0]);
    w.assume(Bus::NpGrpCheck, &values);
    let all_id = w.names(all);
    let values = w.k(&[0, cc, 0, ty, 1, 0, all_id, cs]);
    w.assume(Bus::NpViewInd, &values);
    // `eraseDupsBy.loop`'s last state, its reverse and the filter, as con-leche computes them.
    let mut bs: Vec<u64> = Vec::new();
    for &a in all {
        if !bs.contains(&a) {
            bs.insert(0, a);
        }
    }
    let bs_ids: Vec<_> = bs.iter().map(|&t| w.name(t)).collect();
    let bs_id = w.rows.exprs(&bs_ids);
    let values = w.k(&[cc, all_id, all.len() as u64, bs_id]);
    w.assume(Bus::NpFrameMates, &values);
    let ed = reverse(&mut w, &bs_ids);
    let mates: Vec<_> = bs.iter().rev().filter(|&&t| t != cc).copied().collect();
    let mate_ids: Vec<_> = mates.iter().map(|&t| w.name(t)).collect();
    let mates_id = w.rows.exprs(&mate_ids);
    w.assume(Bus::NpFilterNe, &[ed, cc, 0, mates_id]);
    let single = w.concat(&[g0], &[]);
    w.concat(&[g0], &mate_ids);
    let values = w.k(&[1, g_n, 0, cs]);
    w.assume(Bus::NpGroupCtors, &values);
    let mut keys = Vec::new();
    for &g in &names {
        keys.push(w.apps(g, &[ty]));
    }
    // `grpHoles 2 grp`, and the frame's holes as `broken` makes them.
    let at = |w: &mut W, hi: u64| -> Vec<u64> {
        (0..grp.len())
            .map(|i| w.rows.fvar(hi + i as u64, ty))
            .collect()
    };
    let truth = at(&mut w, 2);
    let mut holes = if broken == FrameBreak::Hi {
        at(&mut w, 3)
    } else {
        truth.clone()
    };
    match broken {
        FrameBreak::HoleLevel => holes[0] = w.rows.fvar(5, ty),
        FrameBreak::HoleType => {
            let other = w.store(&cl::pi(cl::sort0(), cl::sort0()));
            holes[0] = w.rows.fvar(2, other);
        }
        FrameBreak::HoleLength => holes.push(w.rows.fvar(2 + grp.len() as u64, ty)),
        _ => {}
    }
    let bases = vec![w.rows.bvar(2); grp.len()];
    let (keys_id, holes_id, bases_id) = (
        w.rows.exprs(&keys),
        w.rows.exprs(&holes),
        w.rows.exprs(&bases),
    );
    let n = grp.len() as u64;
    let values = w.k(&[2, us, ds, g_n, g_t, 0, keys_id, holes_id, bases_id]);
    w.assume(Bus::NpGrpNews, &values);
    let lnil = if broken == FrameBreak::Levels {
        let zero = w.rows.zero();
        w.rows.levels(&[zero])
    } else {
        w.rows.levels(&[])
    };
    let (hi_map, map_out) = match broken {
        FrameBreak::Hi => (3, holes_id),
        FrameBreak::None | FrameBreak::Levels => (2, holes_id),
        _ => (2, w.rows.exprs(&truth)),
    };
    w.assume(Bus::NpMap, &[12, hi_map, 0, 0, nil, lnil, g_t, map_out]);
    let act2 = w.concat(&keys, &[]);
    let k2 = w.concat(&[], &keys);
    let h2 = w.concat(&[], &holes);
    let b2 = w.concat(&[], &bases);
    let values = w.k(&[
        0,
        fuel,
        act2,
        k2,
        h2,
        b2,
        2 + n,
        us,
        ds,
        g_n,
        holes_id,
        cs,
        0,
    ]);
    w.assume(Bus::NpWalkCtors, &values);
    let row = fields(&[
        &wp(&mut w, 1, 1),
        &hdr(&mut w),
        &[
            ("us", us),
            ("ds", ds),
            ("g_n", g_n),
            ("g_t", g_t),
            ("g0", g0),
            ("hc", cc),
        ],
        &[
            ("v_arity", 0),
            ("v_ty", ty),
            ("v_nparams", 1),
            ("v_n_idx", 0),
            ("all", all_id),
        ],
        &[("bs", bs_id), ("ed", ed)],
        &[
            ("v_ctors", cs),
            ("cs0", cs0),
            ("nil", nil),
            ("single", single),
            ("mates", mates_id),
        ],
        &[
            ("cs", cs),
            ("keys", keys_id),
            ("holes", holes_id),
            ("bases", bases_id),
        ],
        &[
            ("act_prime", act2),
            ("p_k_prime", k2),
            ("p_h_prime", h2),
            ("p_b_prime", b2),
        ],
        &[("h_prime", 0), ("m", fuel), ("lnil", lnil)],
    ]);
    w.row("np-walk-frame", &row);
    w
}

#[test]
fn walk_frame() {
    let m = Mutations::new();
    frame_ctl(&[1], &[1], 1, 1).rows.accept(&m);
    // A mutual container: the mate `2` once, though the block records it twice.
    frame_ctl(&[1, 2], &[2, 1, 2], 1, 1).rows.accept(&m);
    frame_ctl(&[1], &[1], 1, 2).rows.reject(
        &m,
        "exceeds the fuel",
        Expect::Bus(Bus::Range12),
        "frame above its fuel",
    );
    // Rejected: `grpHoles` (op 12, which reads no level array) at a nonempty level array.
    frame_with(&[1], &[1], 1, 1, FrameBreak::Levels)
        .rows
        .reject(
            &m,
            "shape mismatch",
            Expect::Air(air_of(&m, "np-walk-frame")),
            "frame reading op 12 at a nonempty lnil",
        );
    // Rejected: holes other than `grpHoles hi grp`, the only read that pins them (op 12).
    for (broken, label) in [
        (FrameBreak::HoleLevel, "frame with a hole at another level"),
        (FrameBreak::HoleType, "frame with a hole of another type"),
        (FrameBreak::HoleLength, "frame with a hole too many"),
        (FrameBreak::Hi, "frame with its holes at another hi"),
    ] {
        frame_with(&[1, 2], &[1, 2], 1, 1, broken).rows.reject(
            &m,
            MISSING,
            Expect::Bus(Bus::NpMap),
            label,
        );
    }
    // Rejected (`hhd`): a member as the head.
    frame_ctl(&[0], &[0], 1, 1).rows.reject(
        &m,
        "missing structural premise Member(",
        Expect::Bus(Bus::IndMember),
        "frame headed by a member",
    );
    // Rejected (`hgrp`): a group that is not the head and its mates.
    frame_ctl(&[1, 2], &[1], 1, 1).rows.reject(
        &m,
        "missing structural premise Concat(",
        Expect::Bus(Bus::Concat),
        "frame with a foreign member",
    );
    // Rejected (`hhdC`): a container at another parameter count than `|ds|`.
    frame_ctl(&[1], &[1], 2, 1).rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpContainerRes),
        "frame at another parameter count",
    );
}

#[test]
fn walk_ctors_nil() {
    let m = Mutations::new();
    let build = |left: &[u64]| {
        let mut w = W::new();
        let (us, nil) = (w.rows.levels(&[]), w.rows.exprs(&[]));
        let cs = w.names(left);
        let row = fields(&[
            &wp(&mut w, 0, 0),
            &[
                ("hi", 2),
                ("us", us),
                ("ds", nil),
                ("cnames", nil),
                ("holes", nil),
            ],
            &[("cs", cs), ("from", 0)],
        ]);
        w.row("np-walk-ctors-nil", &row);
        w
    };
    build(&[]).rows.accept(&m);
    build(&[2]).rows.reject(
        &m,
        "has a constructor left",
        Expect::Air(air_of(&m, "np-walk-ctors-nil")),
        "ctors-nil with a constructor",
    );
}

#[test]
fn walk_ctors_cons() {
    let m = Mutations::new();
    // `skip` is a hand-stated premise left out.
    let build = |result_head: Cl, skip: Option<Bus>, f_arity: u64| {
        let mut w = W::new();
        let k = 2;
        let (us, nil) = (w.rows.levels(&[]), w.rows.exprs(&[]));
        let ty = w.store(&cl::sort0());
        let x = w.name(k);
        let cs = w.rows.exprs(&[x]);
        w.get(&[x], 0);
        let values = w.k(&[k, f_arity, ty, 0, 1]);
        w.assume(Bus::NpFCtor, &values);
        w.assume(Bus::NpLInst, &[ty, us, ty]);
        let crest = w.store(&cl::pi(cl::sort0(), cl::sort0()));
        let values = w.k(&[nil, us, nil, nil, ty, crest]);
        w.assume(Bus::NpCrest, &values);
        let sv = w.rows.zero();
        let ssv = w.rows.sort(sv);
        let values = w.k(&[1, 0, 2, crest, ssv]);
        w.assume(Bus::NpInfer, &values);
        let cur = w.store(&cl::app(result_head, cl::sort0()));
        let (ks, nds) = (w.rows.exprs(&[]), w.rows.exprs(&[]));
        let values = w.k(&[nil, nil, nil, 2, us, nil, k, nds, cur, nil, cur]);
        w.assume(Bus::NpCtorNf, &values);
        let values = w.k(&[k, us, nil, cur]);
        w.assume(Bus::NpRow, &values);
        let values = w.k(&[0, 0, nil, nil, nil, nil, 2, 1, 0, crest, ks, nds, cur]);
        w.assume(Bus::NpWalkTele, &values);
        let values = w.k(&[2, ks, nds, cur, 0]);
        if skip != Some(Bus::NpU4) {
            w.assume(Bus::NpU4, &values);
        }
        let (rhead, rargs) = w.spine(cur);
        if skip != Some(Bus::NpOccAny) {
            occ_none(&mut w, rargs, 2);
        }
        let values = w.k(&[0, 0, nil, nil, nil, nil, 2, us, nil, nil, nil, cs, 1]);
        w.assume(Bus::NpWalkCtors, &values);
        let row = fields(&[
            &wp(&mut w, 1, 0),
            &hdr(&mut w),
            &[
                ("hi", 2),
                ("us", us),
                ("ds", nil),
                ("cnames", nil),
                ("holes", nil),
                ("cs", cs),
            ],
            &[
                ("from", 0),
                ("x", x),
                ("k", k),
                ("f_arity", f_arity),
                ("f_ty", ty),
                ("f_np", 0),
            ],
            &[
                ("nf", 1),
                ("ti", ty),
                ("crest", crest),
                ("hinf", 0),
                ("sv", sv),
                ("ssv", ssv),
            ],
            &[
                ("rds", nil),
                ("rty", cur),
                ("ks", ks),
                ("nds", nds),
                ("cur", cur),
            ],
            &[
                ("rhead", rhead),
                ("rargs", rargs),
                ("h1", 0),
                ("m1", 0),
                ("h2", 0),
                ("m2", 0),
            ],
        ]);
        w.row("np-walk-ctors-cons", &row);
        w
    };
    build(cl::fvar(1, cl::sort0()), None, 0).rows.accept(&m);
    // Rejected by the rule itself: a constructor of one universe parameter read at no levels.
    build(cl::fvar(1, cl::sort0()), None, 1).rows.reject(
        &m,
        "fewer levels",
        Expect::Bus(Bus::Range12),
        "ctors-cons at a short level list",
    );
    build(cl::cnst(0, vec![]), None, 0).rows.reject(
        &m,
        "not headed by a variable",
        Expect::Air(air_of(&m, "np-walk-ctors-cons")),
        "ctors-cons with a constant result head",
    );
    // Rejected (`hidx`): no `NpOccAny = 0` over the result's arguments; (U4): no `NpU4`.
    for (bus, label) in [
        (Bus::NpOccAny, "ctors-cons with a result index occurrence"),
        (Bus::NpU4, "ctors-cons failing U4"),
    ] {
        build(cl::fvar(1, cl::sort0()), Some(bus), 0).rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            label,
        );
    }
}

#[test]
fn walk_tele_nil() {
    let m = Mutations::new();
    let build = |n_f: u64| {
        let mut w = W::new();
        let (nil, cur) = (w.rows.exprs(&[]), w.store(&cl::sort0()));
        let row = fields(&[
            &wp(&mut w, 0, 0),
            &[
                ("base", 2),
                ("n_f", n_f),
                ("j", 0),
                ("cur", cur),
                ("ks", nil),
                ("nds", nil),
            ],
        ]);
        w.row("np-walk-tele-nil", &row);
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-tele-nil")),
        "tele-nil with a field",
    );
}

#[test]
fn walk_tele_cons() {
    let m = Mutations::new();
    let build = |h1: u64| {
        let mut w = W::new();
        let nil = w.rows.exprs(&[]);
        let a = w.store(&cl::sort0());
        let body = cl::bvar(0);
        let b = w.store(&body);
        let cur = w.rows.pi(a, b);
        let values = w.k(&[h1, 0, nil, nil, nil, nil, 2, 0, a, 0, a]);
        w.assume(Bus::NpWalkField, &values);
        let fv_cl = cl::fvar(2, cl::sort0());
        let fv = w.store(&fv_cl);
        let b2 = w.store(&cl::instantiate1(&body, &fv_cl, 0));
        w.assume(Bus::NpInst1, &[b, fv, 0, b2]);
        let values = w.k(&[0, 0, nil, nil, nil, nil, 2, 0, 1, b2, nil, nil, b2]);
        w.assume(Bus::NpWalkTele, &values);
        let kc = w.rows.bvar(0);
        let (sk, sn) = (w.rows.exprs(&[kc]), w.rows.exprs(&[a]));
        let ks = w.concat(&[kc], &[]);
        let nds = w.concat(&[a], &[]);
        let row = fields(&[
            &wp(&mut w, 1, 0),
            &[
                ("base", 2),
                ("n_rest", 0),
                ("j", 0),
                ("cur", cur),
                ("a", a),
                ("b", b),
            ],
            &[
                ("code", 0),
                ("nd", a),
                ("h1", h1),
                ("m1", 0),
                ("fv", fv),
                ("b_prime", b2),
            ],
            &[
                ("h3", 0),
                ("m3", 0),
                ("ks_rest", nil),
                ("nds_rest", nil),
                ("res", b2),
            ],
            &[
                ("kc", kc),
                ("nil", nil),
                ("sk", sk),
                ("sn", sn),
                ("ks", ks),
                ("nds", nds),
            ],
        ]);
        w.row("np-walk-tele-cons", &row);
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        "height not below",
        Expect::Bus(Bus::Range12),
        "tele-cons premise at the same height",
    );
}

// `NpNotIn`, `NpProgScoped`.

/// Derive `NpNotIn(K, act, key, 0)`, stating `NpNeq(key, x)` (`occur`) for every entry that
/// differs; `false` when the key is an entry (no derivation).
fn notin(w: &mut W, act: &[u64], key: u64) -> bool {
    if act.contains(&key) {
        return false;
    }
    let aid = w.rows.exprs(act);
    w.row(
        "np-walk-notin-nil",
        &[("act", aid), ("key", key), ("j", act.len() as u64)],
    );
    for (j, &x) in act.iter().enumerate().rev() {
        w.get(act, j);
        w.assume(Bus::NpNeq, &[key, x]);
        w.row(
            "np-walk-notin-cons",
            &[("act", aid), ("key", key), ("j", j as u64), ("x", x)],
        );
    }
    true
}

#[test]
fn notin_nil_and_snoc() {
    let m = Mutations::new();
    let mut w = W::new();
    let (a, b, key) = (w.name(1), w.name(2), w.name(3));
    assert!(notin(&mut w, &[a, b], key));
    w.rows.accept(&m);
    // Rejected: `nil` before the last entry.
    let mut w = W::new();
    let (a, key) = (w.name(1), w.name(3));
    let aid = w.rows.exprs(&[a]);
    w.row("np-walk-notin-nil", &[("act", aid), ("key", key), ("j", 0)]);
    w.rows.reject(
        &m,
        "has an entry left",
        Expect::Air(air_of(&m, "np-walk-notin-nil")),
        "notin-nil early",
    );
    // Rejected: the key is the entry, so no disequality is stated.
    let mut w = W::new();
    let key = w.name(3);
    let aid = w.rows.exprs(&[key]);
    w.row("np-walk-notin-nil", &[("act", aid), ("key", key), ("j", 1)]);
    w.get(&[key], 0);
    w.row(
        "np-walk-notin-cons",
        &[("act", aid), ("key", key), ("j", 0), ("x", key)],
    );
    w.rows.reject(
        &m,
        &format!("{MISSING}NpNeq"),
        Expect::Bus(Bus::NpNeq),
        "notin-snoc at the key",
    );
}

/// On 24 generated key lists, the rows derive `key ∉ act` exactly when con-leche's key list
/// does not contain the key.
#[test]
fn notin_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 5;
    for case in 0..24 {
        w.first = case + 1;
        let mk = |seed: &mut u64| pos::NestKey {
            cname: pick(seed, 3),
            lvls: vec![],
            ds: vec![cl::bvar(pick(seed, 2))],
        };
        let act: Vec<_> = (0..pick(&mut seed, 4)).map(|_| mk(&mut seed)).collect();
        let key = mk(&mut seed);
        let term = |w: &mut W, k: &pos::NestKey| {
            let head = w.name(k.cname);
            let ds: Vec<_> = k.ds.iter().map(|d| w.store(d)).collect();
            w.apps(head, &ds)
        };
        let ids: Vec<_> = act.iter().map(|k| term(&mut w, k)).collect();
        let kid = term(&mut w, &key);
        assert_eq!(notin(&mut w, &ids, kid), !act.contains(&key), "case {case}");
    }
    w.rows.accept(&m);
}

/// Derive `NpProgScoped(K, pK, d, 0)` for the key terms `pK`, stating `NpWscA(args, d, 0)`
/// (`occur`) for every key whose parameters are `WScoped d`; `false` when one is not.
fn progscoped(w: &mut W, keys: &[pos::NestKey], d: u64) -> bool {
    if !keys
        .iter()
        .all(|k| k.ds.iter().all(|x| cl::wscoped_b(d, x)))
    {
        return false;
    }
    let mut terms = Vec::new();
    for k in keys {
        let head = w.name(k.cname);
        let ds: Vec<_> = k.ds.iter().map(|x| w.store(x)).collect();
        terms.push(w.apps(head, &ds));
    }
    let pk = w.rows.exprs(&terms);
    let end = [("p_k", pk), ("d", d), ("j", keys.len() as u64)];
    w.row("np-walk-progscoped-nil", &end);
    for (j, k) in keys.iter().enumerate().rev() {
        let kt = w.get(&terms, j);
        let (head, args) = w.spine(kt);
        let ds: Vec<_> = k.ds.iter().map(|x| w.store(x)).collect();
        assert_eq!(args, w.rows.exprs(&ds));
        w.assume(Bus::NpWscA, &[args, d, 0]);
        let fields = [
            ("p_k", pk),
            ("d", d),
            ("j", j as u64),
            ("kt", kt),
            ("head", head),
            ("args", args),
        ];
        w.row("np-walk-progscoped-cons", &fields);
    }
    true
}

#[test]
fn progscoped_nil_and_snoc() {
    let m = Mutations::new();
    let mut w = W::new();
    let key = |c, d| pos::NestKey {
        cname: c,
        lvls: vec![],
        ds: vec![cl::fvar(d, cl::sort0())],
    };
    assert!(progscoped(&mut w, &[key(1, 0), key(2, 1)], 2));
    w.rows.accept(&m);
    // Rejected: `nil` before the last key.
    let mut w = W::new();
    let pk = w.names(&[1]);
    w.row("np-walk-progscoped-nil", &[("p_k", pk), ("d", 2), ("j", 0)]);
    w.rows.reject(
        &m,
        "has an entry left",
        Expect::Air(air_of(&m, "np-walk-progscoped-nil")),
        "progscoped-nil early",
    );
    // Rejected: a key whose parameter is not scoped has no `NpWscA`.
    let mut w = W::new();
    assert!(progscoped(&mut w, &[key(1, 3)], 4));
    w.rows.set("np-walk-progscoped-cons", 0, "d", 2);
    w.rows.set("np-walk-progscoped-nil", 0, "d", 2);
    w.rows.reject(
        &m,
        &format!("{MISSING}NpWscA"),
        Expect::Bus(Bus::NpWscA),
        "progscoped-snoc out of scope",
    );
}

/// On 24 generated frame stacks, the rows derive `ProgScoped ctx prog` exactly when con-leche's
/// `ProgScoped` holds (read at `ctx.hiAt prog.length`).
#[test]
fn progscoped_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 3;
    let ctx = NestCtx {
        names: vec![0],
        lps: vec![],
        n_p: 1,
        n_idxs: vec![0],
        params: vec![],
        sort: ClLevel::Zero,
        find: Rc::new(|_| None),
        formers: vec![],
    };
    for case in 0..24 {
        w.first = case + 1;
        let prog: Vec<_> = (0..pick(&mut seed, 3))
            .map(|_| pos::NestHole {
                key: pos::NestKey {
                    cname: 1 + pick(&mut seed, 2),
                    lvls: vec![],
                    ds: vec![cl::fvar(pick(&mut seed, 5), cl::sort0())],
                },
                base: 2,
                n_idx: 0,
            })
            .collect();
        let d = pos::hi_at(&ctx, prog.len() as u64);
        let keys: Vec<_> = prog.iter().rev().map(|h| h.key.clone()).collect();
        assert_eq!(
            progscoped(&mut w, &keys, d),
            pos::prog_scoped(&ctx, &prog),
            "case {case}"
        );
    }
    w.rows.accept(&m);
}

// `NpGrpCheck`, `NpGrpNews`.

/// A group `[(c, ty)]` at the key `(us = [], ds)` and `hiP`: its stored `gN`, `gT` and the
/// group fields of a row.
fn group(w: &mut W, grp: &[(u64, Cl)], ds: &[Cl], hi_p: u64) -> Vec<(&'static str, u64)> {
    let names: Vec<_> = grp.iter().map(|(c, _)| *c).collect();
    let types: Vec<_> = grp.iter().map(|(_, t)| t.clone()).collect();
    let (g_n, g_t, ds, us) = (
        w.names(&names),
        w.stores(&types),
        w.stores(ds),
        w.rows.levels(&[]),
    );
    vec![
        ("hi_p", hi_p),
        ("us", us),
        ("ds", ds),
        ("g_n", g_n),
        ("g_t", g_t),
    ]
}

/// Derive `NpGrpCheck(…, 0)` for the group `grp` of a container whose recorded block
/// (`NpViewInd.all`) is `all`, stating `NpInstLit`, `NpKeyAt`, `NpDropL` and the view record by
/// hand.
fn grpcheck(w: &mut W, grp: &[(u64, Cl)], all: &[u64], ds: &[Cl], hi_p: u64) {
    let slots: Vec<_> = grp.iter().map(|(c, _)| *c).collect();
    for (j, c) in slots.iter().enumerate() {
        assert!(!slots[j + 1..].contains(c), "the group has a duplicate");
        assert!(j == 0 || all.contains(c), "a mate is outside the block");
    }
    grpcheck_rows(w, grp, all, ds, hi_p, 1);
}

/// The `NpGrpCheck` rows of `grp`, the members below `tail_from` through `step-head`, whether
/// or not the group passes.
fn grpcheck_rows(
    w: &mut W,
    grp: &[(u64, Cl)],
    all: &[u64],
    ds: &[Cl],
    hi_p: u64,
    tail_from: usize,
) {
    let g = group(w, grp, ds, hi_p);
    let slots: Vec<_> = grp.iter().map(|(c, _)| *c).collect();
    let names: Vec<_> = slots.iter().map(|&c| w.name(c)).collect();
    let types: Vec<_> = grp.iter().map(|(_, t)| w.store(t)).collect();
    w.row(
        "np-walk-grpcheck-nil",
        &[&g[..], &[("j", grp.len() as u64)]].concat(),
    );
    let ty = w.store(&cl::sort0());
    let (all_id, ctors) = (w.names(all), w.rows.exprs(&[]));
    for (j, (cj, _)) in grp.iter().enumerate().rev() {
        let (gj, tj) = (w.get(&names, j), w.get(&types, j));
        let values = w.k(&[hi_p, *cj, g[1].1, g[2].1, 0, tj]);
        w.assume(Bus::NpInstLit, &values);
        let values = w.k(&[hi_p, *cj, g[1].1, g[2].1]);
        w.assume(Bus::NpKeyAt, &values);
        let tl = w.names(&slots[j + 1..]);
        w.assume(Bus::NpDropL, &[g[3].1, j as u64 + 1, tl]);
        w.member(*cj, &slots[j + 1..]);
        let step = [
            ("j", j as u64),
            ("gj", gj),
            ("cj", *cj),
            ("tj", tj),
            ("n_i", 0),
            ("tl", tl),
        ];
        if j < tail_from {
            w.row("np-walk-grpcheck-step-head", &[&g[..], &step].concat());
        } else {
            let head = w.get(&names, 0);
            let values = w.k(&[0, slots[0], 0, ty, 0, 0, all_id, ctors]);
            w.assume(Bus::NpViewInd, &values);
            w.member(*cj, all);
            let view = [
                ("g0", head),
                ("hc", slots[0]),
                ("v_arity", 0),
                ("v_ty", ty),
                ("v_nparams", 0),
                ("v_n_idx", 0),
                ("all", all_id),
                ("v_ctors", ctors),
            ];
            let row = [&g[..], &step, &view].concat();
            w.row("np-walk-grpcheck-step-tail", &row);
        }
    }
}

#[test]
fn grpcheck_nil_and_step() {
    let m = Mutations::new();
    let mut w = W::new();
    let grp = [
        (1, cl::sort0()),
        (2, cl::pi(cl::sort0(), cl::sort0())),
        (3, cl::sort0()),
    ];
    grpcheck(&mut w, &grp, &[2, 1, 3], &[cl::bvar(0)], 2);
    w.rows.accept(&m);
    // Rejected: `nil` before the last member.
    let mut w = W::new();
    grpcheck(&mut w, &grp, &[2, 1, 3], &[cl::bvar(0)], 2);
    w.rows.set("np-walk-grpcheck-nil", 0, "j", 2);
    w.rows.remove("np-walk-grpcheck-step-tail", 0);
    w.rows.reject(
        &m,
        "has a member left",
        Expect::Air(air_of(&m, "np-walk-grpcheck-nil")),
        "grpcheck-nil early",
    );
    // Rejected (`hnd`): a group name repeated. Member 0's `drop 1` holds it: the head step reads
    // `IndMember = 0` where the derivation gives 1.
    let dup = [(1, cl::sort0()), (2, cl::sort0()), (1, cl::sort0())];
    let mut w = W::new();
    grpcheck_rows(&mut w, &dup, &[1, 2], &[cl::bvar(0)], 2, 1);
    w.rows.reject(
        &m,
        "missing structural premise Member(",
        Expect::Bus(Bus::IndMember),
        "grpcheck duplicated name",
    );
    // Rejected (`hblk`): a mate outside the container's recorded block.
    let mut w = W::new();
    grpcheck_rows(&mut w, &grp, &[1, 2], &[cl::bvar(0)], 2, 1);
    w.rows.reject(
        &m,
        "missing structural premise Member(",
        Expect::Bus(Bus::IndMember),
        "grpcheck mate outside the block",
    );
    // Rejected: the head row at a tail member (`j = 0`), which would skip `hblk`.
    let mut w = W::new();
    grpcheck_rows(&mut w, &grp, &[1, 2], &[cl::bvar(0)], 2, 3);
    w.rows.reject(
        &m,
        "is not at the head",
        Expect::Air(air_of(&m, "np-walk-grpcheck-step-head")),
        "grpcheck head row at a tail member",
    );
    // Rejected: the tail row at the head (`j ≥ 1`).
    let mut w = W::new();
    grpcheck_rows(&mut w, &grp, &[2, 1, 3], &[cl::bvar(0)], 2, 0);
    w.rows.reject(
        &m,
        "is at the head",
        Expect::Bus(Bus::Range12),
        "grpcheck tail row at the head",
    );
}

/// Derive `NpGrpNews(…, 0, keys, holes, bases)`, with `holes` con-leche's `grpHoles` (the
/// reader's `NpMap` op 12, carried), and return the three arrays.
fn grpnews(w: &mut W, grp: &[(u64, Cl)], ds: &[Cl], hi_p: u64) -> [u64; 3] {
    let g = group(w, grp, ds, hi_p);
    let names: Vec<_> = grp.iter().map(|(c, _)| w.name(*c)).collect();
    let ds: Vec<_> = ds.iter().map(|d| w.store(d)).collect();
    let holes = w.stores(&pos::grp_holes(hi_p, grp));
    let nil = w.rows.exprs(&[]);
    let n = grp.len();
    w.row(
        "np-walk-grpnews-nil",
        &[
            &g[..],
            &[
                ("j", n as u64),
                ("keys", nil),
                ("holes", holes),
                ("bases", nil),
            ],
        ]
        .concat(),
    );
    let (mut keys, mut bases): (Vec<u64>, Vec<u64>) = (vec![], vec![]);
    for (j, (cj, _)) in grp.iter().enumerate().rev() {
        let gj = w.get(&names, j);
        let us = w.rows.levels(&[]);
        let cu = w.rows.cnst(*cj, us);
        let kt = w.apps(cu, &ds);
        let base = w.rows.bvar(hi_p);
        let (k2, b2) = (w.rows.exprs(&keys), w.rows.exprs(&bases));
        let k1 = w.concat(&[kt], &keys);
        let b1 = w.concat(&[base], &bases);
        let (sk, sb) = (w.rows.exprs(&[kt]), w.rows.exprs(&[base]));
        keys.insert(0, kt);
        bases.insert(0, base);
        let step = [
            ("j", j as u64),
            ("keys", k1),
            ("holes", holes),
            ("bases", b1),
            ("gj", gj),
            ("cj", *cj),
            ("cu", cu),
            ("kt", kt),
            ("base", base),
            ("nil", nil),
            ("sk", sk),
            ("sb", sb),
            ("keys_prime", k2),
            ("bases_prime", b2),
        ];
        w.row("np-walk-grpnews-cons", &[&g[..], &step].concat());
    }
    [w.rows.exprs(&keys), holes, w.rows.exprs(&bases)]
}

#[test]
fn grpnews_nil_and_cons() {
    let m = Mutations::new();
    let mut w = W::new();
    let grp = [(1, cl::sort0()), (2, cl::pi(cl::sort0(), cl::sort0()))];
    grpnews(&mut w, &grp, &[cl::bvar(0)], 2);
    w.rows.accept(&m);
    // Rejected: a base that is not `hiP`.
    let mut w = W::new();
    grpnews(&mut w, &grp, &[cl::bvar(0)], 2);
    let wrong = w.rows.bvar(3);
    w.rows.set("np-walk-grpnews-cons", 1, "base", wrong);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-grpnews-cons")),
        "grpnews with another base",
    );
    // Rejected: `nil` with a member left.
    let mut w = W::new();
    let g = group(&mut w, &grp, &[cl::bvar(0)], 2);
    let (nil, holes) = (w.rows.exprs(&[]), w.stores(&pos::grp_holes(2, &grp)));
    let end = [("j", 1), ("keys", nil), ("holes", holes), ("bases", nil)];
    w.row("np-walk-grpnews-nil", &[&g[..], &end].concat());
    w.rows.reject(
        &m,
        "has a member left",
        Expect::Air(air_of(&m, "np-walk-grpnews-nil")),
        "grpnews-nil early",
    );
}

/// On 24 generated groups, the arrays `NpGrpNews` derives are con-leche's `grpKeys` (as key
/// terms), `grpHoles` and the bases of `grpNews` (whose `nIdx` is the holes' binder count).
#[test]
fn grpnews_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 9;
    for case in 0..24 {
        w.first = case + 1;
        let grp: Vec<(u64, Cl)> = (0..pick(&mut seed, 4))
            .map(|_| (1 + pick(&mut seed, 3), pis(pick(&mut seed, 3), cl::sort0())))
            .collect();
        let ds: Vec<Cl> = (0..pick(&mut seed, 3))
            .map(|i| cl::fvar(i, cl::sort0()))
            .collect();
        let hi = 2 + pick(&mut seed, 2);
        let [keys, holes, bases] = grpnews(&mut w, &grp, &ds, hi);
        let terms: Vec<Cl> = pos::grp_keys(&[], &ds, &grp)
            .iter()
            .map(|k| cl::mk_app_n(cl::cnst(k.cname, k.lvls.clone()), &k.ds))
            .collect();
        let news = pos::grp_news(&[], &ds, hi, &grp);
        let expected_bases: Vec<Cl> = news.iter().map(|h| cl::bvar(h.base)).collect();
        assert_eq!(keys, w.stores(&terms), "case {case} keys");
        assert_eq!(
            holes,
            w.stores(&pos::grp_holes(hi, &grp)),
            "case {case} holes"
        );
        assert_eq!(bases, w.stores(&expected_bases), "case {case} bases");
        for (hole, new) in pos::grp_holes(hi, &grp).iter().zip(&news) {
            let Cl::FVar(_, ty) = hole else {
                unreachable!()
            };
            assert_eq!(cl::pi_binders(ty).0.len() as u64, new.n_idx);
        }
    }
    w.rows.accept(&m);
}

// `NpU4`.

/// Derive `NpU4(K, hi, ks, nds, cur, 0)` for the kind codes `ks` when U4 holds, stating
/// `NpCloseT`, `NpStrip`, `NpPiAll` and `NpBOcc` (`shift`, `tele`, `occur`); `false` when U4 fails.
fn u4(w: &mut W, codes: &[u64], nds: &[Cl], hi: u64, cur: &Cl) -> bool {
    let ct = cl::close_telescope(nds, hi, cur);
    let used = |i: u64| cl::struct_used_later(&ct, 0, i);
    if (0..codes.len() as u64).any(|i| codes[i as usize] != 0 && used(i)) {
        return false;
    }
    let kcs: Vec<_> = codes.iter().map(|&code| w.rows.bvar(code)).collect();
    let (ks, ndsid, curid, ctid) = (
        w.rows.exprs(&kcs),
        w.stores(nds),
        w.store(cur),
        w.store(&ct),
    );
    let base = [("hi", hi), ("ks", ks), ("nds", ndsid), ("cur", curid)];
    w.row(
        "np-walk-u4-nil",
        &[&base[..], &[("i", codes.len() as u64)]].concat(),
    );
    for (i, &code) in codes.iter().enumerate() {
        let kc = w.get(&kcs, i);
        let at = [("i", i as u64), ("kc", kc)];
        if code == 0 {
            w.row("np-walk-u4-ord", &[&base[..], &at].concat());
            continue;
        }
        w.assume(Bus::NpCloseT, &[ndsid, 0, hi, curid, ctid]);
        let rec = [("code", code), ("ct", ctid)];
        match cl::strip_pis(i as u64 + 1, &ct) {
            Some((doms, body)) => {
                let (sds, sbody) = (w.stores(&doms), w.store(&body));
                w.assume(Bus::NpStrip, &[ctid, i as u64 + 1, sds, sbody]);
                w.assume(Bus::NpBOcc, &[sbody, 0, 0]);
                let fields = [&base[..], &at, &rec, &[("sds", sds), ("sbody", sbody)]].concat();
                w.row("np-walk-u4-rec", &fields);
            }
            None => {
                let (doms, res) = cl::pi_binders(&ct);
                let (pds, pres) = (w.stores(&doms), w.store(&res));
                let pn = doms.len() as u64;
                w.assume(Bus::NpPiAll, &[ctid, pn, pds, pres]);
                let fields = [
                    &base[..],
                    &at,
                    &rec,
                    &[("pn", pn), ("pds", pds), ("pres", pres)],
                ]
                .concat();
                w.row("np-walk-u4-rec-short", &fields);
            }
        }
    }
    true
}

#[test]
fn u4_rules() {
    let m = Mutations::new();
    let mut w = W::new();
    let sort = cl::sort0();
    // Field 0 recursive and unused later, field 1 ordinary, field 2 beyond the telescope.
    assert!(u4(
        &mut w,
        &[1, 0, 1],
        &[sort.clone(), sort.clone()],
        2,
        &sort
    ));
    w.rows.accept(&m);
    // Rejected: `ord` at a recursive field.
    let mut w = W::new();
    assert!(u4(&mut w, &[0], std::slice::from_ref(&sort), 2, &sort));
    let kc = w.rows.bvar(1);
    let ks = w.rows.exprs(&[kc]);
    w.get(&[kc], 0);
    for rule in ["np-walk-u4-nil", "np-walk-u4-ord"] {
        w.rows.set(rule, 0, "ks", ks);
    }
    w.rows.set("np-walk-u4-ord", 0, "kc", kc);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-u4-ord")),
        "u4-ord at a recursive field",
    );
    // Rejected: `rec-short` with enough binders.
    let mut w = W::new();
    assert!(u4(&mut w, &[0, 0], &[sort.clone(), sort.clone()], 2, &sort));
    let ct = cl::close_telescope(&[sort.clone(), sort.clone()], 2, &sort);
    let (doms, res) = cl::pi_binders(&ct);
    let (ctid, pds, pres) = (w.store(&ct), w.stores(&doms), w.store(&res));
    let (nds, cur) = (w.stores(&[sort.clone(), sort.clone()]), w.store(&sort));
    w.assume(Bus::NpCloseT, &[nds, 0, 2, cur, ctid]);
    w.assume(Bus::NpPiAll, &[ctid, 2, pds, pres]);
    let kc = w.rows.bvar(1);
    let kz = w.rows.bvar(0);
    let ks = w.rows.exprs(&[kz, kc]);
    w.get(&[kz, kc], 1);
    w.get(&[kz, kc], 0);
    for (rule, nth) in [
        ("np-walk-u4-nil", 0),
        ("np-walk-u4-ord", 0),
        ("np-walk-u4-ord", 1),
    ] {
        w.rows.set(rule, nth, "ks", ks);
    }
    w.rows.remove("np-walk-u4-ord", 1);
    let fields = [
        ("hi", 2),
        ("ks", ks),
        ("nds", nds),
        ("cur", cur),
        ("i", 1),
        ("kc", kc),
        ("code", 1),
        ("ct", ctid),
        ("pn", 2),
        ("pds", pds),
        ("pres", pres),
    ];
    w.row("np-walk-u4-rec-short", &fields);
    w.rows.reject(
        &m,
        "has enough binders",
        Expect::Bus(Bus::Range12),
        "u4-rec-short with enough binders",
    );
}

/// On 32 generated telescopes, the rows derive U4 exactly when con-leche's
/// `(List.range nF).any …` is false.
#[test]
fn u4_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 21;
    let mut derived = 0;
    for case in 0..32 {
        w.first = case + 1;
        let n = pick(&mut seed, 3);
        let nds: Vec<Cl> = (0..n)
            .map(|_| match pick(&mut seed, 3) {
                0 => cl::fvar(2, cl::sort0()),
                1 => cl::fvar(3, cl::sort0()),
                _ => cl::sort0(),
            })
            .collect();
        let codes: Vec<u64> = (0..n + pick(&mut seed, 2))
            .map(|_| [0, 1, 9][pick(&mut seed, 3) as usize])
            .collect();
        let cur = if pick(&mut seed, 2) == 0 {
            cl::fvar(2, cl::sort0())
        } else {
            cl::sort0()
        };
        let ct = cl::close_telescope(&nds, 2, &cur);
        let fails = (0..codes.len() as u64)
            .any(|i| codes[i as usize] != 0 && cl::struct_used_later(&ct, 0, i));
        let holds = u4(&mut w, &codes, &nds, 2, &cur);
        assert_eq!(holds, !fails, "case {case}");
        derived += u64::from(holds);
    }
    assert!(derived > 4 && derived < 28, "{derived} of 32 hold");
    reaches(&w, "np-walk-u4-", 4);
    w.rows.accept(&m);
}

// `NpSite`, `NpSites`.

/// `NpViewInd(K, 0, c, …)` of an inductive without constructors, and the row fields naming it.
fn view_fields(w: &mut W, c: u64) -> Vec<(&'static str, u64)> {
    let (ty, ctors) = view_ind(w, c, 0, &[]);
    let all = w.rows.exprs(&[]);
    vec![
        ("arity", 0),
        ("ty", ty),
        ("nparams", 0),
        ("n_idx", 0),
        ("all", all),
        ("ctors", ctors),
    ]
}

/// A `site` row on `e` at fuel 1, depth 2, with `occ e = bit` stated.
fn site_row(w: &mut W, rule: &str, e: u64, bit: u64, extra: &[(&'static str, u64)]) {
    occ(w, e, 2, bit);
    let row = fields(&[&hdr(w), &[("fuel", 1), ("depth", 2), ("e", e)], extra]);
    w.row(rule, &row);
}

#[test]
fn site_none() {
    let m = Mutations::new();
    let build = |fuel: u64| {
        let mut w = W::new();
        let e = w.store(&cl::sort0());
        site_row(&mut w, "np-walk-site-none", e, 0, &[]);
        w.rows.set("np-walk-site-none", 0, "fuel", fuel);
        w
    };
    build(1).rows.accept(&m);
    build(0)
        .rows
        .reject(&m, "at fuel 0", Expect::Bus(Bus::Range12), "site at fuel 0");
}

#[test]
fn site_pi() {
    let m = Mutations::new();
    let build = |dom_occ: u64| {
        let mut w = W::new();
        let body_cl = cl::app(cl::cnst(0, vec![]), cl::bvar(0));
        let (dom, body) = (w.store(&cl::sort0()), w.store(&body_cl));
        let e = w.rows.pi(dom, body);
        let fv_cl = cl::fvar(2, cl::sort0());
        let fv = w.store(&fv_cl);
        let b2 = w.store(&cl::instantiate1(&body_cl, &fv_cl, 0));
        occ(&mut w, dom, 2, dom_occ);
        w.assume(Bus::NpInst1, &[body, fv, 0, b2]);
        let values = w.k(&[2, 3, b2]);
        w.assume(Bus::NpSite, &values);
        let extra = [("dom", dom), ("body", body), ("fv", fv), ("b_prime", b2)];
        site_row(&mut w, "np-walk-site-pi", e, 1, &extra);
        w.rows.set("np-walk-site-pi", 0, "fuel", 3);
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        &format!("{MISSING}NpOcc"),
        Expect::Bus(Bus::NpOcc),
        "site-pi with an occurrence in the domain",
    );
}

#[test]
fn site_let() {
    let m = Mutations::new();
    let build = |index: u64| {
        let mut w = W::new();
        let s0 = w.store(&cl::sort0());
        let us = w.rows.levels(&[]);
        let head = w.rows.cnst(1, us);
        let v = w.rows.app(head, s0);
        let bz = w.rows.bvar(index);
        let e = w.rows.let_(s0, v, bz);
        let (hd, xargs) = w.spine(v);
        let view = view_fields(&mut w, 1);
        let extra = fields(&[
            &[
                ("lty", s0),
                ("v", v),
                ("bz", bz),
                ("hd", hd),
                ("xargs", xargs),
            ],
            &[("cn", 1), ("clv", us)],
            &view,
        ]);
        site_row(&mut w, "np-walk-site-let", e, 1, &extra);
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-site-let")),
        "site-let whose body is not its variable",
    );
}

#[test]
fn site_fvar() {
    let m = Mutations::new();
    let build = |head: Cl| {
        let mut w = W::new();
        let e = w.store(&cl::app(head, cl::sort0()));
        let (hd, xargs) = w.spine(e);
        let s0 = w.store(&cl::sort0());
        let extra = [
            ("bz", e),
            ("hd", hd),
            ("xargs", xargs),
            ("hi", 1),
            ("hty", s0),
        ];
        site_row(&mut w, "np-walk-site-fvar", e, 1, &extra);
        w
    };
    build(cl::fvar(1, cl::sort0())).rows.accept(&m);
    build(cl::cnst(1, vec![])).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-site-fvar")),
        "site-fvar at a constant head",
    );
}

#[test]
fn site_ind() {
    let m = Mutations::new();
    let build = |stated: bool| {
        let mut w = W::new();
        let e = w.store(&cl::app(cl::cnst(1, vec![]), cl::sort0()));
        let (hd, xargs) = w.spine(e);
        let us = w.rows.levels(&[]);
        let view = if stated {
            view_fields(&mut w, 1)
        } else {
            let (s0, nil) = (w.store(&cl::sort0()), w.rows.exprs(&[]));
            vec![
                ("arity", 0),
                ("ty", s0),
                ("nparams", 0),
                ("n_idx", 0),
                ("all", nil),
                ("ctors", nil),
            ]
        };
        let extra = fields(&[
            &[
                ("bz", e),
                ("hd", hd),
                ("xargs", xargs),
                ("cn", 1),
                ("clv", us),
            ],
            &view,
        ]);
        site_row(&mut w, "np-walk-site-ind", e, 1, &extra);
        w
    };
    build(true).rows.accept(&m);
    build(false).rows.reject(
        &m,
        &format!("{MISSING}NpViewInd"),
        Expect::Bus(Bus::NpViewInd),
        "site-ind at no inductive",
    );
}

/// Derive `NpSites(K, fvs, fuel, 0)` for the fields `fvs` opened at `ctx.hiAt 0 = 2`, stating
/// each field's `NpSite`; returns `fvs`.
fn sites(w: &mut W, tys: &[Cl], fuel: u64) -> u64 {
    let ids: Vec<_> = tys
        .iter()
        .enumerate()
        .map(|(i, t)| w.store(&cl::fvar(2 + i as u64, t.clone())))
        .collect();
    let fvs = w.rows.exprs(&ids);
    let nil = [("fvs", fvs), ("fuel", fuel), ("i", tys.len() as u64)];
    w.row("np-walk-sites-nil", &nil);
    for (i, t) in tys.iter().enumerate().rev() {
        let fv = w.get(&ids, i);
        let fty = w.store(t);
        let values = w.k(&[fuel, 2 + i as u64, fty]);
        w.assume(Bus::NpSite, &values);
        let step = [
            ("fvs", fvs),
            ("fuel", fuel),
            ("i", i as u64),
            ("fv", fv),
            ("fty", fty),
        ];
        let row = fields(&[&hdr(w), &step]);
        w.row("np-walk-sites-step", &row);
    }
    fvs
}

#[test]
fn sites_nil_and_step() {
    let m = Mutations::new();
    let tys = [
        cl::sort0(),
        cl::app(cl::cnst(0, vec![]), cl::fvar(1, cl::sort0())),
    ];
    let mut w = W::new();
    sites(&mut w, &tys, 3);
    w.rows.accept(&m);
    // Rejected: `nil` before the last field.
    let mut w = W::new();
    sites(&mut w, &tys, 3);
    w.rows.set("np-walk-sites-nil", 0, "i", 1);
    w.rows.remove("np-walk-sites-step", 0);
    w.rows.reject(
        &m,
        "has a field left",
        Expect::Air(air_of(&m, "np-walk-sites-nil")),
        "sites-nil early",
    );
    // A field read through `fvarTypeD`'s `fvar` arm: its index is `NpOpen`'s business, not
    // `RootSites`' (`docs/nested-public/contract.md` §1.10), so a variable at another index is
    // accepted.
    let other = |field: &Cl| {
        let mut w = W::new();
        let fv = w.store(field);
        let fty = w.store(&cl::sort0());
        let fvs = w.rows.exprs(&[fv]);
        w.row("np-walk-sites-nil", &[("fvs", fvs), ("fuel", 3), ("i", 1)]);
        w.get(&[fv], 0);
        let values = w.k(&[3, 2, fty]);
        w.assume(Bus::NpSite, &values);
        let step = [
            ("fvs", fvs),
            ("fuel", 3),
            ("i", 0),
            ("fv", fv),
            ("fty", fty),
        ];
        let row = fields(&[&hdr(&mut w), &step]);
        w.row("np-walk-sites-step", &row);
        w
    };
    other(&cl::fvar(5, cl::sort0())).rows.accept(&m);
    // Rejected: a field that is no variable.
    other(&cl::sort0()).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-sites-step")),
        "sites-step on a non-variable",
    );
}

#[test]
fn site_wildcard_guard() {
    let m = Mutations::new();
    // Rejected: the identity `let` of an inductive is the `let` arm, not the wildcard.
    let mut w = W::new();
    let s0 = w.store(&cl::sort0());
    let us = w.rows.levels(&[]);
    let head = w.rows.cnst(1, us);
    let v = w.rows.app(head, s0);
    let bz = w.rows.bvar(0);
    let e = w.rows.let_(s0, v, bz);
    let (hd, xargs) = w.spine(e);
    let view = view_fields(&mut w, 1);
    let extra = fields(&[
        &[
            ("bz", bz),
            ("hd", hd),
            ("xargs", xargs),
            ("cn", 1),
            ("clv", us),
        ],
        &view,
    ]);
    site_row(&mut w, "np-walk-site-ind", e, 1, &extra);
    w.rows.reject(
        &m,
        "is an earlier arm",
        Expect::Air(air_of(&m, "np-walk-site-ind")),
        "site-ind at an identity let",
    );
}

// `NpInstLit`, `NpInstBind`, `NpKeyAt`.

/// The source family `c` (slot 1) with no level parameter and type `Π (_ : Sort 0), Sort 0`:
/// its `NpViewInd` and `formerDefHeaded` fields, stated.
fn family(w: &mut W, c: u64, ty: &Cl) -> Vec<(&'static str, u64)> {
    let tyid = w.store(ty);
    let (all, ctors) = (w.rows.exprs(&[]), w.rows.exprs(&[]));
    let values = w.k(&[0, c, 0, tyid, 1, 0, all, ctors]);
    w.assume(Bus::NpViewInd, &values);
    let (doms, res) = cl::pi_binders(ty);
    let (fpds, fres) = (w.stores(&doms), w.store(&res));
    w.assume(Bus::NpPiAll, &[tyid, doms.len() as u64, fpds, fres]);
    let Cl::Sort(fs) = res else {
        unreachable!("a sort residue")
    };
    let fs = w.level(&fs);
    vec![
        ("arity", 0),
        ("ty", tyid),
        ("nparams", 1),
        ("n_idx", 0),
        ("all", all),
        ("ctors", ctors),
        ("fpn", doms.len() as u64),
        ("fpds", fpds),
        ("fres", fres),
        ("fs", fs),
    ]
}

/// `NpInstLit(K, 2, 1, [], [d], 0, Sort 0)` with its premises stated; `eq` is `ClEq(s, sort)`.
fn instlit(w: &mut W, eq: u64) {
    let ty_cl = cl::pi(cl::sort0(), cl::sort0());
    let fam = family(w, 1, &ty_cl);
    let h = hdr(w);
    let ty = w.store(&ty_cl);
    let (us, d) = (w.rows.levels(&[]), w.store(&cl::sort0()));
    let ds = w.rows.exprs(&[d]);
    let (doms, body) = cl::strip_pis(1, &ty_cl).unwrap();
    let (sds, sbody) = (w.stores(&doms), w.store(&body));
    w.assume(Bus::NpStrip, &[ty, 1, sds, sbody]);
    w.assume(Bus::NpLInst, &[ty, us, ty]);
    let cty = w.store(&cl::sort0());
    w.assume(Bus::NpInstPis, &[ds, ty, cty]);
    let bs = w.rows.exprs(&[]);
    w.assume(Bus::NpPiAll, &[cty, 0, bs, cty]);
    let values = w.k(&[2, bs, 0]);
    w.assume(Bus::NpInstBind, &values);
    let s = w.rows.zero();
    w.assume(Bus::ClEq, &[s, s, eq]);
    let row = fields(&[
        &h,
        &[
            ("hi", 2),
            ("c", 1),
            ("us", us),
            ("ds", ds),
            ("n_i", 0),
            ("cty", cty),
        ],
        &fam,
        &[
            ("sds", sds),
            ("sbody", sbody),
            ("ti", ty),
            ("bs", bs),
            ("cres", cty),
            ("s", s),
        ],
    ]);
    w.row("np-walk-instlit", &row);
}

#[test]
fn instlit_rule() {
    let m = Mutations::new();
    let mut w = W::new();
    instlit(&mut w, 2);
    w.rows.accept(&m);
    // Rejected: the sorts are not equivalent.
    let mut w = W::new();
    instlit(&mut w, 1);
    w.rows.reject(
        &m,
        &format!("{MISSING}ClEq"),
        Expect::Bus(Bus::ClEq),
        "instlit at another sort",
    );
    // Rejected: a level argument too many.
    let mut w = W::new();
    instlit(&mut w, 2);
    let one = w.rows.zero();
    let us = w.rows.levels(&[one]);
    w.rows.set("np-walk-instlit", 0, "us", us);
    let ty = w.store(&cl::pi(cl::sort0(), cl::sort0()));
    w.assume(Bus::NpLInst, &[ty, us, ty]);
    w.rows.reject(
        &m,
        "has the wrong level count",
        Expect::Air(air_of(&m, "np-walk-instlit")),
        "instlit with a level too many",
    );
}

#[test]
fn instbind_nil_and_step() {
    let m = Mutations::new();
    let build = |bit: u64| {
        let mut w = W::new();
        let b = w.store(&cl::sort0());
        let bs = w.rows.exprs(&[b]);
        w.row("np-walk-instbind-nil", &[("hi", 2), ("bs", bs), ("i", 1)]);
        w.get(&[b], 0);
        occ(&mut w, b, 2, bit);
        let row = fields(&[&hdr(&mut w), &[("hi", 2), ("bs", bs), ("i", 0), ("x", b)]]);
        w.row("np-walk-instbind-step", &row);
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        &format!("{MISSING}NpOcc"),
        Expect::Bus(Bus::NpOcc),
        "instbind at an occurrence",
    );
    let mut w = W::new();
    let b = w.store(&cl::sort0());
    let bs = w.rows.exprs(&[b]);
    w.row("np-walk-instbind-nil", &[("hi", 2), ("bs", bs), ("i", 0)]);
    w.rows.reject(
        &m,
        "has a binder left",
        Expect::Air(air_of(&m, "np-walk-instbind-nil")),
        "instbind-nil early",
    );
}

#[test]
fn keyat_rule() {
    let m = Mutations::new();
    let build = |residue: Cl| {
        let mut w = W::new();
        let ty_cl = cl::pi(cl::sort0(), residue.clone());
        let tyid = w.store(&ty_cl);
        let (all, ctors) = (w.rows.exprs(&[]), w.rows.exprs(&[]));
        let values = w.k(&[0, 1, 0, tyid, 1, 0, all, ctors]);
        w.assume(Bus::NpViewInd, &values);
        let (doms, res) = cl::pi_binders(&ty_cl);
        let (fpds, fres) = (w.stores(&doms), w.store(&res));
        w.assume(Bus::NpPiAll, &[tyid, 1, fpds, fres]);
        let fs = w.rows.zero();
        let (us, d) = (w.rows.levels(&[]), w.store(&cl::sort0()));
        let ds = w.rows.exprs(&[d]);
        w.assume(Bus::NpLInst, &[tyid, us, tyid]);
        let values = w.k(&[1, 0, 2, tyid, ds, 0]);
        w.assume(Bus::NpSpine, &values);
        let row = [
            ("d", 2),
            ("c", 1),
            ("us", us),
            ("ds", ds),
            ("arity", 0),
            ("ty", tyid),
            ("nparams", 1),
            ("n_idx", 0),
            ("all", all),
            ("ctors", ctors),
            ("fpn", 1),
            ("fpds", fpds),
            ("fres", fres),
            ("fs", fs),
            ("ti", tyid),
            ("hs", 0),
        ];
        w.row("np-walk-keyat", &row);
        w
    };
    build(cl::sort0()).rows.accept(&m);
    build(cl::bvar(0)).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-keyat")),
        "keyat at a definition-headed family",
    );
}

// `NpGroupCtors`, `NpFrameMates`.

/// Derive `groupCtors ctx nPc names = some acc` from the stated `nestContainer` results
/// `res(c) = (nPc', L)`; `None` when con-leche's function gives `none` (no derivation).
fn groupctors(
    w: &mut W,
    n_pc: u64,
    names: &[u64],
    res: &dyn Fn(u64) -> (u64, Vec<u64>),
) -> Option<Vec<u64>> {
    if names.iter().any(|&c| {
        let (n, l) = res(c);
        n != n_pc && !l.is_empty()
    }) {
        return None;
    }
    let arm = |n: u64| {
        if n == n_pc {
            "np-walk-groupctors-cons-eq"
        } else {
            "np-walk-groupctors-cons-empty"
        }
    };
    Some(groupctors_rows(w, n_pc, names, res, &arm))
}

/// The `groupCtors` rows over `names`, the `cons` row of a container with result `(nPc', L)`
/// being `arm(nPc')`, whether or not the guard holds.
fn groupctors_rows(
    w: &mut W,
    n_pc: u64,
    names: &[u64],
    res: &dyn Fn(u64) -> (u64, Vec<u64>),
    arm: &dyn Fn(u64) -> &'static str,
) -> Vec<u64> {
    let ids: Vec<_> = names.iter().map(|&c| w.name(c)).collect();
    let namesid = w.rows.exprs(&ids);
    let mut acc: Vec<u64> = Vec::new();
    let nil = w.rows.exprs(&[]);
    let end = [
        ("n_pc", n_pc),
        ("names", namesid),
        ("i", names.len() as u64),
        ("acc", nil),
    ];
    w.row("np-walk-groupctors-nil", &end);
    for (i, &c) in names.iter().enumerate().rev() {
        let (n, l) = res(c);
        let x = w.get(&ids, i);
        let lids: Vec<_> = l.iter().map(|&k| w.name(k)).collect();
        let accids: Vec<_> = acc.iter().map(|&k| w.name(k)).collect();
        let (lid, rest) = (w.rows.exprs(&lids), w.rows.exprs(&accids));
        let values = w.k(&[c, n, lid]);
        w.assume(Bus::NpContainerRes, &values);
        let out = w.concat(&lids, &accids);
        acc = [l, acc].concat();
        let fields = [
            ("n_pc", n_pc),
            ("names", namesid),
            ("i", i as u64),
            ("acc", out),
            ("x", x),
            ("c", c),
            ("n_pc_c", n),
            ("l", lid),
            ("rest", rest),
        ];
        w.row(arm(n), &fields);
    }
    acc
}

#[test]
fn groupctors_nil_and_cons() {
    let m = Mutations::new();
    let res = |c: u64| if c == 1 { (2, vec![4]) } else { (0, vec![]) };
    let mut w = W::new();
    assert_eq!(groupctors(&mut w, 2, &[1, 2], &res), Some(vec![4]));
    w.rows.accept(&m);
    // Rejected: a container with constructors at another parameter count, through either arm.
    let other = |c: u64| if c == 1 { (3, vec![4]) } else { (0, vec![]) };
    for rule in [
        "np-walk-groupctors-cons-eq",
        "np-walk-groupctors-cons-empty",
    ] {
        let mut w = W::new();
        groupctors_rows(&mut w, 2, &[1, 2], &other, &|n| {
            if n == 3 {
                rule
            } else {
                "np-walk-groupctors-cons-empty"
            }
        });
        let reason = if rule == "np-walk-groupctors-cons-eq" {
            "parameter count mismatch"
        } else {
            "has constructors"
        };
        w.rows
            .reject(&m, reason, Expect::Air(air_of(&m, rule)), rule);
    }
    // Rejected: the `false || b` arm at an equal parameter count.
    let mut w = W::new();
    groupctors_rows(&mut w, 2, &[1, 2], &res, &|_| {
        "np-walk-groupctors-cons-empty"
    });
    w.rows.reject(
        &m,
        "at an equal parameter count",
        Expect::Air(air_of(&m, "np-walk-groupctors-cons-empty")),
        "groupctors-cons-empty at nPc",
    );
    // Rejected: `nil` with a name left.
    let mut w = W::new();
    let names = w.names(&[1]);
    let nil = w.rows.exprs(&[]);
    let fields = [("n_pc", 2), ("names", names), ("i", 0), ("acc", nil)];
    w.row("np-walk-groupctors-nil", &fields);
    w.rows.reject(
        &m,
        "has a name left",
        Expect::Air(air_of(&m, "np-walk-groupctors-nil")),
        "groupctors-nil early",
    );
}

/// A container `c` with the constructors `ks` (each of `np` parameters and no field, headed by
/// `c`) or, without constructors, the recorded parameter count `np`: its con-leche record and
/// constructor records.
fn container_records(c: u64, np: u64, ks: &[u64]) -> Vec<(u64, ConstantInfo)> {
    let cv = |name, ty| ConstantVal {
        name,
        level_params: vec![],
        ty,
    };
    let caps = IndCaps {
        eta: false,
        all: vec![c],
        nparams: np,
        n_idx: 0,
        ctors: ks.to_vec(),
        never_zero: false,
    };
    let mut out = vec![(c, ConstantInfo::IndInfo(cv(c, cl::sort0()), caps))];
    for &k in ks {
        let ty = pis(np, cl::cnst(c, vec![]));
        out.push((k, ConstantInfo::CtorInfo(cv(k, ty), np, 0, c)));
    }
    out
}

fn find_of(records: Vec<(u64, ConstantInfo)>) -> NestCtx {
    NestCtx {
        names: vec![],
        lps: vec![],
        n_p: 0,
        n_idxs: vec![],
        params: vec![],
        sort: ClLevel::Zero,
        find: Rc::new(move |n| {
            records
                .iter()
                .find(|(k, _)| *k == n)
                .map(|(_, i)| i.clone())
        }),
        formers: vec![],
    }
}

/// On 32 generated groups of three containers, the rows derive `groupCtors` exactly when
/// con-leche's function returns `some`, with its result.
#[test]
fn groupctors_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 13;
    let mut derived = 0;
    for case in 0..32 {
        w.first = case + 1;
        let ctors: [&[u64]; 3] = [&[4, 5], &[6], &[7, 8]];
        let records: Vec<_> = (0..3)
            .flat_map(|i| {
                let ks = if pick(&mut seed, 3) == 0 {
                    &[][..]
                } else {
                    ctors[i]
                };
                container_records(1 + i as u64, pick(&mut seed, 3), ks)
            })
            .collect();
        let ctx = find_of(records);
        let names: Vec<u64> = (0..pick(&mut seed, 4))
            .map(|_| 1 + pick(&mut seed, 3))
            .collect();
        let n_pc = pick(&mut seed, 3);
        let res = |c: u64| {
            let (n, l) = pos::nest_container(&ctx, c).unwrap();
            (n, l.iter().map(|(cv, _)| cv.name).collect())
        };
        let expected = pos::group_ctors(&ctx, n_pc, &names)
            .map(|cs| cs.iter().map(|(cv, _)| cv.name).collect::<Vec<_>>());
        let got = groupctors(&mut w, n_pc, &names, &res);
        assert_eq!(got, expected, "case {case}");
        derived += u64::from(got.is_some());
    }
    assert!(derived > 4 && derived < 28, "{derived} of 32 derived");
    w.rows.accept(&m);
}

/// Derive `NpFrameMates(K, c, all, |all|, bs)`, core `eraseDupsBy.loop`'s last state over
/// `all`, and return `bs`'s slots (front first).
fn mates(w: &mut W, c: u64, all: &[u64]) -> Vec<u64> {
    let ids: Vec<_> = all.iter().map(|&s| w.name(s)).collect();
    let allid = w.rows.exprs(&ids);
    let nil = w.rows.exprs(&[]);
    w.row(
        "np-walk-mates-start",
        &[("container", c), ("all", allid), ("acc", nil)],
    );
    let mut bs: Vec<u64> = Vec::new();
    for (i, &s) in all.iter().enumerate() {
        let x = w.get(&ids, i);
        let accid = w.names(&bs);
        let base = [
            ("container", c),
            ("all", allid),
            ("i", i as u64),
            ("acc", accid),
            ("x", x),
            ("s", s),
        ];
        if w.member(s, &bs) == 1 {
            w.row("np-walk-mates-dup", &base);
        } else {
            let acc_ids: Vec<_> = bs.iter().map(|&t| w.name(t)).collect();
            let acc2 = w.concat(&[x], &acc_ids);
            let sx = w.rows.exprs(&[x]);
            bs.insert(0, s);
            let keep = [("acc_prime", acc2), ("nil", nil), ("sx", sx)];
            w.row("np-walk-mates-keep", &[&base[..], &keep].concat());
        }
    }
    bs
}

/// Derive `ArrayReverse(xs, xs.reverse)` for the stored `xs`; returns the reversed array.
fn reverse(w: &mut W, xs: &[u64]) -> u64 {
    let nil = w.rows.exprs(&[]);
    w.once("reverse-nil", &[("xs", nil)]);
    let mut out = nil;
    for len in 1..=xs.len() {
        let (xs_id, p) = (w.rows.exprs(&xs[..len]), w.rows.exprs(&xs[..len - 1]));
        let prev: Vec<_> = xs[..len - 1].iter().rev().copied().collect();
        let x = xs[len - 1];
        let args = w.rows.exprs(&[x]);
        out = w.concat(&[x], &prev);
        let prev_id = w.rows.exprs(&prev);
        let fields = [
            ("xs", xs_id),
            ("p", p),
            ("x", x),
            ("prev", prev_id),
            ("out", out),
            ("args", args),
            ("nil", nil),
        ];
        w.once("reverse-snoc", &fields);
    }
    out
}

/// Derive `NpFilterNe(xs, c, 0, out)` for the names `xs` and return `out`'s slots.
fn filterne(w: &mut W, xs: &[u64], c: u64) -> Vec<u64> {
    let ids: Vec<_> = xs.iter().map(|&s| w.name(s)).collect();
    let xsid = w.rows.exprs(&ids);
    let nil = w.rows.exprs(&[]);
    let end = [
        ("xs", xsid),
        ("container", c),
        ("j", xs.len() as u64),
        ("out", nil),
    ];
    w.once("np-walk-filterne-nil", &end);
    let mut out: Vec<u64> = Vec::new();
    for (j, &s) in xs.iter().enumerate().rev() {
        let x = w.get(&ids, j);
        let rest_ids: Vec<_> = out.iter().map(|&t| w.name(t)).collect();
        let rest = w.rows.exprs(&rest_ids);
        let base = [
            ("xs", xsid),
            ("container", c),
            ("j", j as u64),
            ("x", x),
            ("s", s),
            ("rest", rest),
        ];
        if s == c {
            w.once(
                "np-walk-filterne-drop",
                &[&base[..], &[("out", rest)]].concat(),
            );
        } else {
            let out_id = w.concat(&[x], &rest_ids);
            let sx = w.rows.exprs(&[x]);
            out.insert(0, s);
            let keep = [("out", out_id), ("nil", nil), ("sx", sx)];
            w.once("np-walk-filterne-keep", &[&base[..], &keep].concat());
        }
    }
    out
}

/// `nestFrameMates ctx c` over the recorded block `all`: the loop, `reverse`, the filter.
fn frame_mates(w: &mut W, c: u64, all: &[u64]) -> Vec<u64> {
    let bs = mates(w, c, all);
    let ids: Vec<_> = bs.iter().map(|&s| w.name(s)).collect();
    reverse(w, &ids);
    let ed: Vec<_> = bs.iter().rev().copied().collect();
    filterne(w, &ed, c)
}

#[test]
fn mates_rules() {
    let m = Mutations::new();
    let mut w = W::new();
    assert_eq!(mates(&mut w, 1, &[2, 1, 3, 2]), vec![3, 1, 2]);
    reaches(&w, "np-walk-mates-", 3);
    w.rows.accept(&m);
    // Rejected: dropping an entry not seen before.
    let mut w = W::new();
    mates(&mut w, 1, &[2]);
    let row = w.rows.nth("np-walk-mates-keep", 0);
    row.rule = "np-walk-mates-dup".into();
    for f in ["acc_prime", "nil", "sx"] {
        row.fields.remove(f);
    }
    w.rows.reject(
        &m,
        "missing structural premise Member",
        Expect::Bus(Bus::IndMember),
        "mates dropping a new entry",
    );
    // Rejected: keeping an entry already seen.
    let mut w = W::new();
    mates(&mut w, 1, &[2, 2]);
    let x = w.name(2);
    let acc2 = w.concat(&[x], &[x]);
    let (nil, sx) = (w.rows.exprs(&[]), w.rows.exprs(&[x]));
    let row = w.rows.nth("np-walk-mates-dup", 0);
    row.rule = "np-walk-mates-keep".into();
    for (f, v) in [("acc_prime", acc2), ("nil", nil), ("sx", sx)] {
        row.fields.insert(f.into(), Field::Integer(v));
    }
    w.rows.reject(
        &m,
        "missing structural premise Member",
        Expect::Bus(Bus::IndMember),
        "mates keeping a seen entry",
    );
}

#[test]
fn filterne_rules() {
    let m = Mutations::new();
    let mut w = W::new();
    assert_eq!(filterne(&mut w, &[2, 1, 3], 1), vec![2, 3]);
    reaches(&w, "np-walk-filterne-", 3);
    w.rows.accept(&m);
    // Rejected: keeping the container.
    let mut w = W::new();
    filterne(&mut w, &[1], 1);
    let x = w.name(1);
    let out = w.concat(&[x], &[]);
    let (nil, sx) = (w.rows.exprs(&[]), w.rows.exprs(&[x]));
    let row = w.rows.nth("np-walk-filterne-drop", 0);
    row.rule = "np-walk-filterne-keep".into();
    for (f, v) in [("out", out), ("nil", nil), ("sx", sx)] {
        row.fields.insert(f.into(), Field::Integer(v));
    }
    w.rows.reject(
        &m,
        "keeps the container",
        Expect::Air(air_of(&m, "np-walk-filterne-keep")),
        "filterne keeping the container",
    );
    // Rejected: dropping another entry.
    let mut w = W::new();
    filterne(&mut w, &[2], 1);
    let rest = w.rows.exprs(&[]);
    let row = w.rows.nth("np-walk-filterne-keep", 0);
    row.rule = "np-walk-filterne-drop".into();
    for f in ["nil", "sx"] {
        row.fields.remove(f);
    }
    w.rows.set("np-walk-filterne-drop", 0, "out", rest);
    w.rows.reject(
        &m,
        "drops another entry",
        Expect::Air(air_of(&m, "np-walk-filterne-drop")),
        "filterne dropping another entry",
    );
}

/// On 32 generated recorded blocks, the rows derive con-leche's `eraseDups` and
/// `nestFrameMates`.
#[test]
fn mates_agree_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 17;
    for case in 0..32 {
        w.first = case + 1;
        let c = pick(&mut seed, 4);
        let all: Vec<u64> = (0..pick(&mut seed, 6))
            .map(|_| pick(&mut seed, 4))
            .collect();
        let mut records = container_records(c, 0, &[]);
        if let ConstantInfo::IndInfo(_, caps) = &mut records[0].1 {
            caps.all = all.clone();
        }
        let ctx = find_of(records);
        let mut bs = mates(&mut w, c, &all);
        bs.reverse();
        assert_eq!(bs, pos::erase_dups(&all), "case {case}");
        assert_eq!(
            frame_mates(&mut w, c, &all),
            pos::nest_frame_mates(&ctx, c),
            "case {case}"
        );
    }
    w.rows.accept(&m);
}

// `NpCrest`, `NpImgArr`, `NpCtorNf`.

/// `replaceFVars` at a table as `NpRepF` reads it: entry `i` unless `i` is past the table or
/// the entry is `bvar 0`.
fn repf_table(table: &[Cl], e: &Cl) -> Cl {
    cl::replace_fvars(
        &|i| {
            table
                .get(i as usize)
                .filter(|x| **x != cl::bvar(0))
                .cloned()
        },
        e,
    )
}

/// Derive `nestCrest names us ds holes cty = some out` for the member slots `names` at no
/// level, stating the `NpFvarSeq`, `NpInstPis`, `NpRepApps` and `NpRepF` steps (`tele`,
/// `apps`) as con-leche computes them; returns `out`.
fn crest(w: &mut W, names: &[u64], ds: &[Cl], holes: &[Cl], cty: &Cl) -> Option<Cl> {
    let n = ds.len() as u64;
    let phs = pos::nest_phs(n);
    let i1 = cl::inst_pis_with(&phs, cty)?;
    let i2 = pos::nest_canon_crest(names, &[], n, cty)?;
    let table = [ds, holes].concat();
    let out = repf_table(&table, &i2);
    let (namesid, us) = (w.names(names), w.rows.levels(&[]));
    let (dsid, holesid, ctyid) = (w.stores(ds), w.stores(holes), w.store(cty));
    let (ph, i1id, i2id, outid) = (w.stores(&phs), w.store(&i1), w.store(&i2), w.store(&out));
    w.assume(Bus::NpFvarSeq, &[ph, 0]);
    w.assume(Bus::NpInstPis, &[ph, ctyid, i1id]);
    w.assume(Bus::NpRepApps, &[i1id, namesid, us, 0, n, i2id]);
    let dsids: Vec<_> = ds.iter().map(|d| w.store(d)).collect();
    let hids: Vec<_> = holes.iter().map(|h| w.store(h)).collect();
    let f = w.concat(&dsids, &hids);
    w.assume(Bus::NpRepF, &[i2id, f, outid]);
    let row = [
        ("names", namesid),
        ("us", us),
        ("ds", dsid),
        ("holes", holesid),
        ("cty", ctyid),
        ("out", outid),
        ("ph", ph),
        ("i1", i1id),
        ("i2", i2id),
        ("f", f),
    ];
    w.row("np-walk-crest", &row);
    Some(out)
}

#[test]
fn crest_rule() {
    let m = Mutations::new();
    let member = |x| cl::app(cl::cnst(0, vec![]), x);
    let cty = cl::pi(
        cl::sort0(),
        cl::pi(member(cl::bvar(0)), member(cl::bvar(1))),
    );
    let (ds, holes) = ([cl::sort0()], [cl::fvar(5, cl::sort0())]);
    let mut w = W::new();
    crest(&mut w, &[0], &ds, &holes, &cty).unwrap();
    w.rows.accept(&m);
    // Rejected: a parameter with a loose bound variable.
    let mut w = W::new();
    crest(&mut w, &[0], &[cl::bvar(0)], &holes, &cty).unwrap();
    w.rows.reject(
        &m,
        "loose bound variable",
        Expect::Air(air_of(&m, "np-walk-crest")),
        "crest with a loose parameter",
    );
}

/// On 24 generated constructor types, the rows derive con-leche's `nestCrest`.
#[test]
fn crest_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 23;
    for case in 0..24 {
        w.first = case + 1;
        let n = 1 + pick(&mut seed, 2);
        let ds: Vec<Cl> = (0..n)
            .map(|i| match pick(&mut seed, 2) {
                0 => cl::sort0(),
                _ => cl::fvar(i, cl::sort0()),
            })
            .collect();
        let holes = [cl::fvar(6, cl::sort0()), cl::fvar(7, cl::sort0())];
        let mut body = cl::sort0();
        for depth in (0..pick(&mut seed, 3)).rev() {
            let c = pick(&mut seed, 3);
            let applied = (0..n).fold(cl::cnst(c, vec![]), |f, j| {
                cl::app(f, cl::bvar(n - 1 - j + depth))
            });
            body = cl::pi(applied, body);
        }
        let cty = pis(n, body);
        let expected = pos::nest_crest(&[0, 1], &[], &ds, &holes, &cty);
        assert_eq!(
            crest(&mut w, &[0, 1], &ds, &holes, &cty),
            expected,
            "case {case}"
        );
    }
    w.rows.accept(&m);
}

/// The controls' positivity context: member slot 0, `nP = 1`, parameter `fvar 0`.
fn walk_ctx() -> NestCtx {
    NestCtx {
        names: vec![0],
        lps: vec![],
        n_p: 1,
        n_idxs: vec![0],
        params: vec![cl::fvar(0, cl::sort0())],
        sort: ClLevel::Zero,
        find: Rc::new(|_| None),
        formers: vec![],
    }
}

/// Derive the `nestHoleImg` table of `prog` (innermost first) below `ctx.hiAt prog.length`, in
/// the controls' context; returns the table and the stack's `(pK, pH, pB)`.
fn img(w: &mut W, prog: &[pos::NestHole]) -> (Vec<Cl>, [u64; 3]) {
    let ctx = walk_ctx();
    let outside: Vec<_> = prog.iter().rev().collect();
    let terms: Vec<Cl> = outside
        .iter()
        .map(|h| cl::mk_app_n(cl::cnst(h.key.cname, h.key.lvls.clone()), &h.key.ds))
        .collect();
    let holes: Vec<Cl> = (0..prog.len())
        .map(|m| cl::fvar(2 + m as u64, cl::sort0()))
        .collect();
    let bases: Vec<Cl> = (0..prog.len()).map(|_| cl::bvar(2)).collect();
    let p = [w.stores(&terms), w.stores(&holes), w.stores(&bases)];
    let pf = [("p_k", p[0]), ("p_h", p[1]), ("p_b", p[2])];
    let term_ids: Vec<_> = terms.iter().map(|t| w.store(t)).collect();
    let mut table: Vec<Cl> = Vec::new();
    let nil = w.rows.exprs(&[]);
    w.row("np-walk-img-nil", &[&pf[..], &[("arr", nil)]].concat());
    for i in 0..2 + prog.len() as u64 {
        let arr = w.stores(&table);
        let at = [("i", i), ("arr", arr)];
        let h = hdr(w);
        let image = match i {
            0 => cl::bvar(0),
            1 => cl::app(cl::cnst(0, vec![]), cl::fvar(0, cl::sort0())),
            _ => {
                let m = (i - 2) as usize;
                let below = &prog[prog.len() - m..];
                let kds2: Vec<Cl> = outside[m]
                    .key
                    .ds
                    .iter()
                    .map(|d| {
                        let theirs = cl::replace_fvars(&|j| pos::nest_hole_img(&ctx, below, j), d);
                        assert_eq!(repf_table(&table, d), theirs, "the table below {i}");
                        theirs
                    })
                    .collect();
                cl::mk_app_n(cl::cnst(outside[m].key.cname, vec![]), &kds2)
            }
        };
        let imageid = w.store(&image);
        table.push(image.clone());
        let next = [("arr_prime", w.stores(&table))];
        match i {
            0 => {
                let row = fields(&[&h, &pf, &at, &[("z", imageid)], &next]);
                w.row("np-walk-img-none", &row);
            }
            1 => {
                let nm = w.name(0);
                w.get(&[nm], 0);
                let lnil = w.rows.levels(&[]);
                let cu = w.rows.cnst(0, lnil);
                let param = w.store(&cl::fvar(0, cl::sort0()));
                w.apps(cu, &[param]);
                let member = [("nm", nm), ("slot", 0), ("cu", cu), ("img", imageid)];
                w.row(
                    "np-walk-img-member",
                    &fields(&[&h, &pf, &at, &member, &next]),
                );
            }
            _ => {
                let kt = w.get(&term_ids, (i - 2) as usize);
                let (head, kds) = w.spine(kt);
                let kds2: Vec<_> = cl::get_app_args(&image)
                    .iter()
                    .map(|x| w.store(x))
                    .collect();
                let kds2id = w.rows.exprs(&kds2);
                let lnil = w.rows.levels(&[]);
                w.assume(Bus::NpMap, &[7, 0, 0, 0, arr, lnil, kds, kds2id]);
                w.apps(head, &kds2);
                let frame = [
                    ("kt", kt),
                    ("head", head),
                    ("kds", kds),
                    ("lnil", lnil),
                    ("kds_prime", kds2id),
                    ("img", imageid),
                ];
                w.row("np-walk-img-frame", &fields(&[&h, &pf, &at, &frame, &next]));
            }
        }
    }
    (table, p)
}

/// On 16 generated frame stacks, the table the rows derive is con-leche's `nestHoleImg` at every
/// variable below `ctx.hiAt prog.length` (`bvar 0` for `none`).
#[test]
fn img_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 29;
    let ctx = walk_ctx();
    for case in 0..16 {
        w.first = case + 1;
        let mut prog: Vec<pos::NestHole> = Vec::new();
        for depth in 0..pick(&mut seed, 4) {
            // A frame's parameters read the parameter, the member hole or an outer frame's hole.
            let d = match pick(&mut seed, 3) {
                0 => cl::sort0(),
                1 => cl::fvar(pick(&mut seed, 2), cl::sort0()),
                _ => cl::fvar(2 + pick(&mut seed, depth.max(1)), cl::sort0()),
            };
            prog.insert(
                0,
                pos::NestHole {
                    key: pos::NestKey {
                        cname: 1 + pick(&mut seed, 2),
                        lvls: vec![],
                        ds: vec![d],
                    },
                    base: 2,
                    n_idx: 0,
                },
            );
        }
        let (table, _) = img(&mut w, &prog);
        for (i, image) in table.iter().enumerate() {
            let expected = pos::nest_hole_img(&ctx, &prog, i as u64).unwrap_or(cl::bvar(0));
            assert_eq!(*image, expected, "case {case} hole {i}");
        }
    }
    reaches(&w, "np-walk-img-", 4);
    w.rows.accept(&m);
}

#[test]
fn img_rejections() {
    let m = Mutations::new();
    // Rejected: a table missing its first entry.
    let mut w = W::new();
    img(&mut w, &[]);
    w.rows.remove("np-walk-img-none", 0);
    w.rows.reject(
        &m,
        &format!("{MISSING}NpImgArr"),
        Expect::Bus(Bus::NpImgArr),
        "img table without its first entry",
    );
    // Rejected: `none` at a member hole.
    let mut w = W::new();
    img(&mut w, &[]);
    let z = w.rows.bvar(0);
    let arr2 = w.rows.exprs(&[z, z]);
    let row = w.rows.nth("np-walk-img-member", 0);
    row.rule = "np-walk-img-none".into();
    for f in ["nm", "slot", "cu"] {
        row.fields.remove(f);
    }
    let image = row.fields.remove("img").unwrap();
    row.fields.insert("z".into(), image);
    w.rows.set("np-walk-img-none", 1, "z", z);
    w.rows.set("np-walk-img-none", 1, "arr_prime", arr2);
    w.rows.reject(
        &m,
        "is at a hole",
        Expect::Bus(Bus::Range12),
        "img-none at a member hole",
    );
}

#[test]
fn ctornf_rule() {
    let m = Mutations::new();
    let build = || {
        let mut w = W::new();
        let (table, [pk, ph, pb]) = img(&mut w, &[]);
        let arr = w.stores(&table);
        let (us, nil) = (w.rows.levels(&[]), w.rows.exprs(&[]));
        let cur_cl = cl::app(cl::fvar(1, cl::sort0()), cl::fvar(0, cl::sort0()));
        let cur = w.store(&cur_cl);
        let rty = w.store(&repf_table(&table, &cur_cl));
        w.assume(Bus::NpCloseT, &[nil, 0, 2, cur, cur]);
        w.assume(Bus::NpRepF, &[cur, arr, rty]);
        let lnil = w.rows.levels(&[]);
        w.assume(Bus::NpMap, &[7, 0, 0, 0, arr, lnil, nil, nil]);
        let row = fields(&[
            &hdr(&mut w),
            &[
                ("p_k", pk),
                ("p_h", ph),
                ("p_b", pb),
                ("hi", 2),
                ("us", us),
                ("ds", nil),
            ],
            &[
                ("cv", 2),
                ("nds", nil),
                ("cur", cur),
                ("rds", nil),
                ("rty", rty),
                ("arr", arr),
            ],
            &[("ct", cur), ("lnil", lnil)],
        ]);
        w.row("np-walk-ctornf", &row);
        w
    };
    build().rows.accept(&m);
    // Rejected: the table stops below the member hole.
    let mut w = build();
    w.rows.remove("np-walk-img-member", 0);
    w.rows.reject(
        &m,
        &format!("{MISSING}NpImgArr"),
        Expect::Bus(Bus::NpImgArr),
        "ctornf without the whole table",
    );
}

// `NpUniform`, `NpFields`, `NpHoles`, `NpSeedFuel`.

#[test]
fn uniform_rule() {
    let m = Mutations::new();
    let build = |left: u64| {
        let mut w = W::new();
        let h = hdr(&mut w);
        let ty = w.store(&cl::pi(
            cl::sort0(),
            cl::app(cl::cnst(0, vec![]), cl::bvar(0)),
        ));
        let values = w.k(&[0, 0, 2, 1, ty, ty]);
        w.assume(Bus::NpCtorE, &values);
        let names = w.names(&[0]);
        w.assume(Bus::NpPiDomsOcc, &[ty, names, 1, 2, 1, 0]);
        let i1 = w.store(&cl::app(cl::cnst(0, vec![]), cl::fvar(0, cl::sort0())));
        let crest = w.store(&cl::fvar(1, cl::sort0()));
        let (phs, lnil) = (w.rows.exprs(&[]), w.rows.levels(&[]));
        w.assume(Bus::NpInstPis, &[phs, ty, i1]);
        w.assume(Bus::NpRepApps, &[i1, names, lnil, 0, 1, crest]);
        w.assume(Bus::NpOcc, &[crest, names, 0, 0, left]);
        let row = fields(&[
            &h,
            &[
                ("cv", 2),
                ("t", 0),
                ("j", 0),
                ("nf", 1),
                ("cty", ty),
                ("cty_r", ty),
            ],
            &[("i1", i1), ("crest", crest)],
        ]);
        w.row("np-walk-uniform", &row);
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        &format!("{MISSING}NpOcc"),
        Expect::Bus(Bus::NpOcc),
        "uniform with a member left",
    );
}

/// A `fields` step row of field `j` (`fvar (2 + j) (Sort u)`), its `NpInfer` stated.
fn field_step(
    w: &mut W,
    rule: &str,
    base: &[(&'static str, u64)],
    j: u64,
    extra: &[(&'static str, u64)],
) {
    let fvs = base.iter().find(|(f, _)| *f == "fvs").unwrap().1;
    let entries = w.entries(fvs);
    let fv = w.get(&entries, j as usize);
    let ExprNode::Fvar { level, ty } = w.rows.expr(fv).node.clone() else {
        unreachable!()
    };
    let ExprNode::Sort { level: u } = w.rows.expr(ty).node.clone() else {
        unreachable!()
    };
    let values = w.k(&[1, 0, 2 + j, ty, ty]);
    w.assume(Bus::NpInfer, &values);
    let step = [
        ("j", j),
        ("fv", fv),
        ("fidx", level),
        ("fty", ty),
        ("hf", 0),
        ("u", u),
        ("su", ty),
    ];
    let row = fields(&[base, &step, extra]);
    w.row(rule, &row);
}

#[test]
fn fields_rules() {
    let m = Mutations::new();
    let build_n = |is_prop: u64, large: u64, n: usize| {
        let mut w = W::new();
        let (zero, one) = (w.rows.zero(), w.rows.zero());
        let one = w.rows.succ(one);
        let (s0, s1) = (w.rows.sort(zero), w.rows.sort(one));
        let (f0, f1) = (w.rows.fvar(2, s0), w.rows.fvar(3, s1));
        let fvs = w.rows.exprs(&[f0, f1][..n]);
        let idx = w.rows.exprs(&[[f1, f0][2 - n]]);
        let base = [
            ("b", 1),
            ("is_prop", is_prop),
            ("large", large),
            ("s", one),
            ("n_p", 2),
            ("fvs", fvs),
            ("idx", idx),
        ];
        w.row("np-walk-fields-nil", &fields(&[&base, &[("j", n as u64)]]));
        (w, base, zero, one)
    };
    let build = |is_prop: u64, large: u64| build_n(is_prop, large, 2);
    // `isProp = false`: both sorts are below `s`.
    let (mut w, base, zero, one) = build(0, 0);
    for (j, u) in [(1, one), (0, zero)] {
        w.assume(Bus::ClLeqTop, &[u, one, 2]);
        field_step(&mut w, "np-walk-fields-step-type", &base, j, &[]);
    }
    w.rows.accept(&m);
    // `isProp`, not large.
    let (mut w, base, ..) = build(1, 0);
    field_step(&mut w, "np-walk-fields-step-small", &base, 1, &[]);
    field_step(&mut w, "np-walk-fields-step-small", &base, 0, &[]);
    w.rows.accept(&m);
    // `isProp` and large: field 1 is an index, field 0 has sort zero.
    let (mut w, base, zero, one) = build(1, 1);
    w.assume(Bus::ClEq, &[one, zero, 1]);
    let f1 = w.entries(base[5].1)[1];
    assert_eq!(w.contains(&[f1], f1), 1);
    field_step(
        &mut w,
        "np-walk-fields-step-index",
        &base,
        1,
        &[("z", zero), ("eq", 1)],
    );
    w.assume(Bus::ClEq, &[zero, zero, 2]);
    field_step(&mut w, "np-walk-fields-step-zero", &base, 0, &[("z", zero)]);
    w.rows.accept(&m);
    // Rejected: the index arm at a zero sort.
    let (mut w, base, zero, _) = build_n(1, 1, 1);
    w.assume(Bus::ClEq, &[zero, zero, 2]);
    let f0 = w.entries(base[5].1)[0];
    w.contains(&[f0], f0);
    field_step(
        &mut w,
        "np-walk-fields-step-index",
        &base,
        0,
        &[("z", zero), ("eq", 2)],
    );
    w.rows.reject(
        &m,
        "has a zero sort",
        Expect::Air(air_of(&m, "np-walk-fields-step-index")),
        "fields-prop-index at a zero sort",
    );
    // Rejected: the small arm at a large eliminator.
    let (mut w, base, ..) = build_n(1, 1, 1);
    field_step(&mut w, "np-walk-fields-step-small", &base, 0, &[]);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-fields-step-small")),
        "fields-small when large",
    );
    // Rejected: the zero arm at a sort that is not zero (field 1, `Sort 1`).
    let (mut w, base, zero, one) = build(1, 1);
    w.assume(Bus::ClEq, &[one, zero, 1]);
    field_step(&mut w, "np-walk-fields-step-zero", &base, 1, &[("z", zero)]);
    w.rows.reject(
        &m,
        "missing structural premise",
        Expect::Bus(Bus::ClEq),
        "fields-zero above zero",
    );
    // Rejected: the type arm under `isProp`.
    let (mut w, base, zero, one) = build_n(1, 0, 1);
    w.assume(Bus::ClLeqTop, &[zero, one, 2]);
    field_step(&mut w, "np-walk-fields-step-type", &base, 0, &[]);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-fields-step-type")),
        "fields-type under isProp",
    );
}

#[test]
fn holes_rules() {
    let m = Mutations::new();
    let build = |index: u64| {
        let mut w = W::new();
        let ty_cl = cl::pi(cl::sort0(), cl::sort0());
        let ty = w.store(&ty_cl);
        let ht = w.store(&cl::sort0());
        let hv = w.store(&cl::fvar(index, cl::sort0()));
        let holes = w.rows.exprs(&[hv]);
        let h = hdr_with(&mut w, holes);
        let values = w.k(&[0, 0, 0, 0, ty, ty]);
        w.assume(Bus::NpMem, &values);
        let params = w.stores(&[cl::fvar(0, cl::sort0())]);
        w.assume(Bus::NpInstPis, &[params, ty, ht]);
        w.get(&[hv], 0);
        w.row("np-walk-holes-nil", &[]);
        let step = [
            ("t", 0),
            ("slot", 0),
            ("n_idx", 0),
            ("n_ctors", 0),
            ("ty", ty),
        ];
        let row = fields(&[&h, &step, &[("ty_r", ty), ("ht", ht), ("hv", hv)]]);
        w.row("np-walk-holes-step", &row);
        w
    };
    build(1).rows.accept(&m);
    build(2).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-holes-step")),
        "holes-step at another variable",
    );
}

/// Derive `NpSeedFuel(K, ds, |ds|, acc)` stating each parameter's `NpDepth` (`occur`); returns
/// `acc`.
fn seedfuel(w: &mut W, ds: &[Cl]) -> u64 {
    let ids: Vec<_> = ds.iter().map(|d| w.store(d)).collect();
    let dsid = w.rows.exprs(&ids);
    w.row("np-walk-seedfuel-nil", &[("ds", dsid)]);
    let mut acc = 1024;
    for (j, d) in ds.iter().enumerate() {
        let x = w.get(&ids, j);
        let dep = cl::depth(d);
        w.assume(Bus::NpDepth, &[x, dep]);
        let next = acc.max(dep + 1024);
        let fields = [
            ("ds", dsid),
            ("j", j as u64),
            ("acc", acc),
            ("d", x),
            ("dep", dep),
            ("acc_prime", next),
        ];
        w.row("np-walk-seedfuel-step", &fields);
        acc = next;
    }
    acc
}

/// On 16 generated parameter lists, the rows derive con-leche's fuel bound
/// `ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack`.
#[test]
fn seedfuel_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 31;
    for case in 0..16 {
        w.first = case + 1;
        let ds: Vec<Cl> = (0..pick(&mut seed, 4))
            .map(|_| pis(pick(&mut seed, 4), cl::sort0()))
            .collect();
        let expected = ds
            .iter()
            .fold(cl::FUEL_SLACK, |a, d| a.max(cl::whnf_walk_fuel(d)));
        assert_eq!(seedfuel(&mut w, &ds), expected, "case {case}");
    }
    w.rows.accept(&m);
    // Rejected: a step below the parameter's bound.
    let mut w = W::new();
    seedfuel(&mut w, &[pis(2, cl::sort0())]);
    w.rows.set("np-walk-seedfuel-step", 0, "acc_prime", 1024);
    w.rows.reject(
        &m,
        "wrong maximum",
        Expect::Air(air_of(&m, "np-walk-seedfuel-step")),
        "seedfuel-step below the bound",
    );
}

// `NpSeedMap`, `NpSeedOk`.

/// The header holes of the seed controls: one member hole, away from the canonical one.
fn seed_holes() -> Vec<Cl> {
    vec![cl::fvar(5, cl::sort0())]
}

/// Derive `NpSeedMap(K, holes, ds, ds')` in the controls' context ([`walk_ctx`], whose
/// header [`hdr_with`] states), stating each parameter's `NpRepApps` and `NpRepF` (`apps`)
/// as con-leche computes them; returns `ds'`'s entries.
fn seedmap(w: &mut W, ds: &[Cl]) -> Vec<Cl> {
    seedmap_at(w, ds, &seed_holes())
}

/// [`seedmap`] at the holes `holes`.
fn seedmap_at(w: &mut W, ds: &[Cl], holes: &[Cl]) -> Vec<Cl> {
    let ctx = walk_ctx();
    let holes = holes.to_vec();
    let holes_id = w.stores(&holes);
    let sub = pos::nest_canon_sub(&ctx.names, &[], ctx.n_p);
    let key_map = |i| pos::nest_key_map(&ctx.params, &holes, i);
    let images: Vec<(Cl, Cl)> = ds
        .iter()
        .map(|x| {
            let z = pos::replace_apps(&sub, 0, ctx.n_p, x);
            let y = cl::replace_fvars(&key_map, &z);
            (z, y)
        })
        .collect();
    let xs: Vec<_> = ds.iter().map(|x| w.store(x)).collect();
    let ys: Vec<_> = images.iter().map(|(_, y)| w.store(y)).collect();
    let nil = w.rows.exprs(&[]);
    let end = [("holes", holes_id), ("xs", nil), ("ys", nil)];
    w.row("np-walk-seedmap-nil", &end);
    let params = w.stores(&ctx.params);
    let ids: Vec<_> = [&ctx.params[..], &holes[..]]
        .concat()
        .iter()
        .map(|x| w.store(x))
        .collect();
    let param_ids = w.entries(params);
    let km = w.concat(&param_ids, &ids[param_ids.len()..]);
    let names = w.names(&ctx.names);
    let shlv = w.rows.levels(&[]);
    for j in (0..ds.len()).rev() {
        let (x, y) = (xs[j], ys[j]);
        let z = w.store(&images[j].0);
        w.assume(Bus::NpRepApps, &[x, names, shlv, 0, ctx.n_p, z]);
        w.assume(Bus::NpRepF, &[z, km, y]);
        let sx = w.concat(&[], &[x]);
        let sy = w.concat(&[], &[y]);
        let xs_id = w.concat(&[x], &xs[j + 1..]);
        let ys_id = w.concat(&[y], &ys[j + 1..]);
        let (rest, rest2) = (w.rows.exprs(&xs[j + 1..]), w.rows.exprs(&ys[j + 1..]));
        let step = [
            ("holes", holes_id),
            ("xs", xs_id),
            ("ys", ys_id),
            ("nil", nil),
            ("x", x),
            ("sx", sx),
            ("xs_prime", rest),
            ("y", y),
            ("sy", sy),
            ("ys_prime", rest2),
            ("z", z),
            ("km", km),
        ];
        let row = fields(&[&hdr_with(w, holes_id), &step]);
        w.row("np-walk-seedmap-cons", &row);
    }
    images.into_iter().map(|(_, y)| y).collect()
}

/// On 24 generated parameter lists, the rows derive `nestSeedOf`'s parameters.
#[test]
fn seedmap_agrees_with_conleche() {
    let m = Mutations::new();
    let mut w = W::new();
    let mut seed = 17;
    let ctx = walk_ctx();
    let holes = seed_holes();
    let mut changed = 0;
    for _ in 0..24 {
        let ds: Vec<Cl> = (0..pick(&mut seed, 4))
            .map(|_| {
                let leaf = match pick(&mut seed, 3) {
                    0 => cl::sort0(),
                    k => cl::fvar(k - 1, cl::sort0()),
                };
                match pick(&mut seed, 3) {
                    0 => leaf,
                    1 => cl::app(cl::cnst(0, vec![]), leaf),
                    _ => cl::pi(leaf, cl::app(cl::cnst(1, vec![]), cl::bvar(0))),
                }
            })
            .collect();
        let got = seedmap(&mut w, &ds);
        let (key, n_pc) = pos::nest_seed_of(&ctx, &holes, 7, &[], &ds, 3);
        assert_eq!((got.clone(), n_pc), (key.ds, 3), "{ds:?}");
        changed += u64::from(got != ds);
    }
    assert!(changed > 4, "{changed} of 24 parameter lists change");
    w.rows.accept(&m);
    // Rejected: a parameter mapped to something else than its `NpRepF` image.
    let mut w = W::new();
    seedmap(&mut w, &[cl::app(cl::cnst(0, vec![]), cl::sort0())]);
    let wrong = w.store(&cl::sort0());
    w.rows.set("np-walk-seedmap-cons", 0, "y", wrong);
    let ys = w.concat(&[wrong], &[]);
    w.rows.set("np-walk-seedmap-cons", 0, "sy", ys);
    w.rows.set("np-walk-seedmap-cons", 0, "ys", ys);
    w.rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpRepF),
        "seedmap off its image",
    );
    // Rejected: a table with a loose bound variable, which `NpRepF` would read as no image.
    let mut w = W::new();
    seedmap_at(&mut w, &[cl::sort0()], &[cl::bvar(0)]);
    w.rows.reject(
        &m,
        "bound variable in its table",
        Expect::Air(air_of(&m, "np-walk-seedmap-cons")),
        "seedmap with a bound variable in its table",
    );
    // Rejected: `nil` with a parameter left.
    let mut w = W::new();
    let holes_id = w.stores(&seed_holes());
    let xs = w.stores(&[cl::sort0()]);
    let nil = w.rows.exprs(&[]);
    let row = [("holes", holes_id), ("xs", xs), ("ys", nil)];
    w.row("np-walk-seedmap-nil", &row);
    w.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-seedmap-nil")),
        "seedmap-nil early",
    );
}

/// A `SeedCertAt` control for outside class 0 at `ind = 1` over `ds = [C₀ (Sort 0)]`: `member`
/// the class's `member` code, `fuel` the walk's fuel and `n_pc` the class's parameter count.
fn seed_cert(member: u64, fuel: u64, n_pc: u64) -> W {
    seed_with(member, fuel, n_pc, SeedBreak::None)
}

/// What a rejected `seed` control breaks.
#[derive(Clone, Copy, PartialEq)]
enum SeedBreak {
    None,
    /// The group is headed by another name than the seed's.
    Head,
    /// No `InstLit` is stated.
    InstLit,
    /// The parameters are mapped at other holes than the header's.
    Holes,
}

fn seed_with(member: u64, fuel: u64, n_pc: u64, broken: SeedBreak) -> W {
    let mut w = W::new();
    let ds = [cl::app(cl::cnst(0, vec![]), cl::sort0())];
    let ds2 = if broken == SeedBreak::Holes {
        seedmap_at(&mut w, &ds, &[cl::fvar(6, cl::sort0())])
    } else {
        seedmap(&mut w, &ds)
    };
    let holes_id = w.stores(&seed_holes());
    let (ind, ty) = (1, w.store(&cl::sort0()));
    let (lvls, dsid, ds2id) = (w.rows.levels(&[]), w.stores(&ds), w.stores(&ds2));
    let values = w.k(&[0, ind, lvls, dsid, n_pc, 0, member, 1, ty]);
    w.assume(Bus::NpCls, &values);
    let values = w.k(&[2, ind, lvls, ds2id, 0, ty]);
    if broken != SeedBreak::InstLit {
        w.assume(Bus::NpInstLit, &values);
    }
    let nil = w.rows.exprs(&[]);
    let g0 = w.name(if broken == SeedBreak::Head { 3 } else { ind });
    let (g_n, g_t) = (w.rows.exprs(&[g0]), w.rows.exprs(&[ty]));
    w.get(&[g0], 0);
    let values = w.k(&[0, fuel, nil, nil, nil, nil, lvls, ds2id, g_n, g_t]);
    w.assume(Bus::NpWalkFrame, &values);
    let acc = seedfuel(&mut w, &ds2);
    let row = fields(&[
        &hdr_with(&mut w, holes_id),
        &[
            ("c", 0),
            ("ind", ind),
            ("lvls", lvls),
            ("ds", dsid),
            ("n_pc", n_pc),
            ("n_idx", 0),
        ],
        &[
            ("n_ctors", 1),
            ("former_ty", ty),
            ("ds_prime", ds2id),
            ("n_i", 0),
            ("cty", ty),
            ("h", 0),
        ],
        &[
            ("n", fuel),
            ("nil", nil),
            ("g_n", g_n),
            ("g_t", g_t),
            ("g0", g0),
            ("acc", acc),
        ],
    ]);
    w.row("np-walk-seed", &row);
    w
}

#[test]
fn seed_rule() {
    let m = Mutations::new();
    seed_cert(0, 1024, 1).rows.accept(&m);
    // Rejected: a member class has no seed (`classSeeds`' `none` arm).
    seed_cert(1, 1024, 1).rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpCls),
        "seed of a member class",
    );
    // Rejected: a walk above the seed's fuel bound.
    seed_cert(0, 2048, 1).rows.reject(
        &m,
        "exceeds the fuel",
        Expect::Bus(Bus::Range12),
        "seed above its fuel",
    );
    // Rejected: a group headed by another name, no `InstLit`, other holes than the header's.
    seed_with(0, 1024, 1, SeedBreak::Head).rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-walk-seed")),
        "seed headed by another name",
    );
    seed_with(0, 1024, 1, SeedBreak::InstLit).rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpInstLit),
        "seed without InstLit",
    );
    seed_with(0, 1024, 1, SeedBreak::Holes).rows.reject(
        &m,
        MISSING,
        Expect::Bus(Bus::NpSeedMap),
        "seed at other holes",
    );
    // Rejected: `s.1.ds.length ≠ s.2`.
    seed_cert(0, 1024, 2).rows.reject(
        &m,
        "wrong parameter count",
        Expect::Air(air_of(&m, "np-walk-seed")),
        "seed at another parameter count",
    );
}

// `NpAbsCtor`, `NpRootTele`.

#[test]
fn absctor_rule() {
    let m = Mutations::new();
    let build = |fields_from: u64| {
        let mut w = W::new();
        let h = hdr(&mut w);
        let nf = w.store(&cl::pi(cl::sort0(), cl::sort0()));
        let (xs, rest) = (w.stores(&[cl::fvar(2, cl::sort0())]), w.store(&cl::sort0()));
        let (nil, zero) = (w.rows.exprs(&[]), w.rows.zero());
        w.assume(Bus::NpLpIn, &[nf, 0, 0]);
        w.assume(Bus::NpOpen, &[nf, 1, 2, xs, rest]);
        let values = w.k(&[1, 0, 0, zero, 2, xs, nil, fields_from]);
        w.assume(Bus::NpFields, &values);
        let row = [
            ("cv", 2),
            ("n_f", 1),
            ("nf", nf),
            ("xs", xs),
            ("rest", rest),
            ("idx", nil),
        ];
        w.row("np-walk-absctor", &fields(&[&h, &row]));
        w
    };
    build(0).rows.accept(&m);
    build(1).rows.reject(
        &m,
        &format!("{MISSING}NpFields"),
        Expect::Bus(Bus::NpFields),
        "absctor without its first field",
    );
}

#[test]
fn roottele_rule() {
    let m = Mutations::new();
    let build = |closed_ok: bool| {
        let mut w = W::new();
        let h = hdr(&mut w);
        let ty = w.store(&cl::pi(cl::sort0(), cl::sort0()));
        let values = w.k(&[0, 0, 2, 1, ty, ty]);
        w.assume(Bus::NpCtorE, &values);
        let (names, lnil, nil) = (w.names(&[0]), w.rows.levels(&[]), w.rows.exprs(&[]));
        let params = w.stores(&[cl::fvar(0, cl::sort0())]);
        let values = w.k(&[names, lnil, params, nil, ty, ty]);
        w.assume(Bus::NpCrest, &values);
        let (ks, nds, cur) = (
            w.stores(&[cl::bvar(0)]),
            w.stores(&[cl::sort0()]),
            w.store(&cl::sort0()),
        );
        let values = w.k(&[0, 0, nil, nil, nil, nil, 2, 1, 0, ty, ks, nds, cur]);
        w.assume(Bus::NpWalkTele, &values);
        w.assume(Bus::NpCloseT, &[nds, 0, 2, cur, ty]);
        let abs = if closed_ok { ty } else { cur };
        let values = w.k(&[2, 1, abs]);
        w.assume(Bus::NpAbsCtor, &values);
        let row = [
            ("t", 0),
            ("j", 0),
            ("slot", 2),
            ("nf", 1),
            ("cty", ty),
            ("cty_r", ty),
            ("crest", ty),
            ("h", 0),
            ("m", 0),
            ("nil", nil),
            ("ks", ks),
            ("nds", nds),
            ("cur", cur),
            ("closed", ty),
        ];
        w.row("np-walk-roottele", &fields(&[&h, &row]));
        w
    };
    build(true).rows.accept(&m);
    build(false).rows.reject(
        &m,
        &format!("{MISSING}NpAbsCtor"),
        Expect::Bus(Bus::NpAbsCtor),
        "roottele at another closed form",
    );
}

// `RootCertAt`.

/// Named row fields.
type RowFields = Vec<(&'static str, u64)>;

/// The block of the controls: member 0 (slot 0, type `Π _, Sort 0`) with one constructor (slot
/// 2, one field, type `Π _ _, Sort 0`, crest `Π _, Sort 0`); states `NpMem`, `NpCtorE`, `NpCrest`
/// and returns the member and constructor row fields.
fn root_block(w: &mut W, holes: u64, with_ctor: bool) -> (RowFields, RowFields) {
    let ty = w.store(&cl::pi(cl::sort0(), cl::sort0()));
    let cty = w.store(&pis(2, cl::sort0()));
    let values = w.k(&[0, 0, 0, 1, ty, ty]);
    w.assume(Bus::NpMem, &values);
    if with_ctor {
        let values = w.k(&[0, 0, 2, 1, cty, cty]);
        w.assume(Bus::NpCtorE, &values);
        let (names, lnil) = (w.names(&[0]), w.rows.levels(&[]));
        let params = w.stores(&[cl::fvar(0, cl::sort0())]);
        let values = w.k(&[names, lnil, params, holes, cty, ty]);
        w.assume(Bus::NpCrest, &values);
    }
    let mem = vec![
        ("slot", 0),
        ("n_idx", 0),
        ("n_ctors", 1),
        ("ty", ty),
        ("ty_r", ty),
    ];
    let ctor = vec![
        ("cslot", 2),
        ("nf", 1),
        ("cty", cty),
        ("cty_r", cty),
        ("crest", ty),
    ];
    (mem, ctor)
}

#[test]
fn rootfuel_rules() {
    let m = Mutations::new();
    let build = |n: u64| {
        let mut w = W::new();
        let nil = w.rows.exprs(&[]);
        let (mem, ctor) = root_block(&mut w, nil, true);
        let crest = ctor[4].1;
        w.assume(Bus::NpDepth, &[crest, 2]);
        w.row(
            "np-walk-rootfuel-nil",
            &fields(&[&[("t", 0)], &mem[..], &[("j", 1), ("n", n)]]),
        );
        let h = hdr(&mut w);
        let step = fields(&[&h, &[("t", 0), ("j", 0), ("n", n)], &ctor, &[("dep", 2)]]);
        w.row("np-walk-rootfuel-step", &step);
        w
    };
    build(1026).rows.accept(&m);
    build(1027).rows.reject(
        &m,
        "exceeds the fuel bound",
        Expect::Bus(Bus::Range12),
        "rootfuel above the constructor's bound",
    );
    let mut w = build(1026);
    w.rows.set("np-walk-rootfuel-nil", 0, "j", 0);
    w.rows.remove("np-walk-rootfuel-step", 0);
    w.rows.reject(
        &m,
        "has a constructor left",
        Expect::Air(air_of(&m, "np-walk-rootfuel-nil")),
        "rootfuel-nil before the last constructor",
    );
}

#[test]
fn rootwalk_rules() {
    let m = Mutations::new();
    let build = |fuel: u64| {
        let mut w = W::new();
        let nil = w.rows.exprs(&[]);
        let (mem, _) = root_block(&mut w, nil, false);
        let h = hdr(&mut w);
        let (cs, nil, lnil) = (w.names(&[2]), w.rows.exprs(&[]), w.rows.levels(&[]));
        w.assume(Bus::NpCtorList, &[0, 1, cs]);
        let values = w.k(&[0, 0, 1026]);
        w.assume(Bus::NpRootFuel, &values);
        let (names, params) = (w.names(&[0]), w.stores(&[cl::fvar(0, cl::sort0())]));
        let values = w.k(&[
            0, fuel, nil, nil, nil, nil, 2, lnil, params, names, nil, cs, 0,
        ]);
        w.assume(Bus::NpWalkCtors, &values);
        let row = fields(&[
            &h,
            &[("t", 0)],
            &mem,
            &[("cs", cs), ("n", fuel), ("h", 0), ("nil", nil)],
        ]);
        w.row("np-walk-rootwalk", &row);
        w.row("np-walk-rootwalkall-nil", &[]);
        w.row("np-walk-rootwalkall-step", &[("t", 0)]);
        w
    };
    build(1026).rows.accept(&m);
    build(1027).rows.reject(
        &m,
        &format!("{MISSING}NpRootFuel"),
        Expect::Bus(Bus::NpRootFuel),
        "rootwalk above its fuel bound",
    );
    let mut w = build(1026);
    w.rows.remove("np-walk-rootwalk", 0);
    w.rows.reject(
        &m,
        &format!("{MISSING}NpRootWalk"),
        Expect::Bus(Bus::NpRootWalk),
        "rootwalkall without the member's walk",
    );
}

/// The `rootloop` rows of the controls' block, and the `root` row; `holes` is the header's hole
/// count.
fn rootloop(w: &mut W, holes: usize, skip: Option<Bus>) {
    let hv = w.store(&cl::fvar(1, cl::sort0()));
    let holes = w.rows.exprs(&vec![hv; holes]);
    let (mem, ctor) = root_block(w, holes, true);
    let h = hdr_with(w, holes);
    let crest = ctor[4].1;
    let (fvs, rest) = (w.stores(&[cl::fvar(2, cl::sort0())]), w.store(&cl::sort0()));
    let state = |w: &mut W, bus: Bus, values: Vec<u64>| {
        if skip != Some(bus) {
            w.assume(bus, &values);
        }
    };
    let values = w.k(&[2]);
    state(w, Bus::NpUniform, values);
    let values = w.k(&[0, 0]);
    state(w, Bus::NpRootTele, values);
    w.assume(Bus::NpOpen, &[crest, 1, 2, fvs, rest]);
    let values = w.k(&[fvs, 3, 0]);
    state(w, Bus::NpSites, values);
    w.row("np-walk-rootloop-nil", &[]);
    let at = [("t", 0), ("j", 0)];
    let step = fields(&[
        &h,
        &mem,
        &at,
        &ctor,
        &[("fvs", fvs), ("rest", rest), ("fuel", 3)],
    ]);
    w.row("np-walk-rootloop-step", &[&step[..], &[("t", 0)]].concat());
    w.row(
        "np-walk-rootloop-next",
        &fields(&[&[("t", 0)], &mem, &[("j", 1)]]),
    );
    let ty_r = mem[4].1;
    let (params, body) = (w.stores(&[cl::fvar(0, cl::sort0())]), w.store(&cl::sort0()));
    w.assume(Bus::NpOpen, &[ty_r, 1, 0, params, body]);
    let values = w.k(&[1]);
    w.assume(Bus::NpHoles, &values);
    w.assume(Bus::NpRootWalkAll, &values);
    let root = fields(&[&h, &mem[..1], &mem[1..], &[("body", body)]]);
    w.row("np-walk-root", &root);
}

#[test]
fn rootloop_and_root() {
    let m = Mutations::new();
    let mut w = W::new();
    rootloop(&mut w, 1, None);
    w.rows.accept(&m);
    // Rejected: the next member before the last constructor.
    let mut w = W::new();
    rootloop(&mut w, 1, None);
    w.rows.set("np-walk-rootloop-next", 0, "j", 0);
    w.rows.reject(
        &m,
        "has a constructor left",
        Expect::Air(air_of(&m, "np-walk-rootloop-next")),
        "rootloop-next early",
    );
    // Rejected: a header with a hole too many.
    let mut w = W::new();
    rootloop(&mut w, 2, None);
    w.rows.reject(
        &m,
        "wrong hole count",
        Expect::Air(air_of(&m, "np-walk-root")),
        "root with an extra hole",
    );
    // Rejected: a constructor whose `nestUniformOk`, `RootTeleAt` or `RootSites` witness
    // is missing.
    for (bus, label) in [
        (Bus::NpUniform, "rootloop-step without uniform"),
        (Bus::NpRootTele, "rootloop-step without its fields"),
        (Bus::NpSites, "rootloop-step without its sites"),
    ] {
        let mut w = W::new();
        rootloop(&mut w, 1, Some(bus));
        w.rows.reject(&m, MISSING, Expect::Bus(bus), label);
    }
}
