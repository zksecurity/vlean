//! Controls of the `infer` rules (`docs/nested-public/infer.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`. Facts of other families (`NpHdr`,
//! `NpLpIn`, `NpLBB`, `NpInst1`, `NpAbs1`, `NpLInst`, the views, `NpCmpAt`) are stated by hand.
use std::collections::BTreeSet;

use vlean_circuit::air::Bus;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/infer.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-infer-lams-nil",
    "np-infer-lams-cons",
    "np-infer-lams",
    "np-infer-sort",
    "np-infer-fvar",
    "np-infer-const",
    "np-infer-app",
    "np-infer-pi",
    "np-infer-lam",
    "np-infer-let",
    "np-infer-nat",
    "np-infer-string",
    "np-infer-spine-nil",
    "np-infer-spine-cons",
    "np-infer-hr-refl",
    "np-infer-hr-beta",
    "np-infer-hr-zeta",
    "np-infer-hr-app",
    "np-infer-hr-trans",
    "np-infer-inert-sort",
    "np-infer-inert-pi",
    "np-infer-inert-lam",
    "np-infer-inert-fvar",
    "np-infer-inert-family",
    "np-infer-inert-const",
    "np-infer-hn",
    "np-infer-rigid-pi",
    "np-infer-rigid-fvar",
    "np-infer-rigid-family",
    "np-infer-def-stop",
    "np-infer-def-delta",
    "np-infer-norm-hn",
    "np-infer-norm-def",
    "np-infer-nph-sort",
    "np-infer-nph-pi",
    "np-infer-nph-lit",
    "np-infer-nph-fvar",
    "np-infer-nph-const",
    "np-infer-nph-app",
    "np-infer-nph-lam",
    "np-infer-nph-let",
    "np-infer-nph-bvar",
    "np-infer-nph-proj",
    "np-infer-ends-sort",
    "np-infer-ends-pi",
    "np-infer-ends-other",
];

/// The key's `first` in every control.
pub(super) const FIRST: u64 = 3;

/// A row set keyed by `K = ([], FIRST)`, with builders of honest derivations. Rows and stated
/// facts are added once each.
pub(super) struct Np {
    pub(super) rows: Rows,
    pub(super) block: u64,
    rows_added: BTreeSet<String>,
    assumed: BTreeSet<(String, Vec<u64>)>,
}

/// The bundle fields `b` and `ps = ps(b)`.
pub(super) fn bundle(b: u64) -> [(&'static str, u64); 2] {
    [("b", b), ("ps", u64::from(b >= 3))]
}

impl Np {
    pub(super) fn new() -> Self {
        Self::over(Rows::new())
    }

    /// Over a certificate with the inductive slot `Nat`, returned too.
    pub(super) fn with_nat() -> (Self, u64) {
        let cert = emit(INDUCTIVES, &["Nat"]);
        let nat = nested::slot_named(&cert, "Nat") as u64;
        (Self::over(Rows::from_certificate(cert)), nat)
    }

    fn over(mut rows: Rows) -> Self {
        let block = rows.exprs(&[]);
        Self {
            rows,
            block,
            rows_added: BTreeSet::new(),
            assumed: BTreeSet::new(),
        }
    }

    /// The key fields `block` and `first`.
    pub(super) fn k(&self) -> [(&'static str, u64); 2] {
        [("block", self.block), ("first", FIRST)]
    }

    /// Add a row once.
    pub(super) fn row(&mut self, rule: &str, fields: &[(&str, u64)]) {
        if self.rows_added.insert(format!("{rule}{fields:?}")) {
            self.rows.row(rule, fields);
        }
    }

    /// Add a keyed row once: `fields` after `block` and `first`.
    pub(super) fn row_k(&mut self, rule: &str, fields: &[(&str, u64)]) {
        let fields = [&self.k()[..], fields].concat();
        self.row(rule, &fields);
    }

    /// State a fact of another family once, unless [`without`] leaves `bus` out.
    pub(super) fn assume(&mut self, bus: Bus, values: &[u64]) {
        if SKIP.with(|skip| skip.borrow().contains(&bus)) {
            return;
        }
        if self.assumed.insert((format!("{bus:?}"), values.to_vec())) {
            self.rows.assume(bus, values);
        }
    }

    /// State a keyed fact once: `values` after `block` and `first`.
    pub(super) fn assume_k(&mut self, bus: Bus, values: &[u64]) {
        let values = [&[self.block, FIRST], values].concat();
        self.assume(bus, &values);
    }

    /// The header (`nu = 1`, `L = 1`: `formals` are the raw parameter 1, `recursorFormals` the
    /// parameters 0 and 1), stated by hand; its fields for a row.
    pub(super) fn header(&mut self) -> Vec<(&'static str, u64)> {
        let sort = self.rows.zero();
        let fields = vec![
            ("q", 1),
            ("nu", 1),
            ("n_p", 0),
            ("large", 1),
            ("k", 1),
            ("n_recs", 1),
            ("n_aux", 0),
            ("n_slots", 0),
            ("n_cls", 1),
            ("n_minors", 0),
            ("n_rules_tot", 0),
            ("n_tbls", 0),
            ("rec_prefix", 0),
            ("sort", sort),
            ("is_prop", 0),
            ("recursive", 0),
        ];
        let values: Vec<_> = fields.iter().map(|&(_, v)| v).collect();
        self.assume_k(Bus::NpHdr, &values);
        fields
    }

    /// Rows deriving `Spine(e) = (head, args)`; returns `head`, the argument list and its id.
    pub(super) fn spine(&mut self, e: u64) -> (u64, Vec<u64>, u64) {
        if let ExprNode::App { function, argument } = self.rows.expr(e).node {
            let (head, mut args, prefix) = self.spine(function);
            args.push(argument);
            let all = self.rows.exprs(&args);
            let fields = [("e", e), ("f", function), ("a", argument), ("h", head)];
            self.row(
                "spine-app",
                &[&fields[..], &[("as", prefix), ("as_prime", all)]].concat(),
            );
            (head, args, all)
        } else {
            let nil = self.rows.exprs(&[]);
            self.row("spine-head", &[("e", e), ("as", nil)]);
            (e, Vec::new(), nil)
        }
    }

    /// Rows deriving `Get(entries, i)`; returns the array.
    pub(super) fn get(&mut self, entries: &[u64], i: usize) -> u64 {
        let a = self.rows.exprs(entries);
        let p = self.rows.exprs(&entries[..entries.len() - 1]);
        let fields = [("a", a), ("p", p), ("e", entries[i]), ("i", i as u64)];
        if i + 1 == entries.len() {
            self.row("get-last", &fields);
        } else {
            let tail = entries[entries.len() - 1];
            self.row("get-prev", &[&fields[..], &[("tail", tail)]].concat());
            self.get(&entries[..entries.len() - 1], i);
        }
        a
    }

    /// Rows deriving `Apps(f, entries)`; returns the array and the application.
    pub(super) fn apps(&mut self, f: u64, entries: &[u64]) -> (u64, u64) {
        let xs = self.rows.exprs(entries);
        let Some((&x, prefix)) = entries.split_last() else {
            self.row("apps-nil", &[("f", f), ("xs", xs)]);
            return (xs, f);
        };
        let (p, g) = self.apps(f, prefix);
        let out = self.rows.app(g, x);
        let fields = [
            ("f", f),
            ("xs", xs),
            ("p", p),
            ("x", x),
            ("g", g),
            ("out", out),
        ];
        self.row("apps-snoc", &fields);
        (xs, out)
    }

    /// `InferAt d (.sort u) (.sort (.succ u))`; returns the type.
    pub(super) fn infer_sort(&mut self, b: u64, h: u64, d: u64, e: u64) -> u64 {
        let ExprNode::Sort { level } = self.rows.expr(e).node else {
            panic!("not a sort")
        };
        let su = self.rows.succ(level);
        let ty = self.rows.sort(su);
        let fields = [("b", b), ("h", h), ("d", d), ("e", e), ("ty", ty)];
        self.row_k(
            "np-infer-sort",
            &[&fields[..], &[("u", level), ("su", su)]].concat(),
        );
        ty
    }

    /// `InferAt d (.fvar i ty) ty`; returns the type.
    pub(super) fn infer_fvar(&mut self, b: u64, h: u64, d: u64, e: u64) -> u64 {
        let ExprNode::Fvar { level, ty } = self.rows.expr(e).node else {
            panic!("not a free variable")
        };
        let fields = [
            ("b", b),
            ("h", h),
            ("d", d),
            ("e", e),
            ("ty", ty),
            ("i", level),
        ];
        self.row_k("np-infer-fvar", &fields);
        ty
    }

    /// `HeadReduction e e` at height `h`.
    pub(super) fn refl(&mut self, h: u64, e: u64) {
        self.row("np-infer-hr-refl", &[("h", h), ("e", e)]);
    }

    /// An inert or rigid row `rule` on `e` with its header. The `occur` facts are stated as their
    /// rules would give them: `NpLpIn(e, ps = 0 ? 1 : 0, 2)` when every level parameter of `e` is
    /// in that range, and for a rigid row `NpLBB(e, 0)` when `e` has no loose bound variable.
    pub(super) fn head(&mut self, rule: &str, s: u64, ps: u64, e: u64, extra: &[(&str, u64)]) {
        let header = self.header();
        let lo = u64::from(ps == 0);
        let mut params = Vec::new();
        level_params(&self.rows, e, &mut params);
        if params.iter().all(|p| (lo..2).contains(p)) {
            self.assume(Bus::NpLpIn, &[e, lo, 2]);
        }
        if rule.starts_with("np-infer-rigid-") && self.rows.expr(e).lbr == 0 {
            self.assume(Bus::NpLBB, &[e, 0]);
        }
        let fields = [&[("s", s), ("ps", ps), ("e", e)][..], &header, extra].concat();
        self.row_k(rule, &fields);
    }

    /// `HeadNormalAt stage ps e e` at height 1 for a sort, `∀` or `λ`: `refl` and the inert row.
    pub(super) fn hn_self(&mut self, s: u64, ps: u64, e: u64) {
        let rule = match self.rows.expr(e).node {
            ExprNode::Sort { .. } => "np-infer-inert-sort",
            ExprNode::Pi { .. } => "np-infer-inert-pi",
            ExprNode::Lam { .. } => "np-infer-inert-lam",
            ref node => panic!("{node:?} is not a sort, a pi or a lambda"),
        };
        self.head(rule, s, ps, e, &[]);
        self.refl(0, e);
        let fields = [
            ("s", s),
            ("ps", ps),
            ("h", 1),
            ("e", e),
            ("nf", e),
            ("h_r", 0),
        ];
        self.row_k("np-infer-hn", &fields);
    }

    /// Rows deriving `endsInSort e = res`; returns `res`.
    pub(super) fn ends(&mut self, e: u64) -> u64 {
        match self.rows.expr(e).node {
            ExprNode::Sort { .. } => {
                self.row("np-infer-ends-sort", &[("e", e)]);
                1
            }
            ExprNode::Pi { domain, body } => {
                let res = self.ends(body);
                let fields = [("e", e), ("t", domain), ("body", body), ("res", res)];
                self.row("np-infer-ends-pi", &fields);
                res
            }
            _ => {
                self.row("np-infer-ends-other", &[("e", e)]);
                0
            }
        }
    }

    /// Rows deriving `nonProofHead view(b) e = res` for a term without constants; returns `res`.
    pub(super) fn nph(&mut self, b: u64, e: u64) -> u64 {
        let base = [("b", b), ("e", e)];
        let (rule, extra, res) = match self.rows.expr(e).node.clone() {
            ExprNode::Sort { .. } => ("np-infer-nph-sort", vec![], 1),
            ExprNode::Pi { .. } => ("np-infer-nph-pi", vec![], 1),
            ExprNode::Nat { .. } | ExprNode::Str { .. } => ("np-infer-nph-lit", vec![], 1),
            ExprNode::Bvar { .. } => ("np-infer-nph-bvar", vec![], 0),
            ExprNode::Proj { .. } => ("np-infer-nph-proj", vec![], 0),
            ExprNode::Fvar { level, ty } => {
                let res = self.ends(ty);
                (
                    "np-infer-nph-fvar",
                    vec![("i", level), ("t", ty), ("res", res)],
                    res,
                )
            }
            ExprNode::App { function, argument } => {
                let res = self.nph(b, function);
                let extra = vec![("f", function), ("a", argument), ("res", res)];
                ("np-infer-nph-app", extra, res)
            }
            ExprNode::Lam { domain, body } => {
                let res = self.nph(b, body);
                let extra = vec![("t", domain), ("body", body), ("res", res)];
                ("np-infer-nph-lam", extra, res)
            }
            ExprNode::Let { ty, value, body } => {
                let res = self.nph(b, body);
                let extra = vec![("t", ty), ("v", value), ("body", body), ("res", res)];
                ("np-infer-nph-let", extra, res)
            }
            ExprNode::Const { .. } => panic!("constants need a stated view entry"),
        };
        self.row_k(rule, &[&base[..], &extra].concat());
        res
    }
}

std::thread_local! {
    /// The buses whose stated facts [`Np::assume`] leaves out, set by [`without`].
    static SKIP: std::cell::RefCell<Vec<Bus>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The rows `build` makes, with every fact of `bus` left unstated.
fn without(bus: Bus, build: impl FnOnce() -> Np) -> Np {
    SKIP.with(|skip| skip.borrow_mut().push(bus));
    let np = build();
    SKIP.with(|skip| skip.borrow_mut().clear());
    np
}

/// The node with id `id` of a store.
fn node_of<T>(store: &vlean_cert::Store<T>, id: u64) -> &T {
    &store
        .rows
        .iter()
        .find(|row| row.id(store.providers) == Some(id))
        .unwrap()
        .node
}

/// The raw level parameters of the level `l`.
fn level_params_of(rows: &Rows, l: u64, out: &mut Vec<u64>) {
    match node_of(&rows.certificate().stores.levels, l).node {
        LevelNode::Zero => (),
        LevelNode::Param { index } => out.push(index),
        LevelNode::Succ { level } => level_params_of(rows, level, out),
        LevelNode::Max { left, right } | LevelNode::Imax { left, right } => {
            level_params_of(rows, left, out);
            level_params_of(rows, right, out);
        }
    }
}

/// The raw level parameters of the expression `e`.
fn level_params(rows: &Rows, e: u64, out: &mut Vec<u64>) {
    match rows.expr(e).node.clone() {
        ExprNode::Sort { level } => level_params_of(rows, level, out),
        ExprNode::Const { levels, .. } => {
            let mut array = levels;
            let store = &rows.certificate().stores.level_arrays;
            while let vlean_cert::ArrayNode::Snoc { prefix, entry } = node_of(store, array).node {
                level_params_of(rows, entry, out);
                array = prefix;
            }
        }
        ExprNode::Fvar { ty, .. } => level_params(rows, ty, out),
        ExprNode::App { function, argument } => {
            level_params(rows, function, out);
            level_params(rows, argument, out);
        }
        ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
            level_params(rows, domain, out);
            level_params(rows, body, out);
        }
        ExprNode::Let { ty, value, body } => {
            for child in [ty, value, body] {
                level_params(rows, child, out);
            }
        }
        ExprNode::Proj { target, .. } => level_params(rows, target, out),
        ExprNode::Bvar { .. } | ExprNode::Nat { .. } | ExprNode::Str { .. } => (),
    }
}

fn shape(m: &Mutations, rule: &str) -> Expect {
    Expect::Air(air_of(m, rule))
}

const SHAPE: &str = "shape mismatch";
const BELOW: &str = "height not below";

fn missing(bus: &str) -> String {
    format!("missing structural premise NestedPublic({bus}(")
}

#[test]
fn infer_sort() {
    let m = Mutations::new();
    let mut np = Np::new();
    let e = np.rows.sort_zero();
    np.infer_sort(0, 0, 0, e);
    np.rows.accept(&m);
    // Rejected: `Sort 0 : Sort 0`.
    let mut np = Np::new();
    let (e, zero) = (np.rows.sort_zero(), np.rows.zero());
    let one = np.rows.succ(zero);
    let fields = [
        ("b", 0),
        ("h", 0),
        ("d", 0),
        ("e", e),
        ("ty", e),
        ("u", zero),
    ];
    np.row_k("np-infer-sort", &[&fields[..], &[("su", one)]].concat());
    np.rows
        .reject(&m, SHAPE, shape(&m, "np-infer-sort"), "sort in itself");
}

#[test]
fn infer_fvar() {
    let m = Mutations::new();
    let mut np = Np::new();
    let ty = np.rows.sort_zero();
    let e = np.rows.fvar(0, ty);
    np.infer_fvar(0, 0, 1, e);
    np.rows.accept(&m);
    // Rejected: the variable is not in scope at depth 0.
    let mut np = Np::new();
    let ty = np.rows.sort_zero();
    let e = np.rows.fvar(0, ty);
    np.infer_fvar(0, 0, 0, e);
    np.rows.reject(
        &m,
        "out of scope",
        Expect::Bus(Bus::Range12),
        "fvar out of scope",
    );
}

/// `InferAt.const` on `Nat` with a stated view entry of type `T` at level `lvl`, in bundle `b`.
fn infer_const_rows(b: u64, lvl: u64) -> Np {
    let (mut np, nat) = Np::with_nat();
    let us = np.rows.levels(&[]);
    let e = np.rows.cnst(nat, us);
    let zero = np.rows.zero();
    let one = np.rows.succ(zero);
    let t = np.rows.sort(one);
    np.assume_k(Bus::NpViewAny, &[lvl, nat, 0, t]);
    np.assume(Bus::NpLInst, &[t, us, t]);
    let fields = [
        ("h", 0),
        ("d", 0),
        ("e", e),
        ("ty", t),
        ("c", nat),
        ("us", us),
    ];
    let view = [("lvl", lvl), ("arity", 0), ("type", t)];
    np.row_k("np-infer-const", &[&bundle(b)[..], &fields, &view].concat());
    np
}

#[test]
fn infer_const() {
    let m = Mutations::new();
    infer_const_rows(1, 0).rows.accept(&m);
    infer_const_rows(4, 3).rows.accept(&m);
    // Rejected: an entry of the formers' view (level 1) read in the source view (bundle 0).
    infer_const_rows(0, 1).rows.reject(
        &m,
        "later view",
        Expect::Bus(Bus::Range12),
        "const from a later view",
    );
}

/// `InferAt.app` on `f a` with `f : Sort 0 → Sort 0` and `a : Sort 0` at depth 2; the function's
/// premise is read at height `h_f`, and its row is derived at `h_row`.
fn infer_app_rows(h_f: u64, h_row: u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let pi = np.rows.pi(s0, s0);
    let f = np.rows.fvar(0, pi);
    let a = np.rows.fvar(1, s0);
    let e = np.rows.app(f, a);
    np.infer_fvar(0, h_row, 2, f);
    np.infer_fvar(0, 0, 2, a);
    np.assume_k(Bus::NpHN, &[0, 0, 0, pi, pi]);
    np.assume_k(Bus::NpCmpAt, &[0, 2, s0, s0]);
    np.assume(Bus::NpInst1, &[s0, a, 0, s0]);
    let fields = [("h", 1), ("d", 2), ("e", e), ("ty", s0), ("f", f), ("a", a)];
    let parts = [
        ("tf", pi),
        ("pi", pi),
        ("dom", s0),
        ("body", s0),
        ("ta", s0),
    ];
    let heights = [("h_f", h_f), ("h_n", 0), ("h_a", 0)];
    np.row_k(
        "np-infer-app",
        &[&bundle(0)[..], &fields, &parts, &heights].concat(),
    );
    np
}

#[test]
fn infer_app() {
    let m = Mutations::new();
    infer_app_rows(0, 0).rows.accept(&m);
    // Rejected: the function's type is read at the row's own height.
    infer_app_rows(1, 1).rows.reject(
        &m,
        BELOW,
        Expect::Bus(Bus::Range12),
        "app premise not below",
    );
}

/// `InferAt.pi` on `Sort 0 → Sort 0` at depth 0; the range is typed at depth `range_d`.
fn infer_pi_rows(range_d: u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let e = np.rows.pi(s0, s0);
    let s1 = np.infer_sort(0, 0, 0, s0);
    np.infer_sort(0, 0, range_d, s0);
    let x = np.rows.fvar(0, s0);
    np.assume_k(Bus::NpHN, &[0, 0, 0, s1, s1]);
    np.assume(Bus::NpInst1, &[s0, x, 0, s0]);
    let zero = np.rows.zero();
    let one = np.rows.succ(zero);
    let m = np.rows.imax(one, one);
    let ty = np.rows.sort(m);
    let fields = [
        ("h", 1),
        ("d", 0),
        ("e", e),
        ("ty", ty),
        ("dom", s0),
        ("body", s0),
    ];
    let parts = [
        ("td", s1),
        ("su", s1),
        ("u", one),
        ("x", x),
        ("opened", s0),
        ("tr", s1),
        ("sv", s1),
        ("v", one),
        ("m", m),
    ];
    let heights = [("h_d", 0), ("h_dn", 0), ("h_r", 0), ("h_rn", 0)];
    np.row_k(
        "np-infer-pi",
        &[&bundle(0)[..], &fields, &parts, &heights].concat(),
    );
    np
}

#[test]
fn infer_pi() {
    let m = Mutations::new();
    infer_pi_rows(1).rows.accept(&m);
    // Rejected: the range is typed at the binder's own depth, not `d + 1`.
    infer_pi_rows(0).rows.reject(
        &m,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "pi range at d",
    );
}

/// `InferAt.lam` on `λ _ : Sort 0. bvar 0` at depth 0, with the abstraction stated as `closed`.
fn infer_lam_rows(closed: impl Fn(&mut Rows) -> u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let e = np.rows.lam(s0, b0);
    let s1 = np.infer_sort(0, 0, 0, s0);
    let x = np.rows.fvar(0, s0);
    np.infer_fvar(0, 0, 1, x);
    np.hn_self(0, 0, s1);
    np.assume(Bus::NpInst1, &[b0, x, 0, x]);
    np.assume(Bus::NpAbs1, &[s0, 0, 0, s0]);
    let closed = closed(&mut np.rows);
    let ty = np.rows.pi(s0, closed);
    let fields = [
        ("h", 2),
        ("d", 0),
        ("e", e),
        ("ty", ty),
        ("dom", s0),
        ("body", b0),
    ];
    let parts = [
        ("td", s1),
        ("su", s1),
        ("x", x),
        ("opened", x),
        ("tb", s0),
        ("closed", closed),
    ];
    let heights = [("h_d", 0), ("h_dn", 1), ("h_r", 0)];
    np.row_k(
        "np-infer-lam",
        &[&bundle(0)[..], &fields, &parts, &heights].concat(),
    );
    np
}

#[test]
fn infer_lam() {
    let m = Mutations::new();
    infer_lam_rows(|rows| rows.sort_zero()).rows.accept(&m);
    // Rejected: the body type is claimed to depend on the bound variable.
    infer_lam_rows(|rows| rows.bvar(0)).rows.reject(
        &m,
        &missing("NpAbs1"),
        Expect::Bus(Bus::NpAbs1),
        "lam with a wrong abstraction",
    );
}

/// `InferAt.letE` on `let _ : Sort 0 := x; bvar 0` at depth 1, `x = fvar 0 (Sort 0)`; with or
/// without the stated comparison of the value's type with the annotation.
fn infer_let_rows(compare: bool) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let x = np.rows.fvar(0, s0);
    let b0 = np.rows.bvar(0);
    let e = np.rows.let_(s0, x, b0);
    let s1 = np.infer_sort(0, 0, 1, s0);
    np.infer_fvar(0, 0, 1, x);
    np.assume_k(Bus::NpHN, &[0, 0, 0, s1, s1]);
    if compare {
        np.assume_k(Bus::NpCmpAt, &[0, 1, s0, s0]);
    }
    np.assume(Bus::NpInst1, &[b0, x, 0, x]);
    let fields = [
        ("h", 1),
        ("d", 1),
        ("e", e),
        ("ty", s0),
        ("t", s0),
        ("v", x),
    ];
    let parts = [
        ("body", b0),
        ("tt", s1),
        ("su", s1),
        ("tv", s0),
        ("opened", x),
    ];
    let heights = [("h_t", 0), ("h_tn", 0), ("h_v", 0), ("h_b", 0)];
    np.row_k(
        "np-infer-let",
        &[&bundle(0)[..], &fields, &parts, &heights].concat(),
    );
    np
}

#[test]
fn infer_let() {
    let m = Mutations::new();
    infer_let_rows(true).rows.accept(&m);
    // Rejected: no comparison of the value's type with the annotation.
    infer_let_rows(false).rows.reject(
        &m,
        &missing("NpCmpAt"),
        Expect::Bus(Bus::NpCmpAt),
        "let without its comparison",
    );
}

/// `InferAt.nat` (`string = false`) or `InferAt.string` on a literal of the given kind, typed by
/// `Nat`'s slot with literal support code `code`, the constant at `levels` levels.
fn infer_lit_rows(string: bool, literal_string: bool, code: u64, levels: usize) -> Np {
    let (mut np, nat) = Np::with_nat();
    let e = if literal_string {
        np.rows.node(ExprNode::Str { value: "ab".into() })
    } else {
        np.rows.nat(7)
    };
    let zero = np.rows.zero();
    let us = np.rows.levels(&vec![zero; levels]);
    let ty = np.rows.cnst(nat, us);
    np.assume_k(Bus::NpLit, &[code, nat]);
    let fields = [("b", 0), ("h", 0), ("d", 0), ("e", e), ("ty", ty)];
    let rule = if string {
        "np-infer-string"
    } else {
        "np-infer-nat"
    };
    np.row_k(rule, &[&fields[..], &[("slot", nat), ("us", us)]].concat());
    np
}

#[test]
fn infer_nat() {
    let m = Mutations::new();
    infer_lit_rows(false, false, 0, 0).rows.accept(&m);
    // Rejected: the slot's literal support is the string package.
    infer_lit_rows(false, false, 1, 0).rows.reject(
        &m,
        &missing("NpLit"),
        Expect::Bus(Bus::NpLit),
        "nat with string support",
    ); // Rejected: the numeral's type constant carries a level.
    infer_lit_rows(false, false, 0, 1).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-nat"),
        "nat typed at a level",
    );
}

/// `natBounded value`: a numeral over the bound (`NAT_MAX_WORDS` = 2^24 words) is too large to
/// build here, so this control checks the other half. The `np-infer-nat` row demands
/// `NatBounded(e)`, which the literal AIR provides only for a numeral within the bound
/// (`literal.rs:85–87`); without that provider the lookup is unbalanced.
#[test]
fn infer_nat_reads_the_literal_bound() {
    let m = Mutations::new();
    let rows = infer_lit_rows(false, false, 0, 0).rows;
    let mut traces = rows.accept(&m);
    let id = *super::harness::cell(&m, &mut traces, "np-infer-nat", 0, "e");
    let (air, _) = m.circuit.locate("np-infer-nat").unwrap();
    let mut only = vec![None; traces.len()];
    only[air] = traces[air].take();
    let lookups = vlean_prove::kernel::interactions::collect_lookups(&m.vk, &only);
    let demand = lookups.get(&(Bus::NatBounded.index(), vec![id])).copied();
    assert!(
        demand.is_some_and(|count| count != F::ZERO),
        "no NatBounded(e) lookup"
    );
}

#[test]
fn infer_string() {
    let m = Mutations::new();
    infer_lit_rows(true, true, 1, 0).rows.accept(&m);
    // Rejected: a numeral typed by the string rule.
    infer_lit_rows(true, false, 1, 0).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-string"),
        "string rule on a numeral",
    );
}

#[test]
fn spine_nil() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let args = np.rows.exprs(&[s0]);
    let fields = [("b", 0), ("h", 0), ("d", 0), ("ty", s0), ("args", args)];
    np.row_k("np-infer-spine-nil", &[&fields[..], &[("j", 1)]].concat());
    np.rows.accept(&m);
    // Rejected: one argument is left at `j = 0`.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let args = np.rows.exprs(&[s0]);
    let fields = [("b", 0), ("h", 0), ("d", 0), ("ty", s0), ("args", args)];
    np.row_k("np-infer-spine-nil", &[&fields[..], &[("j", 0)]].concat());
    np.rows.reject(
        &m,
        "arguments left",
        Expect::Bus(Bus::Range12),
        "spine nil with an argument",
    );
}

/// `SpineAt.cons` of `[a]` against the telescope `ty`, `a = fvar 0 (Sort 0)` at depth 1.
fn spine_cons_rows(pi: bool) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let ty = if pi { np.rows.pi(s0, s0) } else { s0 };
    let a = np.rows.fvar(0, s0);
    let args = np.get(&[a], 0);
    np.infer_fvar(0, 0, 1, a);
    np.assume_k(Bus::NpCmpAt, &[0, 1, s0, s0]);
    np.assume(Bus::NpInst1, &[s0, a, 0, s0]);
    let rest = [("b", 0), ("h", 0), ("d", 1), ("ty", s0), ("args", args)];
    np.row_k("np-infer-spine-nil", &[&rest[..], &[("j", 1)]].concat());
    let fields = [
        ("b", 0),
        ("h", 1),
        ("d", 1),
        ("ty", ty),
        ("args", args),
        ("j", 0),
    ];
    let parts = [
        ("dom", s0),
        ("body", s0),
        ("a", a),
        ("ta", s0),
        ("opened", s0),
    ];
    np.row_k(
        "np-infer-spine-cons",
        &[&fields[..], &parts, &[("h_a", 0), ("h_r", 0)]].concat(),
    );
    np
}

#[test]
fn spine_cons() {
    let m = Mutations::new();
    spine_cons_rows(true).rows.accept(&m);
    // Rejected: an argument against a telescope that is not a `∀`.
    spine_cons_rows(false).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-spine-cons"),
        "spine cons on a sort",
    );
}

#[test]
fn hr_refl() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.refl(0, s0);
    np.rows.accept(&m);
    // Rejected: `refl` relates a term only to itself, so `trans` cannot read `Sort 0 ⇝ x` from
    // the `refl` rows of `Sort 0` and `x`.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let x = fvar0(&mut np.rows);
    np.refl(0, s0);
    np.refl(0, x);
    let fields = [
        ("h", 1),
        ("e", s0),
        ("m", x),
        ("e2", x),
        ("h_1", 0),
        ("h_2", 0),
    ];
    np.row("np-infer-hr-trans", &fields);
    np.rows.reject(
        &m,
        &missing("NpHR"),
        Expect::Bus(Bus::NpHR),
        "refl between two terms",
    );
}

/// `(λ _ : Sort 0. bvar 0) a`, or `a a` when `redex` is false, and `a = fvar 0 (Sort 0)`.
fn redex(np: &mut Np, redex: bool) -> (u64, u64, u64) {
    let s0 = np.rows.sort_zero();
    let a = np.rows.fvar(0, s0);
    let b0 = np.rows.bvar(0);
    let l = if redex { np.rows.lam(s0, b0) } else { a };
    (np.rows.app(l, a), l, a)
}

fn hr_beta_rows(is_redex: bool) -> Np {
    let mut np = Np::new();
    let (e, l, a) = redex(&mut np, is_redex);
    let (s0, b0) = (np.rows.sort_zero(), np.rows.bvar(0));
    np.assume(Bus::NpInst1, &[b0, a, 0, a]);
    let fields = [
        ("h", 0),
        ("e", e),
        ("e2", a),
        ("l", l),
        ("t", s0),
        ("body", b0),
    ];
    np.row("np-infer-hr-beta", &[&fields[..], &[("a", a)]].concat());
    np
}

#[test]
fn hr_beta() {
    let m = Mutations::new();
    hr_beta_rows(true).rows.accept(&m);
    // Rejected: the function is not a `λ`.
    hr_beta_rows(false).rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-hr-beta"),
        "beta without a lambda",
    );
}

fn hr_zeta_rows(e2: impl Fn(&mut Rows) -> u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let a = np.rows.fvar(0, s0);
    let b0 = np.rows.bvar(0);
    let e = np.rows.let_(s0, a, b0);
    let e2 = e2(&mut np.rows);
    if e2 == a {
        np.assume(Bus::NpInst1, &[b0, a, 0, a]);
    }
    let fields = [
        ("h", 0),
        ("e", e),
        ("e2", e2),
        ("t", s0),
        ("v", a),
        ("body", b0),
    ];
    np.row("np-infer-hr-zeta", &fields);
    np
}

#[test]
fn hr_zeta() {
    let m = Mutations::new();
    hr_zeta_rows(|rows| {
        let s0 = rows.sort_zero();
        rows.fvar(0, s0)
    })
    .rows
    .accept(&m);
    // Rejected: the body is not instantiated with the value.
    hr_zeta_rows(|rows| rows.sort_zero()).rows.reject(
        &m,
        &missing("NpInst1"),
        Expect::Bus(Bus::NpInst1),
        "zeta to another term",
    );
}

/// `HeadReduction (r a) (a a)` from the beta step `r ⇝ a`, with `r` the redex of [`redex`]
/// derived at height `h_beta` and read at `h_f`.
fn hr_app_rows(h_f: u64, h_beta: u64) -> Np {
    let mut np = Np::new();
    let (r, l, a) = redex(&mut np, true);
    let (s0, b0) = (np.rows.sort_zero(), np.rows.bvar(0));
    np.assume(Bus::NpInst1, &[b0, a, 0, a]);
    let fields = [
        ("h", h_beta),
        ("e", r),
        ("e2", a),
        ("l", l),
        ("t", s0),
        ("body", b0),
    ];
    np.row("np-infer-hr-beta", &[&fields[..], &[("a", a)]].concat());
    let (e, e2) = (np.rows.app(r, a), np.rows.app(a, a));
    let fields = [("h", 1), ("e", e), ("e2", e2), ("f", r), ("g", a), ("a", a)];
    np.row("np-infer-hr-app", &[&fields[..], &[("h_f", h_f)]].concat());
    np
}

#[test]
fn hr_app() {
    let m = Mutations::new();
    hr_app_rows(0, 0).rows.accept(&m);
    // Rejected: the function's step is read at the row's own height.
    hr_app_rows(1, 1)
        .rows
        .reject(&m, BELOW, Expect::Bus(Bus::Range12), "app step not below");
}

/// `HeadReduction r a` as the beta step followed by `refl a` at height `h_2`.
fn hr_trans_rows(h_2: u64) -> Np {
    let mut np = Np::new();
    let (r, l, a) = redex(&mut np, true);
    let (s0, b0) = (np.rows.sort_zero(), np.rows.bvar(0));
    np.assume(Bus::NpInst1, &[b0, a, 0, a]);
    let fields = [
        ("h", 0),
        ("e", r),
        ("e2", a),
        ("l", l),
        ("t", s0),
        ("body", b0),
    ];
    np.row("np-infer-hr-beta", &[&fields[..], &[("a", a)]].concat());
    np.refl(h_2, a);
    let fields = [("h", 1), ("e", r), ("m", a), ("e2", a), ("h_1", 0)];
    np.row(
        "np-infer-hr-trans",
        &[&fields[..], &[("h_2", h_2)]].concat(),
    );
    np
}

#[test]
fn hr_trans() {
    let m = Mutations::new();
    hr_trans_rows(0).rows.accept(&m);
    // Rejected: the second step is read at the row's own height.
    hr_trans_rows(1)
        .rows
        .reject(&m, BELOW, Expect::Bus(Bus::Range12), "trans step not below");
}

#[test]
fn inert_sort() {
    let m = Mutations::new();
    // Accepted: `Sort (param 1)` under `formals` (`ps = 0`) and `Sort (param 0)` under
    // `recursorFormals` (`ps = 1`).
    let mut np = Np::new();
    let (p0, p1) = (np.rows.param(0), np.rows.param(1));
    let (e0, e1) = (np.rows.sort(p0), np.rows.sort(p1));
    np.head("np-infer-inert-sort", 0, 0, e1, &[]);
    np.head("np-infer-inert-sort", 3, 1, e0, &[]);
    np.rows.accept(&m);
    // Rejected: `param 2` is no name of either list.
    let mut np = Np::new();
    let p2 = np.rows.param(2);
    let e = np.rows.sort(p2);
    np.head("np-infer-inert-sort", 3, 1, e, &[]);
    np.rows.reject(
        &m,
        &missing("NpLpIn"),
        Expect::Bus(Bus::NpLpIn),
        "inert sort above ps",
    );
    // Rejected: `param 0` is a name of `recursorFormals` but not of `formals` (`ps = 0` reads the
    // range from `L = 1`).
    let mut np = Np::new();
    let p0 = np.rows.param(0);
    let e = np.rows.sort(p0);
    np.assume(Bus::NpLpIn, &[e, 0, 2]);
    np.head("np-infer-inert-sort", 0, 0, e, &[]);
    np.rows.reject(
        &m,
        &missing("NpLpIn"),
        Expect::Bus(Bus::NpLpIn),
        "inert sort below formals",
    );
}

#[test]
fn inert_pi() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let e = np.rows.pi(s0, s0);
    np.head("np-infer-inert-pi", 0, 1, e, &[]);
    np.rows.accept(&m);
    // Rejected: a sort read as a `∀`.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.head("np-infer-inert-pi", 0, 1, s0, &[]);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-inert-pi"),
        "inert pi on a sort",
    );
}

#[test]
fn inert_lam() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let e = np.rows.lam(s0, b0);
    np.head("np-infer-inert-lam", 0, 0, e, &[]);
    np.rows.accept(&m);
    // Rejected: under `formals`, without the lower bound on the level parameters.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let e = np.rows.lam(s0, b0);
    let header = np.header();
    let fields = [&[("s", 0), ("ps", 0), ("e", e)][..], &header].concat();
    np.row_k("np-infer-inert-lam", &fields);
    np.rows.reject(
        &m,
        &missing("NpLpIn"),
        Expect::Bus(Bus::NpLpIn),
        "inert lam without its lower bound",
    );
}

/// An inert or rigid row `rule` on `head s0` through its spine.
fn spine_head_rows(rule: &str, head: impl Fn(&mut Rows) -> u64, arg_bvar: bool) -> Np {
    let mut np = Np::new();
    let head = head(&mut np.rows);
    let arg = if arg_bvar {
        np.rows.bvar(0)
    } else {
        np.rows.sort_zero()
    };
    let e = np.rows.app(head, arg);
    let (head, _, args) = np.spine(e);
    np.head(rule, 0, 1, e, &[("head", head), ("args", args)]);
    np
}

fn fvar0(rows: &mut Rows) -> u64 {
    let s0 = rows.sort_zero();
    rows.fvar(0, s0)
}

#[test]
fn inert_fvar() {
    let m = Mutations::new();
    spine_head_rows("np-infer-inert-fvar", fvar0, true)
        .rows
        .accept(&m);
    // Rejected: a sort applied to an argument has no free-variable head.
    spine_head_rows("np-infer-inert-fvar", |rows| rows.sort_zero(), false)
        .rows
        .reject(
            &m,
            SHAPE,
            shape(&m, "np-infer-inert-fvar"),
            "inert fvar on a sort head",
        );
}

/// A row `rule` on the constant `Nat []`, with `NpStage(K, 0, Nat, fam)` stated.
fn const_head_rows(rule: &str, fam: u64) -> Np {
    let (mut np, nat) = Np::with_nat();
    let us = np.rows.levels(&[]);
    let e = np.rows.cnst(nat, us);
    let (head, _, args) = np.spine(e);
    np.assume_k(Bus::NpStage, &[0, nat, fam]);
    let extra = [("head", head), ("args", args), ("c", nat), ("us", us)];
    np.head(rule, 0, 1, e, &extra);
    np
}

fn const_head(rule: &str, fam: u64) {
    let m = Mutations::new();
    const_head_rows(rule, fam).rows.accept(&m);
    // Rejected: the slot is staged with the other reading.
    const_head_rows(rule, 1 - fam).rows.reject(
        &m,
        &missing("NpStage"),
        Expect::Bus(Bus::NpStage),
        "constant head of the other kind",
    );
}

#[test]
fn inert_family() {
    const_head("np-infer-inert-family", 1);
}

#[test]
fn inert_const() {
    const_head("np-infer-inert-const", 0);
}

#[test]
fn rigid_family() {
    const_head("np-infer-rigid-family", 1);
}

fn hn_rows(h_r: u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.head("np-infer-inert-sort", 0, 1, s0, &[]);
    np.refl(h_r, s0);
    let fields = [("s", 0), ("ps", 1), ("h", 1), ("e", s0), ("nf", s0)];
    np.row_k("np-infer-hn", &[&fields[..], &[("h_r", h_r)]].concat());
    np
}

#[test]
fn hn() {
    let m = Mutations::new();
    hn_rows(0).rows.accept(&m);
    // Rejected: the reduction is read at the row's own height.
    hn_rows(1)
        .rows
        .reject(&m, BELOW, Expect::Bus(Bus::Range12), "hn step not below");
}

#[test]
fn rigid_pi() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let e = np.rows.pi(s0, s0);
    np.head("np-infer-rigid-pi", 0, 0, e, &[]);
    np.rows.accept(&m);
    // Rejected: a `∀` with a loose bound variable.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b1 = np.rows.bvar(1);
    let e = np.rows.pi(s0, b1);
    np.head("np-infer-rigid-pi", 0, 0, e, &[]);
    np.rows.reject(
        &m,
        &missing("NpLBB"),
        Expect::Bus(Bus::NpLBB),
        "rigid pi with a loose bvar",
    );
}

#[test]
fn rigid_fvar() {
    let m = Mutations::new();
    spine_head_rows("np-infer-rigid-fvar", fvar0, false)
        .rows
        .accept(&m);
    // Rejected: the argument is a loose bound variable.
    spine_head_rows("np-infer-rigid-fvar", fvar0, true)
        .rows
        .reject(
            &m,
            &missing("NpLBB"),
            Expect::Bus(Bus::NpLBB),
            "rigid fvar with a loose bvar",
        );
}

/// `DefinitionPath 0 e e` for the rigid `e = Sort 0 → Sort 0`, in bundle `b` (the rigid row is
/// derived at stage `s`, `ps`).
fn def_stop_rows(np: &mut Np, b: u64, s: u64, ps: u64) -> u64 {
    let s0 = np.rows.sort_zero();
    let e = np.rows.pi(s0, s0);
    np.head("np-infer-rigid-pi", s, ps, e, &[]);
    np.refl(0, e);
    let fields = [("h", 1), ("e", e), ("nf", e), ("h_r", 0)];
    np.row_k("np-infer-def-stop", &[&bundle(b)[..], &fields].concat());
    e
}

#[test]
fn def_stop() {
    let m = Mutations::new();
    let mut np = Np::new();
    def_stop_rows(&mut np, 3, 2, 1);
    np.rows.accept(&m);
    // Rejected: bundle 3 claimed with `ps = 0`.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let e = np.rows.pi(s0, s0);
    np.head("np-infer-rigid-pi", 3, 0, e, &[]);
    np.refl(0, e);
    let fields = [
        ("b", 3),
        ("ps", 0),
        ("h", 1),
        ("e", e),
        ("nf", e),
        ("h_r", 0),
    ];
    np.row_k("np-infer-def-stop", &fields);
    np.rows.reject(
        &m,
        "no bundle",
        Expect::Bus(Bus::Range12),
        "def stop with a wrong ps",
    );
}

/// `DefinitionPath 1 (Nat) v` through the stated definition `Nat := v` with `v = Sort 0 →
/// Sort 0`, the entry at view level `lvl`, read in bundle 1.
fn def_delta_rows(lvl: u64) -> Np {
    let (mut np, nat) = Np::with_nat();
    let v = def_stop_rows(&mut np, 1, 1, 0);
    let us = np.rows.levels(&[]);
    let e = np.rows.cnst(nat, us);
    np.refl(0, e);
    let (args, m) = np.apps(e, &[]);
    np.apps(v, &[]);
    np.assume_k(Bus::NpViewDefn, &[lvl, nat, 0, v, v]);
    np.assume(Bus::NpLInst, &[v, us, v]);
    let fields = [
        ("h", 2),
        ("n", 1),
        ("e", e),
        ("nf", v),
        ("m", m),
        ("head", e),
    ];
    let parts = [
        ("c", nat),
        ("us", us),
        ("args", args),
        ("lvl", lvl),
        ("arity", 0),
        ("type", v),
        ("value", v),
        ("unfolded", v),
        ("next", v),
    ];
    np.row_k(
        "np-infer-def-delta",
        &[&bundle(1)[..], &fields, &parts, &[("h_r", 0), ("h_n", 1)]].concat(),
    );
    np
}

#[test]
fn def_delta() {
    let m = Mutations::new();
    def_delta_rows(0).rows.accept(&m);
    // Rejected: a definition of the constructors' view (level 2) read in the formers' view.
    def_delta_rows(2).rows.reject(
        &m,
        "later view",
        Expect::Bus(Bus::Range12),
        "delta from a later view",
    );
}

fn norm_hn_rows(h: u64) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.hn_self(0, 0, s0);
    let fields = [("h", h), ("e", s0), ("nf", s0), ("h_n", 1)];
    np.row_k("np-infer-norm-hn", &[&bundle(0)[..], &fields].concat());
    np
}

#[test]
fn norm_hn() {
    let m = Mutations::new();
    norm_hn_rows(2).rows.accept(&m);
    // Rejected: the head normalization is read at the row's own height.
    norm_hn_rows(1)
        .rows
        .reject(&m, BELOW, Expect::Bus(Bus::Range12), "norm hn not below");
}

#[test]
fn norm_def() {
    let m = Mutations::new();
    let mut np = Np::new();
    let e = def_stop_rows(&mut np, 0, 0, 0);
    let fields = [
        ("b", 0),
        ("h", 2),
        ("e", e),
        ("nf", e),
        ("n", 0),
        ("h_d", 1),
    ];
    np.row_k("np-infer-norm-def", &fields);
    np.rows.accept(&m);
    // Rejected: a path of 4097 unfoldings, over the normalization limit.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.assume_k(Bus::NpDef, &[0, 1, 4097, s0, s0]);
    let fields = [
        ("b", 0),
        ("h", 2),
        ("e", s0),
        ("nf", s0),
        ("n", 4097),
        ("h_d", 1),
    ];
    np.row_k("np-infer-norm-def", &fields);
    np.rows.reject(
        &m,
        "normalization limit",
        Expect::Bus(Bus::Range12),
        "norm def over the limit",
    );
}

/// A `nonProofHead` row `rule` on `e` in bundle 0.
fn nph(np: &mut Np, rule: &str, e: u64, extra: &[(&str, u64)]) {
    np.row_k(rule, &[&[("b", 0), ("e", e)][..], extra].concat());
}

fn nph_shape(rule: &str, pi: bool) {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let p = np.rows.pi(s0, s0);
    nph(&mut np, rule, if pi { p } else { s0 }, &[]);
    np.rows.accept(&m);
    // Rejected: the other shape.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let p = np.rows.pi(s0, s0);
    nph(&mut np, rule, if pi { s0 } else { p }, &[]);
    np.rows
        .reject(&m, SHAPE, shape(&m, rule), "non-proof head shape");
}

#[test]
fn nph_sort() {
    nph_shape("np-infer-nph-sort", false);
}

#[test]
fn nph_pi() {
    nph_shape("np-infer-nph-pi", true);
}

#[test]
fn nph_lit() {
    let m = Mutations::new();
    let mut np = Np::new();
    let n = np.rows.nat(3);
    let s = np.rows.node(ExprNode::Str { value: "x".into() });
    nph(&mut np, "np-infer-nph-lit", n, &[]);
    nph(&mut np, "np-infer-nph-lit", s, &[]);
    np.rows.accept(&m);
    // Rejected: a sort is no literal.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    nph(&mut np, "np-infer-nph-lit", s0, &[]);
    np.rows
        .reject(&m, SHAPE, shape(&m, "np-infer-nph-lit"), "lit on a sort");
}

#[test]
fn nph_bvar() {
    let m = Mutations::new();
    let mut np = Np::new();
    let b0 = np.rows.bvar(0);
    assert_eq!(np.nph(0, b0), 0);
    np.rows.accept(&m);
    // Rejected: a free variable read by the bound-variable arm.
    let mut np = Np::new();
    let x = fvar0(&mut np.rows);
    nph(&mut np, "np-infer-nph-bvar", x, &[]);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-nph-bvar"),
        "bvar arm on an fvar",
    );
}

#[test]
fn nph_proj() {
    let m = Mutations::new();
    let (mut np, nat) = Np::with_nat();
    let x = fvar0(&mut np.rows);
    let e = np.rows.proj(nat, 0, x);
    assert_eq!(np.nph(0, e), 0);
    np.rows.accept(&m);
    // Rejected: a bound variable read by the projection arm.
    let mut np = Np::new();
    let b0 = np.rows.bvar(0);
    nph(&mut np, "np-infer-nph-proj", b0, &[]);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-nph-proj"),
        "proj arm on a bvar",
    );
}

/// A variable of type `Sort 0 → Sort 0` (a type) and one of type `λ _ : Sort 0. Sort 0` (whose type
/// does not end in a sort).
fn type_and_non_type(rows: &mut Rows) -> (u64, u64) {
    let s0 = rows.sort_zero();
    let (p, l) = (rows.pi(s0, s0), rows.lam(s0, s0));
    (rows.fvar(0, p), rows.fvar(0, l))
}

#[test]
fn nph_fvar() {
    let m = Mutations::new();
    // Accepted: both outcomes.
    let mut np = Np::new();
    let (ty, non) = type_and_non_type(&mut np.rows);
    assert_eq!((np.nph(0, ty), np.nph(0, non)), (1, 0));
    np.rows.accept(&m);
    // Rejected: the non-type's variable claimed a non-proof head.
    let mut np = Np::new();
    let (_, non) = type_and_non_type(&mut np.rows);
    let ExprNode::Fvar { ty, .. } = np.rows.expr(non).node else {
        unreachable!()
    };
    np.ends(ty);
    nph(
        &mut np,
        "np-infer-nph-fvar",
        non,
        &[("i", 0), ("t", ty), ("res", 1)],
    );
    np.rows.reject(
        &m,
        &missing("NpEndsSort"),
        Expect::Bus(Bus::NpEndsSort),
        "fvar of a non-type claimed true",
    );
}

/// `nonProofHead (Nat us)` with the stated entry of arity 0 and type `Sort 0` (or, when not
/// `sort_type`, `λ _ : Sort 0. Sort 0`), claiming `res` (`None`: the honest result). The row is in
/// bundle `b` with `ps` as given.
fn nph_const_rows(levels: usize, sort_type: bool, res: Option<u64>, b: u64, ps: u64) -> Np {
    let (mut np, nat) = Np::with_nat();
    let zero = np.rows.zero();
    let us = np.rows.levels(&vec![zero; levels]);
    let e = np.rows.cnst(nat, us);
    let s0 = np.rows.sort_zero();
    let ty = if sort_type { s0 } else { np.rows.lam(s0, s0) };
    let ends = np.ends(ty);
    np.assume_k(Bus::NpViewAny, &[0, nat, 0, ty]);
    let res = res.unwrap_or(u64::from(levels == 0) * ends);
    let fields = [("b", b), ("ps", ps), ("e", e), ("c", nat), ("us", us)];
    let view = [
        ("lvl", 0),
        ("arity", 0),
        ("type", ty),
        ("ends", ends),
        ("res", res),
    ];
    np.row_k("np-infer-nph-const", &[&fields[..], &view].concat());
    np
}

/// The bundle mapping (`docs/nested-public/contract.md` §0): `ps = ps(b)` and `stage(b) = view(b) =
/// b − ps` for `b = 0, …, 4`, read by `nph-const` at view level 0. Every other `(b, ps)` is
/// refused.
#[test]
fn bundle_mapping() {
    let m = Mutations::new();
    for b in 0..6 {
        for ps in 0..2 {
            let rows = nph_const_rows(0, true, None, b, ps).rows;
            if b <= 4 && ps == u64::from(b >= 3) {
                rows.accept(&m);
            } else {
                let label = format!("bundle {b} with ps {ps}");
                rows.reject(&m, "no bundle", Expect::Bus(Bus::Range12), &label);
            }
        }
    }
}

#[test]
fn nph_const() {
    let m = Mutations::new();
    // Accepted: true; false by the level count; false by the type.
    nph_const_rows(0, true, None, 0, 0).rows.accept(&m);
    nph_const_rows(1, true, None, 0, 0).rows.accept(&m);
    nph_const_rows(0, false, None, 0, 0).rows.accept(&m);
    // Rejected: true claimed for one level on an entry of no level parameters.
    nph_const_rows(1, true, Some(1), 0, 0).rows.reject(
        &m,
        "another result",
        shape(&m, "np-infer-nph-const"),
        "const true at the wrong arity",
    );
    // Rejected: true claimed for an entry whose type does not end in a sort.
    nph_const_rows(0, false, Some(1), 0, 0).rows.reject(
        &m,
        "another result",
        shape(&m, "np-infer-nph-const"),
        "const true of a non-type",
    );
}

/// `nonProofHead` of `x s0` (`app`), `λ _ : s0. x` and `let _ : s0 := s0; x`, with `x` a type
/// variable (true) or a proof variable `fvar 1 p`, `p = fvar 0 (Sort 0)` (false), claiming `res`
/// (`None`: the honest result).
fn nph_child_rows(rule: &str, child_is_type: bool, res: Option<u64>) -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let x = if child_is_type {
        np.rows.fvar(0, s0)
    } else {
        let p = np.rows.fvar(0, s0);
        np.rows.fvar(1, p)
    };
    let honest = np.nph(0, x);
    let res = res.unwrap_or(honest);
    let (e, extra) = match rule {
        "np-infer-nph-app" => (np.rows.app(x, s0), vec![("f", x), ("a", s0)]),
        "np-infer-nph-lam" => (np.rows.lam(s0, x), vec![("t", s0), ("body", x)]),
        _ => (
            np.rows.let_(s0, s0, x),
            vec![("t", s0), ("v", s0), ("body", x)],
        ),
    };
    nph(&mut np, rule, e, &[&extra[..], &[("res", res)]].concat());
    np
}

fn nph_child(rule: &str) {
    let m = Mutations::new();
    nph_child_rows(rule, true, None).rows.accept(&m);
    nph_child_rows(rule, false, None).rows.accept(&m);
    // Rejected: true claimed over a proof variable.
    nph_child_rows(rule, false, Some(1)).rows.reject(
        &m,
        &missing("NpNonProof"),
        Expect::Bus(Bus::NpNonProof),
        "non-proof head of a proof claimed true",
    );
}

#[test]
fn nph_app() {
    nph_child("np-infer-nph-app");
}

#[test]
fn nph_lam() {
    nph_child("np-infer-nph-lam");
}

#[test]
fn nph_let() {
    nph_child("np-infer-nph-let");
}

#[test]
fn ends_sort() {
    let m = Mutations::new();
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    assert_eq!(np.ends(s0), 1);
    np.rows.accept(&m);
    // Rejected: a free variable is no sort.
    let mut np = Np::new();
    let x = fvar0(&mut np.rows);
    np.row("np-infer-ends-sort", &[("e", x)]);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-ends-sort"),
        "ends on an fvar",
    );
}

#[test]
fn ends_pi() {
    let m = Mutations::new();
    // Accepted: a telescope ending in a sort and one ending in a free variable.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let x = fvar0(&mut np.rows);
    let inner = np.rows.pi(s0, s0);
    let (e1, e0) = (np.rows.pi(s0, inner), np.rows.pi(s0, x));
    assert_eq!((np.ends(e1), np.ends(e0)), (1, 0));
    np.rows.accept(&m);
    // Rejected: the telescope ending in a free variable claimed true.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let x = fvar0(&mut np.rows);
    let e = np.rows.pi(s0, x);
    np.ends(x);
    let fields = [("e", e), ("t", s0), ("body", x), ("res", 1)];
    np.row("np-infer-ends-pi", &fields);
    np.rows.reject(
        &m,
        &missing("NpEndsSort"),
        Expect::Bus(Bus::NpEndsSort),
        "pi ending in an fvar claimed true",
    );
}

#[test]
fn ends_other() {
    let m = Mutations::new();
    let mut np = Np::new();
    let x = fvar0(&mut np.rows);
    let s0 = np.rows.sort_zero();
    let l = np.rows.lam(s0, s0);
    assert_eq!((np.ends(x), np.ends(l)), (0, 0));
    np.rows.accept(&m);
    // Rejected: a sort read by the fallback arm.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    np.row("np-infer-ends-other", &[("e", s0)]);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-ends-other"),
        "other arm on a sort",
    );
    // Rejected: a `∀` read by the fallback arm.
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let p = np.rows.pi(s0, s0);
    np.row("np-infer-ends-other", &[("e", p)]);
    np.rows.reject(
        &m,
        SHAPE,
        shape(&m, "np-infer-ends-other"),
        "other arm on a pi",
    );
}

/// The field value `p - 1` of BabyBear, a natural `n - 1` at `n = 0`.
const MINUS_ONE: u64 = 2_013_265_920;

/// Refuse the rows: the replay with `reason`, the circuit at `expected`.
fn refuse(m: &Mutations, np: Np, reason: &str, expected: Expect, label: &str) {
    np.rows.reject(m, reason, expected, label);
}

/// `InferAt.app` with each premise failing alone: a stated fact left out, the argument's typing
/// row removed, a premise height raised to the row's own, the function type not a `∀`.
#[test]
fn infer_app_premises() {
    let m = Mutations::new();
    for (bus, name) in [
        (Bus::NpHN, "NpHN"),
        (Bus::NpCmpAt, "NpCmpAt"),
        (Bus::NpInst1, "NpInst1"),
    ] {
        let np = without(bus, || infer_app_rows(0, 0));
        refuse(&m, np, &missing(name), Expect::Bus(bus), name);
    }
    let mut np = infer_app_rows(0, 0);
    np.rows.remove("np-infer-fvar", 1);
    refuse(
        &m,
        np,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "argument untyped",
    );
    // Each premise height raised to the row's own, the premise derived there too.
    for height in ["h_n", "h_a"] {
        let mut np = infer_app_rows(0, 0);
        let s0 = np.rows.sort_zero();
        let pi = np.rows.pi(s0, s0);
        if height == "h_n" {
            np.assume_k(Bus::NpHN, &[0, 0, 1, pi, pi]);
        } else {
            let a = np.rows.fvar(1, s0);
            np.infer_fvar(0, 1, 2, a);
        }
        np.rows.set("np-infer-app", 0, height, 1);
        refuse(&m, np, BELOW, Expect::Bus(Bus::Range12), height);
    }
    let mut np = infer_app_rows(0, 0);
    let s0 = np.rows.sort_zero();
    let pi = np.rows.pi(s0, s0);
    np.assume_k(Bus::NpHN, &[0, 0, 0, pi, s0]);
    np.rows.set("np-infer-app", 0, "pi", s0);
    refuse(
        &m,
        np,
        SHAPE,
        shape(&m, "np-infer-app"),
        "function type not a ∀",
    );
}

/// `InferAt.pi` with each premise failing alone.
#[test]
fn infer_pi_premises() {
    let m = Mutations::new();
    for (bus, name) in [(Bus::NpHN, "NpHN"), (Bus::NpInst1, "NpInst1")] {
        let np = without(bus, || infer_pi_rows(1));
        refuse(&m, np, &missing(name), Expect::Bus(bus), name);
    }
    let mut np = infer_pi_rows(1);
    np.rows.remove("np-infer-sort", 0);
    refuse(
        &m,
        np,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "domain untyped",
    );
    for height in ["h_d", "h_dn", "h_r", "h_rn"] {
        let mut np = infer_pi_rows(1);
        let s0 = np.rows.sort_zero();
        match height {
            "h_d" => drop(np.infer_sort(0, 1, 0, s0)),
            "h_r" => drop(np.infer_sort(0, 1, 1, s0)),
            _ => {
                let zero = np.rows.zero();
                let one = np.rows.succ(zero);
                let s1 = np.rows.sort(one);
                np.assume_k(Bus::NpHN, &[0, 0, 1, s1, s1]);
            }
        }
        np.rows.set("np-infer-pi", 0, height, 1);
        refuse(&m, np, BELOW, Expect::Bus(Bus::Range12), height);
    }
    // The opened variable at another depth than the binder's.
    let mut np = infer_pi_rows(1);
    let s0 = np.rows.sort_zero();
    let x = np.rows.fvar(1, s0);
    np.assume(Bus::NpInst1, &[s0, x, 0, s0]);
    np.rows.set("np-infer-pi", 0, "x", x);
    refuse(
        &m,
        np,
        SHAPE,
        shape(&m, "np-infer-pi"),
        "pi variable at d + 1",
    );
}

/// `InferAt.lam` with each premise failing alone.
#[test]
fn infer_lam_premises() {
    let m = Mutations::new();
    let honest = || infer_lam_rows(|rows| rows.sort_zero());
    let np = without(Bus::NpInst1, honest);
    refuse(
        &m,
        np,
        &missing("NpInst1"),
        Expect::Bus(Bus::NpInst1),
        "NpInst1",
    );
    let mut np = honest();
    np.rows.remove("np-infer-hn", 0);
    refuse(
        &m,
        np,
        &missing("NpHN"),
        Expect::Bus(Bus::NpHN),
        "domain sort",
    );
    let mut np = honest();
    np.rows.remove("np-infer-fvar", 0);
    refuse(
        &m,
        np,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "body untyped",
    );
    for height in ["h_d", "h_dn", "h_r"] {
        let mut np = honest();
        let s0 = np.rows.sort_zero();
        match height {
            "h_d" => drop(np.infer_sort(0, 2, 0, s0)),
            "h_dn" => {
                let zero = np.rows.zero();
                let one = np.rows.succ(zero);
                let s1 = np.rows.sort(one);
                np.assume_k(Bus::NpHN, &[0, 0, 2, s1, s1]);
            }
            _ => {
                let x = np.rows.fvar(0, s0);
                np.infer_fvar(0, 2, 1, x);
            }
        }
        np.rows.set("np-infer-lam", 0, height, 2);
        refuse(&m, np, BELOW, Expect::Bus(Bus::Range12), height);
    }
}

/// `InferAt.letE` with each premise failing alone.
#[test]
fn infer_let_premises() {
    let m = Mutations::new();
    for (bus, name) in [(Bus::NpHN, "NpHN"), (Bus::NpInst1, "NpInst1")] {
        let np = without(bus, || infer_let_rows(true));
        refuse(&m, np, &missing(name), Expect::Bus(bus), name);
    }
    let mut np = infer_let_rows(true);
    np.rows.remove("np-infer-fvar", 0);
    refuse(
        &m,
        np,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "value untyped",
    );
    for height in ["h_t", "h_tn", "h_v", "h_b"] {
        let mut np = infer_let_rows(true);
        let s0 = np.rows.sort_zero();
        let x = np.rows.fvar(0, s0);
        match height {
            "h_t" => drop(np.infer_sort(0, 1, 1, s0)),
            "h_tn" => {
                let zero = np.rows.zero();
                let one = np.rows.succ(zero);
                let s1 = np.rows.sort(one);
                np.assume_k(Bus::NpHN, &[0, 0, 1, s1, s1]);
            }
            _ => drop(np.infer_fvar(0, 1, 1, x)),
        }
        np.rows.set("np-infer-let", 0, height, 1);
        refuse(&m, np, BELOW, Expect::Bus(Bus::Range12), height);
    }
}

/// `SpineAt.cons` with each premise failing alone, the rest read at `j + 1`.
#[test]
fn spine_cons_premises() {
    let m = Mutations::new();
    for (bus, name) in [(Bus::NpCmpAt, "NpCmpAt"), (Bus::NpInst1, "NpInst1")] {
        let np = without(bus, || spine_cons_rows(true));
        refuse(&m, np, &missing(name), Expect::Bus(bus), name);
    }
    let mut np = spine_cons_rows(true);
    np.rows.remove("np-infer-fvar", 0);
    refuse(
        &m,
        np,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "argument untyped",
    );
    let mut np = spine_cons_rows(true);
    np.rows.remove("get-last", 0);
    refuse(
        &m,
        np,
        "missing structural premise Get(",
        Expect::Bus(Bus::Get),
        "argument not read",
    );
    let mut np = spine_cons_rows(true);
    np.rows.set("np-infer-spine-nil", 0, "j", 2);
    refuse(
        &m,
        np,
        &missing("NpSpine"),
        Expect::Bus(Bus::NpSpine),
        "rest not at j + 1",
    );
    for height in ["h_a", "h_r"] {
        let mut np = spine_cons_rows(true);
        let s0 = np.rows.sort_zero();
        let a = np.rows.fvar(0, s0);
        if height == "h_a" {
            np.infer_fvar(0, 1, 1, a);
        } else {
            let args = np.rows.exprs(&[a]);
            let rest = [("b", 0), ("h", 1), ("d", 1), ("ty", s0), ("args", args)];
            np.row_k("np-infer-spine-nil", &[&rest[..], &[("j", 1)]].concat());
        }
        np.rows.set("np-infer-spine-cons", 0, height, 1);
        refuse(&m, np, BELOW, Expect::Bus(Bus::Range12), height);
    }
}

/// `DefinitionPath` by `delta`: accepted with an argument (`Nat (Sort 0)` unfolds to
/// `(Sort 0 → Sort 0) (Sort 0)`), and refused at `n = 0`, at premise heights not below, at a
/// level count other than the arity, and without the instantiation of the value.
#[test]
fn def_delta_premises() {
    let m = Mutations::new();
    let (mut np, nat) = Np::with_nat();
    let us = np.rows.levels(&[]);
    let s0 = np.rows.sort_zero();
    let v = np.rows.pi(s0, s0);
    let head = np.rows.cnst(nat, us);
    let (args, e) = np.apps(head, &[s0]);
    let (_, next) = np.apps(v, &[s0]);
    np.refl(0, e);
    np.assume_k(Bus::NpViewDefn, &[0, nat, 0, v, v]);
    np.assume(Bus::NpLInst, &[v, us, v]);
    np.assume_k(Bus::NpDef, &[1, 1, 0, next, next]);
    let fields = [
        ("h", 2),
        ("n", 1),
        ("e", e),
        ("nf", next),
        ("m", e),
        ("head", head),
    ];
    let parts = [
        ("c", nat),
        ("us", us),
        ("args", args),
        ("lvl", 0),
        ("arity", 0),
        ("type", v),
        ("value", v),
        ("unfolded", v),
        ("next", next),
    ];
    np.row_k(
        "np-infer-def-delta",
        &[&bundle(1)[..], &fields, &parts, &[("h_r", 0), ("h_n", 1)]].concat(),
    );
    np.rows.accept(&m);
    // `n = 0`, its premise stated at `n - 1`.
    let mut np = def_delta_rows(0);
    let s0 = np.rows.sort_zero();
    let v = np.rows.pi(s0, s0);
    np.assume_k(Bus::NpDef, &[1, 1, MINUS_ONE, v, v]);
    np.rows.set("np-infer-def-delta", 0, "n", 0);
    refuse(
        &m,
        np,
        "no step",
        Expect::Bus(Bus::Range12),
        "delta at n = 0",
    );
    for height in ["h_r", "h_n"] {
        let mut np = def_delta_rows(0);
        let nat = nested::slot_named(np.rows.certificate(), "Nat") as u64;
        let us = np.rows.levels(&[]);
        let e = np.rows.cnst(nat, us);
        let s0 = np.rows.sort_zero();
        let v = np.rows.pi(s0, s0);
        if height == "h_r" {
            np.refl(2, e);
        } else {
            np.assume_k(Bus::NpDef, &[1, 2, 0, v, v]);
        }
        np.rows.set("np-infer-def-delta", 0, height, 2);
        refuse(&m, np, BELOW, Expect::Bus(Bus::Range12), height);
    }
    // One level parameter claimed for the entry, no level given.
    let mut np = def_delta_rows(0);
    let nat = nested::slot_named(np.rows.certificate(), "Nat") as u64;
    let s0 = np.rows.sort_zero();
    let v = np.rows.pi(s0, s0);
    np.assume_k(Bus::NpViewDefn, &[0, nat, 1, v, v]);
    np.rows.set("np-infer-def-delta", 0, "arity", 1);
    refuse(
        &m,
        np,
        SHAPE,
        shape(&m, "np-infer-def-delta"),
        "delta arity",
    );
    let np = without(Bus::NpLInst, || def_delta_rows(0));
    refuse(
        &m,
        np,
        &missing("NpLInst"),
        Expect::Bus(Bus::NpLInst),
        "NpLInst",
    );
}

/// `Rigid.family` requires `e.looseBVarRange = 0` (`NpLBB(e, 0)`), as `rigid-pi` and
/// `rigid-fvar` do.
#[test]
fn rigid_family_bound() {
    let m = Mutations::new();
    let np = without(Bus::NpLBB, || const_head_rows("np-infer-rigid-family", 1));
    refuse(
        &m,
        np,
        &missing("NpLBB"),
        Expect::Bus(Bus::NpLBB),
        "rigid family NpLBB",
    );
}

/// `nonProofHead` of a constant read from a later view, and `false` claimed where it is `true`.
#[test]
fn nph_const_premises() {
    let m = Mutations::new();
    let mut np = nph_const_rows(0, true, None, 0, 0);
    let nat = nested::slot_named(np.rows.certificate(), "Nat") as u64;
    let s0 = np.rows.sort_zero();
    np.assume_k(Bus::NpViewAny, &[1, nat, 0, s0]);
    np.rows.set("np-infer-nph-const", 0, "lvl", 1);
    refuse(
        &m,
        np,
        "later view",
        Expect::Bus(Bus::Range12),
        "nph const later view",
    );
    nph_const_rows(0, true, Some(0), 0, 0).rows.reject(
        &m,
        "another result",
        shape(&m, "np-infer-nph-const"),
        "const false of a type",
    );
}

/// λ x : Sort 0, x. Exercise the chain even on one binder so each
/// boundary can be attacked independently of the recorder heuristic.
fn lams_rows() -> Np {
    let mut np = Np::new();
    let s0 = np.rows.sort_zero();
    let b0 = np.rows.bvar(0);
    let e = np.rows.lam(s0, b0);
    let ty = np.rows.pi(s0, s0);
    let s1 = np.infer_sort(0, 0, 0, s0);
    let x = np.rows.fvar(0, s0);
    np.infer_fvar(0, 0, 1, x);
    np.hn_self(0, 0, s1);
    let nil = np.rows.exprs(&[]);
    let ds = np.get(&[s0], 0);
    let xs = super::np_tele::concat(&mut np.rows, &[x], &[]);
    np.assume(Bus::NpInstL, &[s0, nil, 0, s0]);
    np.assume(Bus::NpInstL, &[b0, xs, 0, x]);
    np.assume(Bus::NpCloseT, &[ds, 0, 0, s0, ty]);
    np.row_k(
        "np-infer-lams-nil",
        &[
            ("b", 0),
            ("h", 1),
            ("d", 1),
            ("vs", xs),
            ("e", b0),
            ("ds", ds),
            ("j", 1),
            ("ty", s0),
            ("opened", x),
            ("h_r", 0),
        ],
    );
    np.row_k(
        "np-infer-lams-cons",
        &[
            ("b", 0),
            ("ps", 0),
            ("h", 2),
            ("d", 0),
            ("vs", nil),
            ("e", e),
            ("ds", ds),
            ("j", 0),
            ("ty", s0),
            ("raw", s0),
            ("body", b0),
            ("dom", s0),
            ("td", s1),
            ("su", s1),
            ("x", x),
            ("nil", nil),
            ("single", xs),
            ("next", xs),
            ("h_d", 0),
            ("h_dn", 1),
            ("h_r", 1),
        ],
    );
    np.row_k(
        "np-infer-lams",
        &[
            ("b", 0),
            ("h", 3),
            ("d", 0),
            ("vs", nil),
            ("e", e),
            ("ds", ds),
            ("ty", ty),
            ("leaf", s0),
            ("h_r", 2),
        ],
    );
    np
}

#[test]
fn lambda_chain_premises() {
    let m = Mutations::new();
    lams_rows().rows.accept(&m);
    for (rule, field, h) in [
        ("np-infer-lams", "h_r", 3),
        ("np-infer-lams-cons", "h_r", 2),
        ("np-infer-lams-cons", "h_d", 2),
        ("np-infer-lams-cons", "h_dn", 2),
        ("np-infer-lams-nil", "h_r", 1),
    ] {
        let mut np = lams_rows();
        np.rows.set(rule, 0, field, h);
        let bus = match (rule, field) {
            (_, "h_dn") => Bus::NpHN,
            ("np-infer-lams-nil", _) | (_, "h_d") => Bus::NpInfer,
            _ => Bus::NpInferLams,
        };
        np.rows
            .reject_at(&m, "not below", &[], &[Bus::Range12, bus], rule);
    }
    let mut np = lams_rows();
    let wrong = np.rows.sort_zero();
    np.rows.set("np-infer-lams", 0, "ty", wrong);
    np.rows.reject(
        &m,
        &missing("NpCloseT"),
        Expect::Bus(Bus::NpCloseT),
        "different closed type",
    );
}
