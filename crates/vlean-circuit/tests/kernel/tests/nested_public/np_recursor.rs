//! Controls of the `recursor` rules (`docs/nested-public/recursor.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, the whole family on a two-recursor block,
//! and `streamNestedOk ∘ generatedFire` against its `vlean-conleche` mirror.
use vlean_circuit::air::Bus;
use vlean_conleche::classes::TargetMajor;
use vlean_conleche::expr::{self as cl, Expr as Cl};
use vlean_conleche::generator::{generated_fire, stream_nested_ok};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/recursor.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-recursor-rec-outside-eq",
    "np-recursor-rec-outside-at",
    "np-recursor-rec-many-eq",
    "np-recursor-rec-many-at",
    "np-recursor-rec-k-eq",
    "np-recursor-rec-k-at",
    "np-recursor-rec-prop-eq",
    "np-recursor-rec-prop-at",
    "np-recursor-rec-fields-eq",
    "np-recursor-rec-fields-at",
    "np-recursor-shape-nil",
    "np-recursor-shape-step",
    "np-recursor-keys-nil",
    "np-recursor-keys-step",
    "np-recursor-nested-plain",
    "np-recursor-nested-aux",
    "np-recursor-recty",
    "np-recursor-rectydom-nil",
    "np-recursor-rectydom-step",
    "np-recursor-rule-eq",
    "np-recursor-rule-at",
    "np-recursor-resall-nil",
    "np-recursor-resall-step",
    "np-recursor-agree",
    "np-recursor-recsstep-nil",
    "np-recursor-recsstep-rule",
    "np-recursor-recsstep-next",
    "np-recursor-done",
];

pub(super) const HDR: [&str; 16] = [
    "h_q",
    "h_nu",
    "h_n_p",
    "h_large",
    "h_k",
    "h_n_recs",
    "h_n_aux",
    "h_n_slots",
    "h_n_cls",
    "h_n_minors",
    "h_n_rules_tot",
    "h_n_tbls",
    "h_rec_prefix",
    "h_sort",
    "h_is_prop",
    "h_recursive",
];
pub(super) const HDR_A: [&str; 12] = [
    "a_params",
    "a_holes",
    "a_t_holes",
    "a_phs",
    "a_chs",
    "a_id_lv",
    "a_sh_lv",
    "a_rec_lv",
    "a_elim",
    "a_names",
    "a_recs",
    "a_member_apps",
];
pub(super) const REC: [&str; 7] = ["slot", "n_idx", "tgt", "n_rules", "ty", "cls", "gty"];
pub(super) const CLS: [&str; 8] = [
    "c_ind",
    "c_lvls",
    "c_ds",
    "c_n_pc",
    "c_n_idx",
    "c_member",
    "c_n_ctors",
    "c_former_ty",
];
pub(super) const RULE: [&str; 4] = ["ctor", "nf", "rhs", "gen"];

/// Indices into [`Block::hdr`].
pub(super) const H_N_P: usize = 2;
pub(super) const H_REC_PREFIX: usize = 12;

/// Named fields from parallel name and value lists.
pub(super) fn named(names: &[&'static str], values: &[u64]) -> Vec<(&'static str, u64)> {
    assert_eq!(names.len(), values.len());
    names.iter().copied().zip(values.iter().copied()).collect()
}

/// A row set over a certificate with the slots of `Nat`, the key `(block, first)` of one nested
/// block and its header facts.
pub(super) struct Block {
    pub(super) rows: Rows,
    pub(super) key: [u64; 2],
    /// `NpHdr` after the key: `q, nu, nP, L, k, nRecs, nAux, nSlots, nCls, nMinors, nRulesTot,
    /// nTbls, recPrefix, sort, isProp, recursive`.
    pub(super) hdr: [u64; 16],
    /// `NpHdrA` after the key.
    pub(super) hdr_a: [u64; 12],
    /// The slots `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`.
    pub(super) slots: [u64; 4],
}

impl Block {
    /// A block with `nu = 1`, `L = 0`, `nP = 0`, `k = 1`, two stream recursors (one auxiliary),
    /// one slot after the parameters (`recPrefix = 1`), two classes and a sort `Type`.
    pub(super) fn new() -> Self {
        Self::from_cert(emit(INDUCTIVES, &["Nat"]))
    }

    /// [`Block::new`] over an emitted certificate holding `Nat`.
    pub(super) fn from_cert(cert: vlean_cert::Certificate) -> Self {
        let slots = ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]
            .map(|name| nested::slot_named(&cert, name) as u64);
        let mut rows = Rows::from_certificate(cert);
        let lnil = rows.levels(&[]);
        let nat = rows.cnst(slots[0], lnil);
        let block = rows.exprs(&[nat]);
        let zero = rows.zero();
        let one = rows.succ(zero);
        let p0 = rows.param(0);
        let none = rows.exprs(&[]);
        let lnone = rows.levels(&[]);
        let rec_lv = rows.levels(&[p0]);
        let hdr = [3, 1, 0, 0, 1, 2, 1, 1, 2, 2, 2, 0, 1, one, 0, 0];
        let hdr_a = [
            none, none, none, none, none, lnone, lnone, rec_lv, zero, block, none, none,
        ];
        Self {
            rows,
            key: [block, 7],
            hdr,
            hdr_a,
            slots,
        }
    }

    /// The key fields followed by `fields`.
    pub(super) fn with(&self, fields: &[(&'static str, u64)]) -> Vec<(&'static str, u64)> {
        let mut all = vec![("block", self.key[0]), ("first", self.key[1])];
        all.extend_from_slice(fields);
        all
    }

    pub(super) fn hdr_fields(&self) -> Vec<(&'static str, u64)> {
        named(&HDR, &self.hdr)
    }

    pub(super) fn hdr_a_fields(&self) -> Vec<(&'static str, u64)> {
        named(&HDR_A, &self.hdr_a)
    }

    /// State `bus(K, rest…)` by hand.
    pub(super) fn assume(&mut self, bus: Bus, rest: &[u64]) {
        let values = [&self.key[..], rest].concat();
        self.rows.assume(bus, &values);
    }

    /// `e.looseBVarsBounded 0`, `e.hasFvar = false` and `e.allLevelParamsDefined` at
    /// `recursorFormals` (`[0, nu + L)`), stated by hand unless in `skip`.
    pub(super) fn assume_closed(&mut self, skip: &[Bus], e: u64) {
        let hi = self.hdr[1] + self.hdr[3];
        for (bus, values) in [
            (Bus::NpLBB, vec![e, 0]),
            (Bus::NpNoFv, vec![e]),
            (Bus::NpLpIn, vec![e, 0, hi]),
        ] {
            if !skip.contains(&bus) {
                self.rows.assume(bus, &values);
            }
        }
    }

    /// `e.hasFvar = false`, stated by hand unless in `skip`.
    pub(super) fn assume_no_fv(&mut self, skip: &[Bus], e: u64) {
        if !skip.contains(&Bus::NpNoFv) {
            self.rows.assume(Bus::NpNoFv, &[e]);
        }
    }

    /// State `bus(K, rest…)` by hand unless `bus` is `skip`.
    pub(super) fn assume_unless(&mut self, skip: &[Bus], bus: Bus, rest: &[u64]) {
        if !skip.contains(&bus) {
            self.assume(bus, rest);
        }
    }

    pub(super) fn assume_hdr(&mut self, skip: &[Bus]) {
        let hdr = self.hdr;
        self.assume_unless(skip, Bus::NpHdr, &hdr);
    }

    pub(super) fn assume_hdr_a(&mut self, skip: &[Bus]) {
        let hdr_a = self.hdr_a;
        self.assume_unless(skip, Bus::NpHdrA, &hdr_a);
    }

    pub(super) fn row(&mut self, rule: &str, fields: &[(&'static str, u64)]) {
        let fields = self.with(fields);
        self.rows.row(rule, &fields);
    }
}

/// The `Spine` rows of `e` (`spine-head`, `spine-app`); returns the head and the arguments.
pub(super) fn spine(rows: &mut Rows, e: u64) -> (u64, Vec<u64>) {
    match rows.expr(e).node.clone() {
        ExprNode::App { function, argument } => {
            let (head, mut args) = spine(rows, function);
            let before = rows.exprs(&args);
            args.push(argument);
            let after = rows.exprs(&args);
            rows.row(
                "spine-app",
                &[
                    ("e", e),
                    ("f", function),
                    ("a", argument),
                    ("h", head),
                    ("as", before),
                    ("as_prime", after),
                ],
            );
            (head, args)
        }
        _ => {
            let nil = rows.exprs(&[]);
            rows.row("spine-head", &[("e", e), ("as", nil)]);
            (e, Vec::new())
        }
    }
}

/// The `Concat(a, b) = a ++ b` rows; returns `a ++ b`.
pub(super) fn concat(rows: &mut Rows, a: &[u64], b: &[u64]) -> u64 {
    let first = rows.exprs(a);
    let nil = rows.exprs(&[]);
    rows.row("concat-nil", &[("a", first), ("b", nil)]);
    let mut out = a.to_vec();
    for i in 0..b.len() {
        let (p, q) = (rows.exprs(&b[..i]), rows.exprs(&out));
        out.push(b[i]);
        let (bb, oo) = (rows.exprs(&b[..=i]), rows.exprs(&out));
        rows.row(
            "concat-snoc",
            &[
                ("a", first),
                ("b", bb),
                ("p", p),
                ("x", b[i]),
                ("q", q),
                ("out", oo),
            ],
        );
    }
    rows.exprs(&out)
}

/// The `Get(xs, i) = xs[i]` rows (`get-last`, then `get-prev` down the snoc list).
pub(super) fn get(rows: &mut Rows, xs: &[u64], i: usize) {
    for len in i + 1..=xs.len() {
        let (a, p) = (rows.exprs(&xs[..len]), rows.exprs(&xs[..len - 1]));
        let fields = [("a", a), ("p", p), ("i", i as u64), ("e", xs[i])];
        if len == i + 1 {
            rows.row("get-last", &fields);
        } else {
            let mut fields = fields.to_vec();
            fields.push(("tail", xs[len - 1]));
            rows.row("get-prev", &fields);
        }
    }
}

/// Store a con-leche level.
pub(super) fn store_level(rows: &mut Rows, l: &ClLevel) -> u64 {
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

pub(super) fn store_levels(rows: &mut Rows, us: &[ClLevel]) -> u64 {
    let us: Vec<_> = us.iter().map(|u| store_level(rows, u)).collect();
    rows.levels(&us)
}

/// Store a con-leche term (a constant's name is its slot; no literals).
pub(super) fn store(rows: &mut Rows, e: &Cl) -> u64 {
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
        Cl::Const(name, us) => {
            let us = store_levels(rows, us);
            rows.cnst(*name, us)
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
        Cl::Proj(s, i, t) => {
            let t = store(rows, t);
            rows.proj(*s, *i, t)
        }
        Cl::Lit(cl::Literal::NatVal(n)) => {
            let value = match n.limbs() {
                [] => 0,
                [v] => *v,
                _ => panic!("a natural literal of one limb"),
            };
            rows.nat(value)
        }
        Cl::Lit(cl::Literal::StrVal(value)) => rows.node(ExprNode::Str {
            value: value.clone(),
        }),
    }
}

pub(super) fn store_all(rows: &mut Rows, es: &[Cl]) -> u64 {
    let es: Vec<_> = es.iter().map(|e| store(rows, e)).collect();
    rows.exprs(&es)
}

/// The two-recursor block of the controls, as `docs/nested-public/contract.md` §1.6 entries.
///
/// * recursor 0: member class 0 (`Nat`, one constructor `Nat.zero` with one field), type `T0`
///   equal to its generated type, one rule whose right-hand side `R0` is the generated one;
/// * recursor 1: outside class 1 (`Nat.{u}` applied to `Sort 0`, one index), stored type
///   `T1 = Π _ _ (x : Nat.{u} (Sort 0) #0), Sort 0`, generated type `G1` (result `Sort u`), one
///   rule `R1` against the generated `R0`.
struct Recs {
    b: Block,
    rec: [[u64; 7]; 2],
    cls: [[u64; 8]; 2],
    /// `NpClsCtor` / `NpGenCtor` slot and field count, per class.
    ctor: [[u64; 2]; 2],
    rule: [[u64; 4]; 2],
    terms: Terms,
}

#[derive(Clone, Copy)]
struct Terms {
    s0: u64,
    s1: u64,
    sp: u64,
    t0: u64,
    t1: u64,
    g1: u64,
    tr: u64,
    rbs: u64,
    pre1: u64,
    body1: u64,
    dom: u64,
    head1: u64,
    ds1: u64,
    bv: u64,
    sfvs: [u64; 3],
    gfvs: [u64; 3],
}

impl Recs {
    fn new() -> Self {
        let mut b = Block::new();
        let [nat, zero_c, succ_c, rec_c] = b.slots;
        let rows = &mut b.rows;
        let lz = rows.zero();
        let l1 = rows.succ(lz);
        let p0 = rows.param(0);
        let s0 = rows.sort(lz);
        let s1 = rows.sort(l1);
        let sp = rows.sort(p0);
        let t0 = rows.pi(s0, s0);
        let b0 = rows.bvar(0);
        let b1 = rows.bvar(1);
        let inner0 = rows.lam(s0, b0);
        let r0 = rows.lam(s0, inner0);
        let inner1 = rows.lam(s0, b1);
        let r1 = rows.lam(s0, inner1);
        let tr = rows.pi(s0, t0);
        let rbs = rows.exprs(&[s0, s0]);
        let lvls1 = rows.levels(&[p0]);
        let head1 = rows.cnst(nat, lvls1);
        let applied = rows.app(head1, s0);
        let dom = rows.app(applied, b0);
        let body1 = rows.pi(dom, s0);
        let mid = rows.pi(s0, body1);
        let t1 = rows.pi(s0, mid);
        let gbody = rows.pi(dom, sp);
        let gmid = rows.pi(s0, gbody);
        let g1 = rows.pi(s0, gmid);
        let pre1 = rows.exprs(&[s0, s0]);
        let ds1 = rows.exprs(&[s0]);
        let bv = rows.exprs(&[b0]);
        // `openPisAtFvars 3 T1 0` (and `G1`): the third domain sees the second variable.
        let x0 = rows.fvar(0, s0);
        let x1 = rows.fvar(1, s0);
        let applied = rows.app(head1, s0);
        let dom_open = rows.app(applied, x1);
        let x2 = rows.fvar(2, dom_open);
        let lnil = rows.levels(&[]);
        let nil = rows.exprs(&[]);
        let terms = Terms {
            s0,
            s1,
            sp,
            t0,
            t1,
            g1,
            tr,
            rbs,
            pre1,
            body1,
            dom,
            head1,
            ds1,
            bv,
            sfvs: [x0, x1, x2],
            gfvs: [x0, x1, x2],
        };
        Self {
            rec: [[rec_c, 0, 0, 1, t0, 0, t0], [nat, 1, 1, 1, t1, 1, g1]],
            cls: [
                [nat, lnil, nil, 0, 0, 1, 1, s1],
                [nat, lvls1, ds1, 1, 1, 0, 1, s1],
            ],
            ctor: [[zero_c, 1], [succ_c, 1]],
            rule: [[zero_c, 1, r0, r0], [succ_c, 1, r1, r0]],
            terms,
            b,
        }
    }

    fn rec_fields(&self, r: usize) -> Vec<(&'static str, u64)> {
        let mut fields = vec![("r", r as u64)];
        fields.extend(named(&REC, &self.rec[r]));
        fields
    }

    fn assume_rec(&mut self, skip: &[Bus], r: usize) {
        let values = [&[r as u64][..], &self.rec[r]].concat();
        self.b.assume_unless(skip, Bus::NpRecE, &values);
    }

    fn assume_cls(&mut self, skip: &[Bus], c: usize) {
        let values = [&[c as u64][..], &self.cls[c]].concat();
        self.b.assume_unless(skip, Bus::NpCls, &values);
    }

    fn assume_rule(&mut self, skip: &[Bus], r: usize) {
        let values = [&[r as u64, 0][..], &self.rule[r]].concat();
        self.b.assume_unless(skip, Bus::NpRuleE, &values);
    }

    fn assume_cls_ctor(&mut self, skip: &[Bus], c: usize) {
        let [slot, nf] = self.ctor[c];
        self.b
            .assume_unless(skip, Bus::NpClsCtor, &[c as u64, 0, slot, nf]);
    }

    /// The row of case `rule` (`np-recursor-rec-*`) of recursor `r` and its premises, except
    /// those of `skip` (`NpShape`, `NpNestedOk`, `NpRecTy` are stated by hand too). C44 is
    /// `-eq` where the stream type is the generated one, else `-at`, unless `rule` names it.
    fn rec_row(&mut self, r: usize, rule: &str, skip: &[Bus]) {
        let [_, _, _, _, ty, _, gty] = self.rec[r];
        let rule = if rule.ends_with("-eq") || rule.ends_with("-at") {
            rule.to_string()
        } else {
            format!("{rule}-{}", if ty == gty { "eq" } else { "at" })
        };
        let rule = rule.as_str();
        let t = self.terms;
        let [_, _, _, n_rules, ty, cls, gty] = self.rec[r];
        let mut fields = self.rec_fields(r);
        fields.extend(self.b.hdr_fields());
        fields.extend(named(&CLS, &self.cls[cls as usize]));
        let [k0_slot, k0_nf] = self.ctor[cls as usize];
        if rule.starts_with("np-recursor-rec-fields") {
            fields.extend([("k0_slot", k0_slot), ("k0_nf", k0_nf)]);
            self.assume_cls_ctor(skip, cls as usize);
        }
        fields.extend([
            ("inf_h", 3),
            ("inf_ty", t.s1),
            ("g_h", if gty == ty { 3 } else { 4 }),
            ("g_ty", t.s1),
        ]);
        self.b.row(rule, &fields);
        self.assume_rec(skip, r);
        self.b.assume_hdr(skip);
        self.assume_cls(skip, cls as usize);
        let b = &mut self.b;
        b.assume_unless(skip, Bus::NpInfer, &[3, 3, 0, ty, t.s1]);
        if gty != ty {
            b.assume_unless(skip, Bus::NpInfer, &[3, 4, 0, gty, t.s1]);
        }
        if rule.ends_with("-at") {
            b.assume_unless(skip, Bus::NpRecTy, &[r as u64]);
        }
        b.assume_unless(skip, Bus::NpGenRecTy, &[cls, gty]);
        b.assume_closed(skip, gty);
        b.assume_unless(skip, Bus::NpCmpAt, &[3, 0, ty, gty]);
        b.assume_unless(skip, Bus::NpShape, &[r as u64, n_rules]);
        b.assume_unless(skip, Bus::NpNestedOk, &[r as u64]);
    }

    /// The block of recursor 0 reshaped for the case `rule` of `recKExpected = false` (the
    /// default block is a type: `rec-prop`).
    fn for_case(rule: &str) -> Self {
        let mut s = Self::new();
        match rule {
            "np-recursor-rec-many" => {
                s.cls[0][6] = 2;
                s.rec[0][3] = 2;
            }
            "np-recursor-rec-k" => s.b.hdr[4] = 2,
            "np-recursor-rec-fields" => s.b.hdr[14] = 1,
            _ => (),
        }
        s
    }
}

const MISSING: &str = "missing structural premise NestedPublic(";

const PROP: &str = "np-recursor-rec-prop";
const OUTSIDE: &str = "np-recursor-rec-outside";

#[test]
fn rec() {
    let m = Mutations::new();
    // Accepted: recursor 1 (outside class, `NpRecTy`), and recursor 0 (member class, stored
    // type = generated type) in each case of `recKExpected = false`.
    let mut s = Recs::new();
    s.rec_row(1, OUTSIDE, &[]);
    s.b.rows.accept(&m);
    for rule in [
        "np-recursor-rec-many",
        "np-recursor-rec-k",
        PROP,
        "np-recursor-rec-fields",
    ] {
        let mut s = Recs::for_case(rule);
        s.rec_row(0, rule, &[]);
        s.b.rows.accept(&m);
    }
    // Rejected: each case at a block outside it.
    for (rule, reason) in [
        (OUTSIDE, "member class"),
        ("np-recursor-rec-many", "one constructor"),
        ("np-recursor-rec-k", "K-shaped block"),
        (PROP, "not a type"),
        ("np-recursor-rec-fields", "is a K target"),
    ] {
        let mut s = match rule {
            PROP => Recs::for_case("np-recursor-rec-fields"),
            "np-recursor-rec-fields" => {
                let mut s = Recs::for_case(rule);
                s.ctor[0][1] = 0;
                s
            }
            _ => Recs::new(),
        };
        s.rec_row(0, rule, &[]);
        s.b.rows.reject(
            &m,
            reason,
            Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
            rule,
        );
    }
    // Rejected: recursor 1's types differ, so `RecTypeAt` is read.
    let mut s = Recs::new();
    s.rec_row(1, OUTSIDE, &[Bus::NpRecTy]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRecTy("),
        Expect::Bus(Bus::NpRecTy),
        "rec without RecTypeAt",
    );
    // Rejected: the target is not the class's member.
    let mut s = Recs::new();
    s.rec[0][2] = 1;
    s.rec_row(0, PROP, &[]);
    s.b.rows.reject(
        &m,
        "target is not the class member",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec at a wrong target",
    );
    // Rejected, one equation of C38/C41 each: `rc.rP = nP + |slots|` (C38b, `recPrefix = 2`),
    // `rc.mI = rc.rP + M.nIdx` (C38c, the class with one index), the rule count against the
    // class's constructors (C41), and the inferred types' `Sort` shape (C37, C38h).
    let mut s = Recs::new();
    s.b.hdr[H_REC_PREFIX] = 2;
    s.rec_row(0, PROP, &[]);
    s.b.rows.reject(
        &m,
        "prefix is not nP + |slots|",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec at another rule prefix",
    );
    let mut s = Recs::new();
    s.cls[0][4] = 1;
    s.rec_row(0, PROP, &[]);
    s.b.rows.reject(
        &m,
        "major is not rP + nIdx",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec at another index count",
    );
    let mut s = Recs::new();
    s.terms.s1 = s.terms.t0;
    s.rec_row(1, OUTSIDE, &[]);
    s.b.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec typed by a non-sort",
    );
    // Rejected: without the generated type, its closedness (C38e–g), the comparison or the
    // shape prefix.
    for bus in [
        Bus::NpGenRecTy,
        Bus::NpLBB,
        Bus::NpNoFv,
        Bus::NpLpIn,
        Bus::NpCmpAt,
        Bus::NpShape,
        Bus::NpNestedOk,
    ] {
        let mut s = Recs::new();
        s.rec_row(0, PROP, &[bus]);
        s.b.rows
            .reject(&m, MISSING, Expect::Bus(bus), "rec without a premise");
    }
    // Rejected: `rec-outside` at a target other than `k` (`getD`'s `default`).
    let mut s = Recs::new();
    s.rec[1][2] = 0;
    s.rec_row(1, OUTSIDE, &[]);
    s.b.rows.reject(
        &m,
        "target is not the class member",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec-outside at another target",
    );
    // Rejected: each secondary guard of `rec-k`, `rec-prop` and `rec-fields` (the cases the
    // earlier `&&` arms or the `[c]` pattern already decide).
    for (block, rule, reason) in [
        (
            "np-recursor-rec-many",
            "np-recursor-rec-k",
            "not one constructor",
        ),
        ("np-recursor-rec-many", PROP, "not one constructor"),
        ("np-recursor-rec-k", PROP, "not one member"),
        (
            "np-recursor-rec-many",
            "np-recursor-rec-fields",
            "not one constructor",
        ),
        (
            "np-recursor-rec-k",
            "np-recursor-rec-fields",
            "not one member",
        ),
        (PROP, "np-recursor-rec-fields", "not a proposition"),
    ] {
        let mut s = Recs::for_case(block);
        s.rec_row(0, rule, &[]);
        s.b.rows.reject(
            &m,
            reason,
            Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
            rule,
        );
    }
    // C44 by disjunct: `-at` holds at equal ids too (`RecTypeAt` read), `-eq` refuses unequal
    // ids, and `-at` refuses a missing `RecTypeAt` even at equal ids.
    let mut s = Recs::new();
    s.rec_row(0, "np-recursor-rec-prop-at", &[]);
    s.b.rows.accept(&m);
    let mut s = Recs::new();
    s.rec_row(1, "np-recursor-rec-outside-eq", &[]);
    s.b.rows.reject(
        &m,
        "stream type is not the generated one",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec-eq at another type",
    );
    let mut s = Recs::new();
    s.rec_row(0, "np-recursor-rec-prop-at", &[Bus::NpRecTy]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRecTy("),
        Expect::Bus(Bus::NpRecTy),
        "rec-at without RecTypeAt",
    );
    // Rejected: the C41 count alone (`rec-prop` with two rules for one constructor).
    let mut s = Recs::new();
    s.rec[0][3] = 2;
    s.rec_row(0, PROP, &[]);
    s.b.rows.reject(
        &m,
        "rule count is not the class's constructor count",
        Expect::Air(air_of(&m, "np-recursor-rec-prop-eq")),
        "rec with a rule short",
    );
}

impl Recs {
    /// `NpShape(K, r, 0)` and the step over rule 0.
    fn shape_rows(&mut self, r: usize, skip: &[Bus]) {
        self.b.row("np-recursor-shape-nil", &[("r", r as u64)]);
        let mut fields = self.rec_fields(r);
        fields.push(("j", 0));
        fields.extend(named(&RULE, &self.rule[r]));
        self.b.row("np-recursor-shape-step", &fields);
        self.assume_rec(skip, r);
        self.assume_rule(skip, r);
        self.assume_cls_ctor(skip, self.rec[r][5] as usize);
    }
}

#[test]
fn shape() {
    let m = Mutations::new();
    let mut s = Recs::new();
    s.shape_rows(0, &[]);
    s.shape_rows(1, &[]);
    s.b.rows.accept(&m);
    // Rejected: rule 0 of recursor 1 names `Nat.succ`, the class's constructor `Nat.zero`.
    let mut s = Recs::new();
    s.ctor[1][0] = s.b.slots[1];
    s.shape_rows(1, &[]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpClsCtor("),
        Expect::Bus(Bus::NpClsCtor),
        "shape against another constructor",
    );
    // Rejected: a step without the prefix before it.
    let mut s = Recs::new();
    s.shape_rows(0, &[]);
    s.b.rows.remove("np-recursor-shape-nil", 0);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpShape("),
        Expect::Bus(Bus::NpShape),
        "shape step without nil",
    );
}

/// The `NpKeys(K, r, j, ·)` rows for the rules `ctors` of recursor `r`, up to `j2 = j`.
fn keys_rows(b: &mut Block, r: u64, ctors: &[u64], rhs: u64, j: usize) {
    for (i, &ctor) in ctors.iter().enumerate() {
        b.assume(Bus::NpRuleE, &[r, i as u64, ctor, 0, rhs, rhs]);
    }
    b.row("np-recursor-keys-nil", &[("r", r), ("j", j as u64)]);
    for j2 in 0..j {
        b.row(
            "np-recursor-keys-step",
            &[
                ("r", r),
                ("j", j as u64),
                ("j2", j2 as u64),
                ("ctor", ctors[j]),
                ("nf", 0),
                ("rhs", rhs),
                ("gen", rhs),
                ("ctor2", ctors[j2]),
                ("nf2", 0),
                ("rhs2", rhs),
                ("gen2", rhs),
            ],
        );
    }
}

#[test]
fn keys() {
    let m = Mutations::new();
    let mut b = Block::new();
    let [_, zero_c, succ_c, _] = b.slots;
    let rhs = b.rows.sort_zero();
    keys_rows(&mut b, 0, &[zero_c, succ_c], rhs, 1);
    b.rows.accept(&m);
    // Rejected: two rules of one recursor for `Nat.zero`.
    let mut b = Block::new();
    let zero_c = b.slots[1];
    let rhs = b.rows.sort_zero();
    keys_rows(&mut b, 0, &[zero_c, zero_c], rhs, 1);
    b.rows.reject(
        &m,
        "repeats a constructor",
        Expect::Air(air_of(&m, "np-recursor-keys-step")),
        "keys with a repeated constructor",
    );
}

#[test]
fn keys_nil() {
    let m = Mutations::new();
    let mut b = Block::new();
    b.row("np-recursor-keys-nil", &[("r", 0), ("j", 3)]);
    b.rows.accept(&m);
    // Rejected: `NpKeys(K, r, j, 0)` has no premise, so the control is a step above the
    // missing nil.
    let mut b = Block::new();
    let [_, zero_c, succ_c, _] = b.slots;
    let rhs = b.rows.sort_zero();
    keys_rows(&mut b, 0, &[zero_c, succ_c], rhs, 1);
    b.rows.remove("np-recursor-keys-nil", 0);
    b.rows.reject(
        &m,
        &format!("{MISSING}NpKeys("),
        Expect::Bus(Bus::NpKeys),
        "keys step without nil",
    );
}

impl Recs {
    fn nested_plain_row(&mut self, r: usize, skip: &[Bus]) {
        let mut fields = self.rec_fields(r);
        fields.extend(named(&CLS, &self.cls[self.rec[r][5] as usize]));
        self.b.row("np-recursor-nested-plain", &fields);
        self.assume_rec(skip, r);
        self.assume_cls(skip, self.rec[r][5] as usize);
    }

    /// The `np-recursor-nested-aux` row of recursor 1, with its `Spine` and `Concat` rows.
    fn nested_aux_row(&mut self, skip: &[Bus]) {
        let t = self.terms;
        let rp = self.b.hdr[H_REC_PREFIX];
        let n = self.rec[1][1];
        let (head, args) = spine(&mut self.b.rows, t.dom);
        assert_eq!(head, t.head1);
        let b0 = self.b.rows.bvar(0);
        let out = concat(&mut self.b.rows, &[t.s0], &[b0]);
        assert_eq!(out, self.b.rows.exprs(&args));
        let mut fields = self.rec_fields(1);
        fields.extend(self.b.hdr_fields());
        fields.extend(named(&CLS, &self.cls[1]));
        fields.extend([
            ("pins", t.ds1),
            ("lifted", t.ds1),
            ("bv", t.bv),
            ("pre", t.pre1),
            ("body", t.body1),
            ("dom", t.dom),
            ("head", t.head1),
            ("args", out),
            ("ea", self.b.rows.exprs(&[])),
            ("la", self.b.rows.levels(&[])),
        ]);
        self.b.row("np-recursor-nested-aux", &fields);
        self.assume_rec(skip, 1);
        self.b.assume_hdr(skip);
        self.assume_cls(skip, 1);
        let b = &mut self.b;
        // `abstractPrefix 1 0 (Sort 0) = Sort 0` and `liftLooseBVars 1 0 (Sort 0) = Sort 0`.
        let rows = &mut b.rows;
        let (ea, la) = (rows.exprs(&[]), rows.levels(&[]));
        rows.assume(Bus::NpMap, &[6, rp, 0, 0, ea, la, t.ds1, t.ds1]);
        if !skip.contains(&Bus::NpMap) {
            rows.assume(Bus::NpMap, &[2, n, 0, 0, ea, la, t.ds1, t.ds1]);
        }
        if !skip.contains(&Bus::NpStrip) {
            rows.assume(Bus::NpStrip, &[t.t1, rp + n, t.pre1, t.body1]);
        }
        if !skip.contains(&Bus::NpBvarSeq) {
            rows.assume(Bus::NpBvarSeq, &[t.bv, n]);
        }
    }
}

#[test]
fn nested_plain() {
    let m = Mutations::new();
    let mut s = Recs::new();
    s.nested_plain_row(0, &[]);
    s.b.rows.accept(&m);
    // Rejected: recursor 1's class is outside (`generatedFire` is `.nested`).
    let mut s = Recs::new();
    s.nested_plain_row(1, &[]);
    s.b.rows.reject(
        &m,
        "outside class",
        Expect::Air(air_of(&m, "np-recursor-nested-plain")),
        "plain firing at an outside class",
    );
}

#[test]
fn nested_aux() {
    let m = Mutations::new();
    let mut s = Recs::new();
    s.nested_aux_row(&[]);
    s.b.rows.accept(&m);
    // Rejected: without `stripPis`, the index variables or the lifted pins.
    for bus in [Bus::NpStrip, Bus::NpBvarSeq, Bus::NpMap] {
        let mut s = Recs::new();
        s.nested_aux_row(&[bus]);
        s.b.rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            "nested-aux without a premise",
        );
    }
    // Rejected: the major's head levels are not the class's (`us == lvls` fails).
    let mut s = Recs::new();
    s.cls[1][1] = s.b.rows.levels(&[]);
    s.nested_aux_row(&[]);
    s.b.rows.reject(
        &m,
        "levels differ",
        Expect::Air(air_of(&m, "np-recursor-nested-aux")),
        "nested-aux at other levels",
    );
    // Rejected: a member class is `.plain`.
    let mut s = Recs::new();
    s.cls[1][5] = 1;
    s.nested_aux_row(&[]);
    s.b.rows.reject(
        &m,
        "member class",
        Expect::Air(air_of(&m, "np-recursor-nested-aux")),
        "nested-aux at a member class",
    );
}

impl Recs {
    /// `RecTypeAt` for recursor 1 (`n = mI + 1 = 3`): the `recty` row and the domain chain.
    fn recty_rows(&mut self, skip: &[Bus]) {
        let t = self.terms;
        let n = self.b.hdr[H_REC_PREFIX] + self.rec[1][1] + 1;
        let (sfvs, gfvs) = (self.b.rows.exprs(&t.sfvs), self.b.rows.exprs(&t.gfvs));
        let opened = [
            ("sfvs", sfvs),
            ("srest", t.s0),
            ("gfvs", gfvs),
            ("grest", t.sp),
        ];
        let mut fields = self.rec_fields(1);
        fields.extend(self.b.hdr_fields());
        fields.extend(opened);
        fields.extend([("inf_h", 2), ("inf_ty", t.s1), ("st_h", 5)]);
        self.b.row("np-recursor-recty", &fields);
        self.b.row("np-recursor-rectydom-nil", &[("r", 1)]);
        for j in 0..n as usize {
            get(&mut self.b.rows, &t.sfvs, j);
            let mut fields = self.rec_fields(1);
            fields.push(("j", j as u64));
            fields.extend(self.b.hdr_fields());
            fields.extend(opened);
            fields.extend([("x", t.sfvs[j]), ("y", t.gfvs[j]), ("st_h", 1)]);
            self.b.row("np-recursor-rectydom-step", &fields);
            let ty = match self.b.rows.expr(t.sfvs[j]).node {
                ExprNode::Fvar { ty, .. } => ty,
                _ => unreachable!(),
            };
            self.b
                .assume_unless(skip, Bus::NpStream, &[4, 1, j as u64, ty, ty]);
        }
        self.assume_rec(skip, 1);
        self.b.assume_hdr(skip);
        let b = &mut self.b;
        b.assume_unless(skip, Bus::NpInfer, &[4, 2, 0, t.t1, t.s1]);
        b.assume_closed(skip, t.t1);
        b.assume_no_fv(skip, t.g1);
        b.assume_unless(skip, Bus::NpStream, &[4, 5, n, t.s0, t.sp]);
        if !skip.contains(&Bus::NpOpen) {
            b.rows.assume(Bus::NpOpen, &[t.t1, n, 0, sfvs, t.s0]);
            b.rows.assume(Bus::NpOpen, &[t.g1, n, 0, gfvs, t.sp]);
        }
    }
}

#[test]
fn recty() {
    let m = Mutations::new();
    let mut s = Recs::new();
    s.recty_rows(&[]);
    s.b.rows.accept(&m);
    // Rejected: the residues are not compared.
    let mut s = Recs::new();
    s.recty_rows(&[Bus::NpStream]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpStream("),
        Expect::Bus(Bus::NpStream),
        "recty without the comparisons",
    );
    // Rejected: `RecTypeAt.closed` not established.
    for bus in [Bus::NpLBB, Bus::NpNoFv, Bus::NpLpIn] {
        let mut s = Recs::new();
        s.recty_rows(&[bus]);
        s.b.rows
            .reject(&m, MISSING, Expect::Bus(bus), "recty without closedness");
    }
}

#[test]
fn rectydom() {
    let m = Mutations::new();
    // Accepted with the `recty` chain; rejected when the chain stops short of `n`.
    let mut s = Recs::new();
    s.recty_rows(&[]);
    s.b.rows.accept(&m);
    let mut s = Recs::new();
    s.recty_rows(&[]);
    s.b.rows.remove("np-recursor-rectydom-step", 2);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRecTyDom("),
        Expect::Bus(Bus::NpRecTyDom),
        "recty with a short domain chain",
    );
    // Rejected: domain 2 read at another variable than the opened telescope's third.
    let mut s = Recs::new();
    s.recty_rows(&[]);
    let x1 = s.terms.sfvs[1];
    s.b.rows.set("np-recursor-rectydom-step", 2, "x", x1);
    s.b.rows.set("np-recursor-rectydom-step", 2, "y", x1);
    let s0 = s.terms.s0;
    s.b.assume(Bus::NpStream, &[4, 1, 2, s0, s0]);
    s.b.rows.reject(
        &m,
        "missing structural premise Get(",
        Expect::Bus(Bus::Get),
        "rectydom at another entry",
    );
}

impl Recs {
    /// The `NpResAll(K, r, 0, rbs, ·)` rows over `rbs = [Sort 0, Sort 0]`.
    fn resall_rows(&mut self, r: usize, skip: &[Bus]) {
        let t = self.terms;
        let base = [("r", r as u64), ("j", 0), ("rbs", t.rbs)];
        self.b.row(
            "np-recursor-resall-nil",
            &[&base[..], &[("len", 2)]].concat(),
        );
        for i in [1, 0] {
            get(&mut self.b.rows, &[t.s0, t.s0], i);
            let fields = [&base[..], &[("i", i as u64), ("b", t.s0)]].concat();
            self.b.row("np-recursor-resall-step", &fields);
        }
        self.b.assume_unless(skip, Bus::NpRes, &[2, t.s0]);
    }
}

#[test]
fn resall() {
    let m = Mutations::new();
    let mut s = Recs::new();
    s.resall_rows(0, &[]);
    s.b.rows.accept(&m);
    // Rejected: a binder that does not resolve.
    let mut s = Recs::new();
    s.resall_rows(0, &[Bus::NpRes]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRes("),
        Expect::Bus(Bus::NpRes),
        "resall without ResolvesAt",
    );
    // Rejected: the chain closed before the last binder (`len` is not `|rbs|`).
    let mut s = Recs::new();
    let rbs = s.terms.rbs;
    s.b.row(
        "np-recursor-resall-nil",
        &[("r", 0), ("j", 0), ("rbs", rbs), ("len", 1)],
    );
    s.b.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-recursor-resall-nil")),
        "resall closed early",
    );
}

impl Recs {
    /// The `np-recursor-rule` row of rule 0 of recursor `r`, its `NpKeys` nil row, and its
    /// premises (the `NpResAll` chain and `NpRuleAgree` stated by hand).
    fn rule_row(&mut self, r: usize, skip: &[Bus]) {
        let [_, _, rhs, gen] = self.rule[r];
        let c45 = if rhs == gen { "eq" } else { "at" };
        self.rule_row_as(r, c45, skip);
    }

    /// [`Recs::rule_row`] at the C45 disjunct `c45` (`eq` or `at`).
    fn rule_row_as(&mut self, r: usize, c45: &str, skip: &[Bus]) {
        let t = self.terms;
        let [_, nf, rhs, gen] = self.rule[r];
        let cls = self.rec[r][5];
        let [x_slot, x_nf] = self.ctor[cls as usize];
        let mut fields = vec![("j", 0)];
        fields.extend(named(&RULE, &self.rule[r]));
        fields.extend(self.rec_fields(r));
        fields.extend(self.b.hdr_fields());
        fields.extend(self.b.hdr_a_fields());
        fields.extend([
            ("x_slot", x_slot),
            ("x_nf", x_nf),
            ("x_ty_d", t.t0),
            ("x_ty_n", t.t0),
            ("x_s", 0),
            ("rbs", t.rbs),
            ("gbody", t.r0_body(gen, &self.b.rows)),
            ("rds", t.rbs),
            ("rbody", t.r0_body(rhs, &self.b.rows)),
            ("inf_h", 6),
            ("inf_ty", t.tr),
        ]);
        self.b.row(&format!("np-recursor-rule-{c45}"), &fields);
        self.b
            .row("np-recursor-keys-nil", &[("r", r as u64), ("j", 0)]);
        self.assume_rule(skip, r);
        self.assume_rec(skip, r);
        self.b.assume_hdr(skip);
        self.b.assume_hdr_a(skip);
        let rec_lv = self.b.hdr_a[7];
        let rp = self.b.hdr[H_REC_PREFIX];
        let binders = self.b.hdr[H_N_P] + self.b.hdr[7] + x_nf;
        let b = &mut self.b;
        b.assume_unless(skip, Bus::NpGenCtor, &[cls, 0, x_slot, x_nf, t.t0, t.t0, 0]);
        b.assume_unless(skip, Bus::NpGenRule, &[cls, 0, rec_lv, gen]);
        b.assume_closed(skip, gen);
        b.assume_unless(skip, Bus::NpResAll, &[r as u64, 0, t.rbs, 0]);
        b.assume_unless(skip, Bus::NpInfer, &[4, 6, 0, gen, t.tr]);
        if !skip.contains(&Bus::NpStripL) {
            let gbody = t.r0_body(gen, &b.rows);
            b.rows.assume(Bus::NpStripL, &[gen, binders, t.rbs, gbody]);
            if (rhs, rp + nf) != (gen, binders) {
                let rbody = t.r0_body(rhs, &b.rows);
                b.rows.assume(Bus::NpStripL, &[rhs, rp + nf, t.rbs, rbody]);
            }
        }
        if c45 == "at" {
            b.assume_unless(skip, Bus::NpRuleAgree, &[r as u64, 0]);
        }
    }
}

impl Terms {
    /// The body of `λ _ _, body` (`R0`, `R1`).
    fn r0_body(&self, lam: u64, rows: &Rows) -> u64 {
        let ExprNode::Lam { body, .. } = rows.expr(lam).node else {
            unreachable!()
        };
        let ExprNode::Lam { body, .. } = rows.expr(body).node else {
            unreachable!()
        };
        body
    }
}

#[test]
fn rule() {
    let m = Mutations::new();
    // Accepted: rule 0 of recursor 0 (`rhs = g`) and of recursor 1 (`RuleAgreeAt`).
    let mut s = Recs::new();
    s.rule_row(0, &[]);
    s.rule_row(1, &[]);
    s.b.rows.accept(&m);
    // Rejected: the stream's right-hand side differs from the generated one and does not
    // agree with it.
    let mut s = Recs::new();
    s.rule_row(1, &[Bus::NpRuleAgree]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRuleAgree("),
        Expect::Bus(Bus::NpRuleAgree),
        "rule without RuleAgreeAt",
    );
    // C45 by disjunct: `-at` holds at equal ids too, `-eq` refuses unequal ids.
    let mut s = Recs::new();
    s.rule_row_as(0, "at", &[]);
    s.b.rows.accept(&m);
    let mut s = Recs::new();
    s.rule_row_as(1, "eq", &[]);
    s.b.rows.reject(
        &m,
        "rule is not the generated one",
        Expect::Air(air_of(&m, "np-recursor-rule-eq")),
        "rule-eq at another right-hand side",
    );
    // Rejected: without the generated rule, its binders' resolution or its typing.
    for bus in [Bus::NpGenRule, Bus::NpResAll, Bus::NpInfer, Bus::NpStripL] {
        let mut s = Recs::new();
        s.rule_row(0, &[bus]);
        s.b.rows
            .reject(&m, MISSING, Expect::Bus(bus), "rule without a premise");
    }
    // Rejected: the generated rule's closedness not established (C39c–e).
    for bus in [Bus::NpLBB, Bus::NpNoFv, Bus::NpLpIn] {
        let mut s = Recs::new();
        s.rule_row(0, &[bus]);
        s.b.rows
            .reject(&m, MISSING, Expect::Bus(bus), "rule without closedness");
    }
}

impl Recs {
    /// The `np-recursor-agree` row of rule 0 of recursor 1.
    fn agree_row(&mut self, skip: &[Bus]) {
        let t = self.terms;
        let [_, _, rhs, gen] = self.rule[1];
        let mut fields = vec![("r", 1), ("j", 0)];
        fields.extend(named(&RULE, &self.rule[1]));
        fields.extend(self.b.hdr_fields());
        fields.extend([
            ("ts", t.tr),
            ("tg", t.tr),
            ("h1", 1),
            ("h2", 2),
            ("h3", 3),
            ("h4", 4),
        ]);
        self.b.row("np-recursor-agree", &fields);
        self.assume_rule(skip, 1);
        self.b.assume_hdr(skip);
        let b = &mut self.b;
        b.assume_closed(skip, rhs);
        b.assume_no_fv(skip, gen);
        b.assume_unless(skip, Bus::NpInfer, &[4, 1, 0, rhs, t.tr]);
        b.assume_unless(skip, Bus::NpInfer, &[4, 2, 0, gen, t.tr]);
        b.assume_unless(skip, Bus::NpStream, &[4, 3, 0, t.tr, t.tr]);
        b.assume_unless(skip, Bus::NpStream, &[4, 4, 0, rhs, gen]);
    }
}

#[test]
fn agree() {
    let m = Mutations::new();
    let mut s = Recs::new();
    s.agree_row(&[]);
    s.b.rows.accept(&m);
    let mut s = Recs::new();
    s.agree_row(&[Bus::NpStream]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpStream("),
        Expect::Bus(Bus::NpStream),
        "agree without the comparisons",
    );
    // Rejected: `RuleAgreeAt.closed` not established.
    for bus in [Bus::NpLBB, Bus::NpNoFv, Bus::NpLpIn] {
        let mut s = Recs::new();
        s.agree_row(&[bus]);
        s.b.rows
            .reject(&m, MISSING, Expect::Bus(bus), "agree without closedness");
    }
}

/// The loop rows over the two recursors (one rule each), with `NpRuleOk` and `NpRecOk` stated
/// by hand unless `own` is set (then the caller derives them).
fn recs_loop(s: &mut Recs, own: bool) {
    let b = &mut s.b;
    b.row("np-recursor-recsstep-nil", &[]);
    for r in 0..2u64 {
        b.row("np-recursor-recsstep-rule", &[("r", r), ("j", 0)]);
        let mut fields = vec![("r", r), ("j", 1)];
        fields.extend(named(&REC, &s.rec[r as usize]));
        b.row("np-recursor-recsstep-next", &fields);
        if !own {
            b.assume(Bus::NpRuleOk, &[r, 0]);
            b.assume(Bus::NpRecOk, &[r]);
        }
    }
    let fields = b.hdr_fields();
    b.row("np-recursor-done", &fields);
}

#[test]
fn recsstep() {
    let m = Mutations::new();
    let mut s = Recs::new();
    recs_loop(&mut s, false);
    for r in 0..2 {
        s.assume_rec(&[], r);
    }
    s.b.assume_hdr(&[]);
    s.b.rows.accept(&m);
    // Rejected: recursor 0 advances before its rule is done.
    let mut s = Recs::new();
    recs_loop(&mut s, false);
    for r in 0..2 {
        s.assume_rec(&[], r);
    }
    s.b.assume_hdr(&[]);
    s.b.rows.remove("np-recursor-recsstep-rule", 0);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRecsStep("),
        Expect::Bus(Bus::NpRecsStep),
        "recursor loop skipping a rule",
    );
    // Rejected: recursor 0 advances at `j = 0`, below its one rule.
    let mut s = Recs::new();
    let mut fields = vec![("r", 0), ("j", 0)];
    fields.extend(named(&REC, &s.rec[0]));
    s.b.row("np-recursor-recsstep-nil", &[]);
    s.b.row("np-recursor-recsstep-next", &fields);
    s.assume_rec(&[], 0);
    s.b.assume(Bus::NpRecOk, &[0]);
    s.b.rows.reject(
        &m,
        "before the last rule",
        Expect::Air(air_of(&m, "np-recursor-recsstep-next")),
        "recursor loop advancing early",
    );
}

#[test]
fn done() {
    let m = Mutations::new();
    // Accepted: the whole family on the block (every rule above derives its own facts).
    let mut s = Recs::new();
    whole_family(&mut s);
    s.b.rows.accept(&m);
    // Rejected: closed at `nRecs = 3` when two recursors are done.
    let mut s = Recs::new();
    s.b.hdr[5] = 3;
    recs_loop(&mut s, false);
    for r in 0..2 {
        s.assume_rec(&[], r);
    }
    s.b.assume_hdr(&[]);
    s.b.rows.reject(
        &m,
        &format!("{MISSING}NpRecsStep("),
        Expect::Bus(Bus::NpRecsStep),
        "recursor loop closed past the last recursor",
    );
}

/// The family's own facts, which [`whole_family`] derives instead of stating them.
const OWN: &[Bus] = &[
    Bus::NpShape,
    Bus::NpNestedOk,
    Bus::NpRecTy,
    Bus::NpResAll,
    Bus::NpRuleAgree,
];

/// Every recursor rule of the block, deriving `NpRecsDone(K)`: the premises of other families
/// are stated by hand (some twice, which states one fact), the family's own facts come from its
/// rows.
fn whole_family(s: &mut Recs) {
    for r in 0..2 {
        s.rec_row(r, [PROP, OUTSIDE][r], OWN);
        s.shape_rows(r, OWN);
        s.nested_plain_or_aux(r);
        s.rule_row(r, OWN);
        s.resall_rows(r, OWN);
    }
    s.recty_rows(OWN);
    s.agree_row(OWN);
    recs_loop(s, true);
}

impl Recs {
    fn nested_plain_or_aux(&mut self, r: usize) {
        if r == 0 {
            self.nested_plain_row(0, OWN);
        } else {
            self.nested_aux_row(OWN);
        }
    }
}

/// A small level from the seed.
fn level(seed: &mut u64) -> ClLevel {
    *seed = next(*seed);
    match (*seed >> 33) % 3 {
        0 => ClLevel::Zero,
        1 => ClLevel::Param(0),
        _ => vlean_conleche::level::succ(ClLevel::Param(1)),
    }
}

fn next(seed: u64) -> u64 {
    seed.wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407)
}

/// On 40 generated classes and stored types, `NpNestedOk(K, r)` is derived (`plain` or `aux`)
/// exactly when con-leche's `streamNestedOk ty mI rP (generatedFire M rP)` holds, and both
/// checkers accept the derivations. The types are built near the firing shape and then
/// perturbed, so every failure case of `streamNestedOk` is reached: too few binders, a body
/// that is not a Pi, a head that is not a constant, other levels, other arguments.
#[test]
fn nested_ok_agrees_with_conleche() {
    let m = Mutations::new();
    let mut b = Block::new();
    let nat = b.slots[0];
    let rp = b.hdr[H_REC_PREFIX];
    let mut seed = 11;
    let (mut derived, mut refused) = (0, 0);
    for case in 0..40u64 {
        seed = next(seed);
        let n_idx = (seed >> 35) % 3;
        let member = ((seed >> 40) % 4 == 0).then_some(0);
        let lvls = vec![level(&mut seed)];
        let ds = vec![cl::sort0(), cl::bvar(case % 2)];
        let major = TargetMajor {
            ind: nat,
            lvls: lvls.clone(),
            ds: ds.clone(),
            n_pc: 2,
            n_idx,
            member,
            ..TargetMajor::default()
        };
        let mi = rp + n_idx;
        // The firing domain at the major, then one perturbation chosen by the seed.
        let n = mi - rp;
        let mut args: Vec<Cl> = ds
            .iter()
            .map(|d| cl::lift_loose_bvars(n, 0, &cl::abstract_prefix(rp, 0, d)))
            .collect();
        args.extend((0..n).map(|i| cl::bvar(n - 1 - i)));
        let mut head_lvls = lvls.clone();
        let mut binders = mi;
        let mut head = cl::cnst(nat, head_lvls.clone());
        let mut body_pi = true;
        match (seed >> 45) % 7 {
            0 => binders = mi.saturating_sub(1),
            1 => body_pi = false,
            2 => head = cl::sort0(),
            3 => {
                head_lvls = vec![ClLevel::Zero, ClLevel::Zero];
                head = cl::cnst(nat, head_lvls.clone());
            }
            4 => args.reverse(),
            _ => (),
        }
        let dom = cl::mk_app_n(head, &args);
        let mut ty = if body_pi {
            cl::pi(dom, cl::sort0())
        } else {
            dom
        };
        for _ in 0..binders {
            ty = cl::pi(cl::sort0(), ty);
        }
        let fire = generated_fire(&major, rp);
        let expected = stream_nested_ok(&ty, mi, rp, &fire);
        let got = nested_ok_rows(&mut b, case, &ty, &major);
        assert_eq!(got, expected, "case {case}");
        if got {
            derived += 1;
        } else {
            refused += 1;
        }
    }
    assert!(
        derived >= 10 && refused >= 10,
        "{derived} derived, {refused} refused"
    );
    b.rows.accept(&m);
}

/// The rows deriving `NpNestedOk(K, r)` for recursor `r` of class `r` with stored type `ty` and
/// major `major`, read literally from the `nested` rules: `plain` at a member class, `aux`
/// otherwise when every premise holds. Returns whether a row was added.
fn nested_ok_rows(b: &mut Block, r: u64, ty: &Cl, major: &TargetMajor) -> bool {
    let rp = b.hdr[H_REC_PREFIX];
    let rows = &mut b.rows;
    let lvls = store_levels(rows, &major.lvls);
    let ds = store_all(rows, &major.ds);
    let ty_id = store(rows, ty);
    let s0 = rows.sort_zero();
    let member = major.member.map_or(0, |t| t + 1);
    let rec = [b.slots[3], major.n_idx, 0, 1, ty_id, r, ty_id];
    let class = [major.ind, lvls, ds, major.n_pc, major.n_idx, member, 1, s0];
    let mut fields = vec![("r", r)];
    fields.extend(named(&REC, &rec));
    fields.extend(named(&CLS, &class));
    if member != 0 {
        b.assume(Bus::NpRecE, &[&[r][..], &rec].concat());
        b.assume(Bus::NpCls, &[&[r][..], &class].concat());
        b.row("np-recursor-nested-plain", &fields);
        return true;
    }
    let mi = rp + major.n_idx;
    let n = major.n_idx;
    let Some((pre, Cl::ForallE(dom, _))) = cl::strip_pis(mi, ty) else {
        return false;
    };
    let Cl::Const(_, us) = cl::get_app_fn(&dom) else {
        return false;
    };
    if *us != major.lvls {
        return false;
    }
    let pins: Vec<_> = major
        .ds
        .iter()
        .map(|x| cl::abstract_prefix(rp, 0, x))
        .collect();
    let lifted: Vec<_> = pins.iter().map(|x| cl::lift_loose_bvars(n, 0, x)).collect();
    let bv: Vec<_> = (0..n).map(|i| cl::bvar(n - 1 - i)).collect();
    if cl::get_app_args(&dom) != [lifted.clone(), bv.clone()].concat() {
        return false;
    }
    let rows = &mut b.rows;
    let (dom_id, pins_id, lifted_id) = (
        store(rows, &dom),
        store_all(rows, &pins),
        store_all(rows, &lifted),
    );
    let body = store(rows, &cl::strip_pis(mi, ty).unwrap().1);
    let pre_id = store_all(rows, &pre);
    let (head, _) = spine(rows, dom_id);
    let lifted_ids: Vec<_> = lifted.iter().map(|x| store(rows, x)).collect();
    let bv_ids: Vec<_> = bv.iter().map(|x| store(rows, x)).collect();
    let args = concat(rows, &lifted_ids, &bv_ids);
    let bv_id = rows.exprs(&bv_ids);
    fields.extend(b.hdr_fields());
    fields.extend([
        ("pins", pins_id),
        ("lifted", lifted_id),
        ("bv", bv_id),
        ("pre", pre_id),
        ("body", body),
        ("dom", dom_id),
        ("head", head),
        ("args", args),
        ("ea", b.rows.exprs(&[])),
        ("la", b.rows.levels(&[])),
    ]);
    b.row("np-recursor-nested-aux", &fields);
    b.assume(Bus::NpRecE, &[&[r][..], &rec].concat());
    b.assume(Bus::NpCls, &[&[r][..], &class].concat());
    let rows = &mut b.rows;
    let (ea, la) = (rows.exprs(&[]), rows.levels(&[]));
    rows.assume(Bus::NpMap, &[6, rp, 0, 0, ea, la, ds, pins_id]);
    rows.assume(Bus::NpMap, &[2, n, 0, 0, ea, la, pins_id, lifted_id]);
    rows.assume(Bus::NpStrip, &[ty_id, mi, pre_id, body]);
    rows.assume(Bus::NpBvarSeq, &[bv_id, n]);
    b.assume_hdr(&[]);
    true
}

/// The review's premise-by-premise controls of `rec`, `rule`, `recty`, `agree` and
/// `nested-aux`.
#[test]
fn premises_one_at_a_time() {
    let m = Mutations::new();
    // `rec` at `cls ≥ nCls`: recursor 1 (class 1) with `nCls = 1`.
    let mut s = Recs::new();
    s.b.hdr[8] = 1;
    s.rec_row(1, OUTSIDE, &[]);
    s.b.rows.reject_at(
        &m,
        "class out of range",
        &[],
        &[Bus::Range12],
        "rec at cls = nCls",
    );
    // `rec` with the generated type's type not a sort.
    let mut s = Recs::new();
    s.rec_row(1, OUTSIDE, &[]);
    let (t0, g1) = (s.terms.t0, s.terms.g1);
    s.b.assume(Bus::NpInfer, &[3, 4, 0, g1, t0]);
    s.b.rows.set("np-recursor-rec-outside-at", 0, "g_ty", t0);
    s.b.rows.reject_at(
        &m,
        "shape mismatch",
        &["group-np-recursor"],
        &[],
        "rec with a generated type not typed by a sort",
    );
    // `rule` without its keys, its generated constructor, or the right-hand side's binders.
    let mut s = Recs::new();
    s.rule_row(0, &[]);
    s.b.rows.remove("np-recursor-keys-nil", 0);
    s.b.rows.reject_at(
        &m,
        &format!("{MISSING}NpKeys("),
        &[],
        &[Bus::NpKeys],
        "rule without its keys",
    );
    let mut s = Recs::new();
    s.rule_row(0, &[Bus::NpGenCtor]);
    s.b.rows.reject_at(
        &m,
        &format!("{MISSING}NpGenCtor("),
        &[],
        &[Bus::NpGenCtor],
        "rule without its generated constructor",
    );
    let r1 = Recs::new().rule[1][2];
    let s = super::harness::dropping(
        move |bus, v| bus == Bus::NpStripL && v[0] == r1,
        || {
            let mut s = Recs::new();
            s.rule_row(1, &[]);
            s
        },
    );
    s.b.rows.reject_at(
        &m,
        &format!("{MISSING}NpStripL("),
        &[],
        &[Bus::NpStripL],
        "rule without the right-hand side's binders",
    );
    // `recty` and `agree` with one side's `hasFvar` or one comparison left out.
    let t = Recs::new().terms;
    let [_, _, rhs, gen] = Recs::new().rule[1];
    let cases: Vec<(&str, Box<dyn Fn(Bus, &[u64]) -> bool>, bool)> = vec![
        (
            "recty: stream side NpNoFv",
            Box::new(move |b, v| b == Bus::NpNoFv && v[0] == t.t1),
            true,
        ),
        (
            "recty: generated side NpNoFv",
            Box::new(move |b, v| b == Bus::NpNoFv && v[0] == t.g1),
            true,
        ),
        (
            "recty: residue comparison",
            Box::new(|b, v| b == Bus::NpStream && v[3] == 5),
            true,
        ),
        (
            "recty: first domain comparison",
            Box::new(|b, v| b == Bus::NpStream && v[3] == 1 && v[4] == 0),
            true,
        ),
        (
            "agree: stream side NpNoFv",
            Box::new(move |b, v| b == Bus::NpNoFv && v[0] == rhs),
            false,
        ),
        (
            "agree: generated side NpNoFv",
            Box::new(move |b, v| b == Bus::NpNoFv && v[0] == gen),
            false,
        ),
        (
            "agree: type comparison",
            Box::new(|b, v| b == Bus::NpStream && v[3] == 3),
            false,
        ),
        (
            "agree: rule comparison",
            Box::new(|b, v| b == Bus::NpStream && v[3] == 4),
            false,
        ),
    ];
    for (label, drop, recty) in cases {
        let s = super::harness::dropping(drop, move || {
            let mut s = Recs::new();
            if recty {
                s.recty_rows(&[]);
            } else {
                s.agree_row(&[]);
            }
            s
        });
        let (reason, bus) = if label.ends_with("NpNoFv") {
            ("NpNoFv(", Bus::NpNoFv)
        } else {
            ("NpStream(", Bus::NpStream)
        };
        s.b.rows
            .reject_at(&m, &format!("{MISSING}{reason}"), &[], &[bus], label);
    }
    // `nested-aux`: without the op-6 map, at a body that is not a `∀`, at a head that is not
    // a constant, and at a `Concat` that is not the lifted pins and index variables.
    let s = super::harness::dropping(
        |bus, v| bus == Bus::NpMap && v[0] == 6,
        || {
            let mut s = Recs::new();
            s.nested_aux_row(&[]);
            s
        },
    );
    s.b.rows.reject_at(
        &m,
        &format!("{MISSING}NpMap(6,"),
        &[],
        &[Bus::NpMap],
        "nested-aux without the op-6 map",
    );
    let mut s = Recs::new();
    s.nested_aux_row(&[]);
    let (t1, pre1, s0, rp, n) = (
        s.terms.t1,
        s.terms.pre1,
        s.terms.s0,
        s.b.hdr[H_REC_PREFIX],
        s.rec[1][1],
    );
    s.b.rows.assume(Bus::NpStrip, &[t1, rp + n, pre1, s0]);
    s.b.rows.set("np-recursor-nested-aux", 0, "body", s0);
    s.b.rows.reject_at(
        &m,
        "shape mismatch",
        &["group-np-recursor"],
        &[],
        "nested-aux at a body not a pi",
    );
    let mut s = Recs::new();
    s.nested_aux_row(&[]);
    let s0 = s.terms.s0;
    s.b.rows.set("np-recursor-nested-aux", 0, "head", s0);
    s.b.rows.reject_at(
        &m,
        "missing structural premise Spine(",
        &["group-np-recursor"],
        &[Bus::Spine],
        "nested-aux at a head not a constant",
    );
    let mut s = Recs::new();
    s.nested_aux_row(&[]);
    let (ds1, s1) = (s.terms.ds1, s.terms.s1);
    let other = s.b.rows.exprs(&[s1]);
    let (ea, la) = (s.b.rows.exprs(&[]), s.b.rows.levels(&[]));
    s.b.rows
        .assume(Bus::NpMap, &[2, n, 0, 0, ea, la, ds1, other]);
    s.b.rows.set("np-recursor-nested-aux", 0, "lifted", other);
    s.b.rows.reject_at(
        &m,
        "missing structural premise Concat(",
        &[],
        &[Bus::Concat],
        "nested-aux at another concatenation",
    );
}
