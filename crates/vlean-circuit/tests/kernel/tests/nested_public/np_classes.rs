//! Controls of the `classes` rules (`docs/nested-public/classes.md`): per rule, an accepted control
//! and a rejected control built with `super::harness::Rows`, and a comparison of each relation
//! with its `vlean-conleche` mirror.

use vlean_circuit::air::Bus;
use vlean_conleche::classes as cl;
use vlean_conleche::env as cenv;
use vlean_conleche::expr::{self as ce, Expr as Cl};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/classes.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-classes-findn-miss-end",
    "np-classes-findn-hit",
    "np-classes-findn-step",
    "np-classes-crih-nil",
    "np-classes-crih-hit",
    "np-classes-crih-skip-head",
    "np-classes-crih-skip-motive-miss",
    "np-classes-crih-skip-motive-low",
    "np-classes-crih-skip-noargs",
    "np-classes-crih-skip-lasthead",
    "np-classes-crih-skip-below",
    "np-classes-crminor",
    "np-classes-npc-member",
    "np-classes-npc-ind",
    "np-classes-npc-other-kind",
    "np-classes-crslots-nil",
    "np-classes-crslots-motive",
    "np-classes-crslots-minor",
    "np-classes-crrecall-nil",
    "np-classes-crrecall-step",
    "np-classes-cread",
    "np-classes-memscan-nil",
    "np-classes-memscan-hit",
    "np-classes-memscan-miss",
    "np-classes-memscanall-nil",
    "np-classes-memscanall-step",
    "np-classes-motpos-nil",
    "np-classes-motpos-motive",
    "np-classes-motpos-minor",
    "np-classes-reccls",
    "np-classes-key",
    "np-classes-major-member",
    "np-classes-major-outside",
    "np-classes-clsctors-nil",
    "np-classes-clsctors-member",
    "np-classes-clsctors-outside",
    "np-classes-pins-member",
    "np-classes-pins-outside",
    "np-classes-pinsds-nil",
    "np-classes-pinsds-step",
    "np-classes-classes-step-nil",
    "np-classes-classes-step-step",
    "np-classes-classes-done",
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

// The block context: certificate slots, the key and the header.

/// A row set over a certificate with the slots of `Nat` (its former, constructors and recursor)
/// and of two other inductives, and `Nat`'s slots.
pub(super) fn with_nat() -> (Rows, [u64; 4]) {
    let cert = emit(INDUCTIVES, &["Nat", "BranchPair", "VecLike"]);
    let slots = ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]
        .map(|name| nested::slot_named(&cert, name) as u64);
    (Rows::from_certificate(cert), slots)
}

/// Store a con-leche level.
pub(super) fn level(rows: &mut Rows, l: &ClLevel) -> u64 {
    match l {
        ClLevel::Zero => rows.zero(),
        ClLevel::Succ(l) => {
            let l = level(rows, l);
            rows.succ(l)
        }
        ClLevel::Max(a, b) => {
            let (a, b) = (level(rows, a), level(rows, b));
            rows.max(a, b)
        }
        ClLevel::IMax(a, b) => {
            let (a, b) = (level(rows, a), level(rows, b));
            rows.imax(a, b)
        }
        ClLevel::Param(i) => rows.param(*i),
    }
}

/// Store a con-leche level list.
pub(super) fn levels(rows: &mut Rows, us: &[ClLevel]) -> u64 {
    let ids: Vec<u64> = us.iter().map(|u| level(rows, u)).collect();
    rows.levels(&ids)
}

/// Store a con-leche term; constant names are slot ids.
pub(super) fn store(rows: &mut Rows, e: &Cl) -> u64 {
    match e {
        Cl::BVar(i) => rows.bvar(*i),
        Cl::FVar(i, ty) => {
            let ty = store(rows, ty);
            rows.fvar(*i, ty)
        }
        Cl::Sort(l) => {
            let l = level(rows, l);
            rows.sort(l)
        }
        Cl::Const(name, us) => {
            let us = levels(rows, us);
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
        Cl::Lit(_) => unreachable!("no literal is generated"),
    }
}

/// Store a list of con-leche terms as an array; return the array and its entries.
pub(super) fn store_all(rows: &mut Rows, es: &[Cl]) -> (u64, Vec<u64>) {
    let ids: Vec<u64> = es.iter().map(|e| store(rows, e)).collect();
    (rows.exprs(&ids), ids)
}

/// Add the `spine-app`/`spine-head` rows deriving `Spine(e)`; return the head and arguments.
pub(super) fn spine(rows: &mut Rows, e: u64) -> (u64, Vec<u64>) {
    match rows.expr(e).node.clone() {
        ExprNode::App { function, argument } => {
            let (h, mut args) = spine(rows, function);
            let before = rows.exprs(&args);
            args.push(argument);
            let after = rows.exprs(&args);
            let fields = [
                ("e", e),
                ("f", function),
                ("a", argument),
                ("h", h),
                ("as", before),
                ("as_prime", after),
            ];
            rows.row("spine-app", &fields);
            (h, args)
        }
        _ => {
            let nil = rows.exprs(&[]);
            rows.row("spine-head", &[("e", e), ("as", nil)]);
            (e, Vec::new())
        }
    }
}

/// Assume `NpPiAll(e) = (ds, res)` (family `tele`); return the result.
pub(super) fn pi_all(rows: &mut Rows, e: &Cl) -> (Vec<(&'static str, u64)>, Cl) {
    let (ds, res) = ce::pi_binders(e);
    let id = store(rows, e);
    let (pds, _) = store_all(rows, &ds);
    let res_id = store(rows, &res);
    rows.assume(Bus::NpPiAll, &[id, ds.len() as u64, pds, res_id]);
    (
        vec![("pn", ds.len() as u64), ("pds", pds), ("res", res_id)],
        res,
    )
}

/// The header fields in `NpHdr` order.
pub(super) const HDR: [&str; 16] = [
    "hdr_q",
    "hdr_nu",
    "hdr_n_p",
    "hdr_large",
    "hdr_k",
    "hdr_n_recs",
    "hdr_n_aux",
    "hdr_n_slots",
    "hdr_n_cls",
    "hdr_n_minors",
    "hdr_n_rules_tot",
    "hdr_n_tbls",
    "hdr_rec_prefix",
    "hdr_sort",
    "hdr_is_prop",
    "hdr_recursive",
];

/// A block: its key `(block, first)` and its scalar header, stated by hand (family `header`).
#[derive(Clone)]
pub(super) struct Blk {
    pub block: u64,
    pub first: u64,
    pub hdr: [u64; 16],
}

impl Blk {
    /// The block of the member slots `members` at `first = 1`, with `nP = n_p`; the other header
    /// values are set by the caller where a rule reads them.
    pub(super) fn new(rows: &mut Rows, members: &[u64], n_p: u64) -> Self {
        let lnil = rows.levels(&[]);
        let consts: Vec<u64> = members.iter().map(|&m| rows.cnst(m, lnil)).collect();
        let block = rows.exprs(&consts);
        let sort = rows.param(0);
        let mut hdr = [0; 16];
        hdr[2] = n_p;
        hdr[4] = members.len() as u64;
        hdr[13] = sort;
        Self {
            block,
            first: 1,
            hdr,
        }
    }

    pub(super) fn n_p(&self) -> u64 {
        self.hdr[2]
    }

    pub(super) fn key(&self) -> Vec<(&'static str, u64)> {
        vec![("block", self.block), ("first", self.first)]
    }

    /// The key and the header fields of a row, and the header fact.
    pub(super) fn with_hdr(&self, rows: &mut Rows) -> Vec<(&'static str, u64)> {
        let mut fact = vec![self.block, self.first];
        fact.extend(self.hdr);
        rows.assume(Bus::NpHdr, &fact);
        let mut fields = self.key();
        fields.extend(HDR.iter().copied().zip(self.hdr));
        fields
    }

    /// State a header fact `bus(K, values…)` by hand.
    pub(super) fn assume(&self, rows: &mut Rows, bus: Bus, values: &[u64]) {
        let fact = [&[self.block, self.first][..], values].concat();
        rows.assume(bus, &fact);
    }
}

// classReadMinor's IHs.

/// A minor premise's opened binders `fvs` at depth `d`, read at the motive positions `mp` for
/// slot `s`.
pub(super) struct Minor<'a> {
    pub blk: &'a Blk,
    pub mp: Vec<u64>,
    pub d: u64,
    pub fvs: Vec<Cl>,
    pub s: u64,
}

impl Minor<'_> {
    /// The case of the IH filterMap at binder `q`.
    fn case(&self, q: usize) -> &'static str {
        let ty = ce::fvar_type_d(&self.fvs[q]);
        let res = ce::pi_result(&ty).clone();
        let Cl::FVar(p, _) = ce::get_app_fn(&res) else {
            return "np-classes-crih-skip-head";
        };
        if *p < self.blk.n_p() {
            return "np-classes-crih-skip-motive-low";
        }
        if cl::class_of_motive_var(self.blk.n_p(), &self.mp, *p).is_none() {
            return "np-classes-crih-skip-motive-miss";
        }
        let Some(a) = ce::get_app_args(&res).last().cloned() else {
            return "np-classes-crih-skip-noargs";
        };
        match ce::get_app_fn(&a) {
            Cl::FVar(f, _) if *f >= self.d => "np-classes-crih-hit",
            Cl::FVar(..) => "np-classes-crih-skip-below",
            _ => "np-classes-crih-skip-lasthead",
        }
    }

    /// Add the row of `rule` at binder `q` with `l` IHs before it, and the rows and facts it
    /// reads except the rest of the binders; return the IH `(field, class)` of a hit.
    fn row(&self, rows: &mut Rows, q: usize, l: u64, rule: &str) -> Option<(u64, u64)> {
        let blk = self.blk;
        let coded = coded(rows, &self.mp);
        let mp = rows.exprs(&coded);
        let (fvs, fv_ids) = store_all(rows, &self.fvs);
        get(rows, &fv_ids, q);
        let ty = ce::fvar_type_d(&self.fvs[q]);
        let ty_id = store(rows, &ty);
        let mut fields = if rule == "np-classes-crih-skip-head" {
            blk.key()
        } else {
            blk.with_hdr(rows)
        };
        let base = [
            ("mp", mp),
            ("d", self.d),
            ("fvs", fvs),
            ("q", q as u64),
            ("s", self.s),
            ("l", l),
            ("fv", fv_ids[q]),
            ("ty", ty_id),
        ];
        fields.extend(base);
        let (piall, res) = pi_all(rows, &ty);
        fields.extend(piall);
        let res_id = store(rows, &res);
        let (h, args) = spine(rows, res_id);
        let args_id = rows.exprs(&args);
        fields.extend([("h", h), ("args", args_id)]);
        let mut ih = None;
        if rule != "np-classes-crih-skip-head" {
            let p = match ce::get_app_fn(&res) {
                Cl::FVar(p, _) => *p,
                _ => 0,
            };
            let rel = p.saturating_sub(blk.n_p());
            if rule == "np-classes-crih-skip-motive-miss" {
                findn(rows, &self.mp, rel, 0);
            } else if rule != "np-classes-crih-skip-motive-low" {
                let t = findn(rows, &self.mp, rel, 0);
                fields.push(("t", t));
                if let Some(&a) = args.last() {
                    if rule != "np-classes-crih-skip-noargs" {
                        let (h2, args2) = spine(rows, a);
                        let args2 = rows.exprs(&args2);
                        fields.extend([("h2", h2), ("args2", args2)]);
                        if let ExprNode::Fvar { level: f, .. } = rows.expr(h2).node {
                            ih = Some((f.wrapping_sub(self.d), t));
                        }
                    }
                }
            }
        }
        rows.row(rule, &fields);
        ih.filter(|_| rule == "np-classes-crih-hit")
    }

    /// Add the rows deriving `NpCRIh(K, mp, d, fvs, q, s, l)`, the nil row with the slot fields
    /// `slot` (`motive ind lvls ds cls ctor`); return the IHs read, each stated by hand as
    /// `NpIh(K, s, l', field, class)`.
    pub(super) fn crih(
        &self,
        rows: &mut Rows,
        q: usize,
        l: u64,
        slot: &[(&'static str, u64)],
    ) -> Vec<(u64, u64)> {
        let mut ihs = Vec::new();
        for q in q..self.fvs.len() {
            let rule = self.case(q);
            let at = l + ihs.len() as u64;
            if let Some((field, t)) = self.row(rows, q, at, rule) {
                self.blk.assume(rows, Bus::NpIh, &[self.s, at, field, t]);
                ihs.push((field, t));
            }
        }
        self.nil(rows, l + ihs.len() as u64, slot);
        ihs
    }

    /// Add the `nil` row: `l` IHs were read from the binders.
    pub(super) fn nil(&self, rows: &mut Rows, l: u64, slot: &[(&'static str, u64)]) {
        let coded = coded(rows, &self.mp);
        let mp = rows.exprs(&coded);
        let (fvs, _) = store_all(rows, &self.fvs);
        let mut fields = self.blk.key();
        fields.extend([
            ("mp", mp),
            ("d", self.d),
            ("fvs", fvs),
            ("q", self.fvs.len() as u64),
            ("s", self.s),
            ("l", l),
        ]);
        fields.extend(slot.iter().copied());
        rows.row("np-classes-crih-nil", &fields);
    }
}

/// The slot fields of a minor slot of class `cls` and constructor `ctor` (`ind`, `lvls`, `ds`
/// unused: the member slot `unused` and empty arrays).
pub(super) fn minor_slot(
    rows: &mut Rows,
    unused: u64,
    cls: u64,
    ctor: u64,
) -> Vec<(&'static str, u64)> {
    let (lnil, enil) = (rows.levels(&[]), rows.exprs(&[]));
    vec![
        ("motive", 0),
        ("ind", unused),
        ("lvls", lnil),
        ("ds", enil),
        ("cls", cls),
        ("ctor", ctor),
    ]
}

/// State the slot entry `NpSlot(K, s, …slot, n_ihs)` by hand.
pub(super) fn assume_slot(
    rows: &mut Rows,
    blk: &Blk,
    s: u64,
    slot: &[(&'static str, u64)],
    n_ihs: u64,
) {
    let mut values = vec![s];
    values.extend(slot.iter().map(|(_, v)| *v));
    values.push(n_ihs);
    blk.assume(rows, Bus::NpSlot, &values);
}

/// The binders of a minor premise at depth 3 over `nP = 1` and one motive (`fvar 1`, position
/// 0), one per case of the IH filterMap: a constant head, a parameter head, a non-motive head,
/// the bare motive, the motive at a constant, at a variable below the minor, and a recursive
/// field `∀ x : Nat, motive (f x)` at `f = fvar 3`.
fn every_case(nat: u64) -> Vec<Cl> {
    let n = ce::cnst(nat, vec![]);
    let motive = ce::fvar(1, ce::pi(n.clone(), ce::sort(ClLevel::Param(0))));
    let field = ce::fvar(3, n.clone());
    let tys = [
        n.clone(),
        ce::app(ce::fvar(0, ce::sort0()), n.clone()),
        ce::app(ce::fvar(2, ce::sort0()), n.clone()),
        motive.clone(),
        ce::app(motive.clone(), n.clone()),
        ce::app(motive.clone(), ce::fvar(0, ce::sort0())),
        ce::pi(n.clone(), ce::app(motive, ce::app(field, ce::bvar(0)))),
    ];
    tys.into_iter()
        .enumerate()
        .map(|(q, ty)| ce::fvar(3 + q as u64, ty))
        .collect()
}

/// The honest derivation over [`every_case`]: one row per rule.
fn crih_every_case() -> (Rows, Blk, [u64; 4]) {
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let minor = Minor {
        blk: &blk,
        mp: vec![0],
        d: 3,
        fvs: every_case(slots[0]),
        s: 1,
    };
    let slot = minor_slot(&mut rows, slots[0], 0, slots[2]);
    let ihs = minor.crih(&mut rows, 0, 0, &slot);
    assert_eq!(ihs, [(0, 0)]);
    assume_slot(&mut rows, &blk, 1, &slot, 1);
    (rows, blk, slots)
}

const MISSING: &str = "missing structural premise NestedPublic(";

/// The accepted control of every IH rule, and a row of `rule` at binder `q` of
/// [`every_case`] where another case applies.
fn crih_control(rule: &str, q: usize, reason: &str, expected: Expect) {
    let m = Mutations::new();
    let (rows, _, _) = crih_every_case();
    assert!(rows.certificate().rules.iter().any(|row| row.rule == rule));
    rows.accept(&m);
    let (mut rows, blk, slots) = crih_every_case();
    let minor = Minor {
        blk: &blk,
        mp: vec![0],
        d: 3,
        fvs: every_case(slots[0]),
        s: 1,
    };
    let ih = minor.row(&mut rows, q, if q == 6 { 1 } else { 0 }, rule);
    if let Some((field, t)) = ih {
        blk.assume(&mut rows, Bus::NpIh, &[1, 0, field, t]);
    }
    let expected = match expected {
        Expect::Air(_) => Expect::Air(air_of(&m, rule)),
        bus => bus,
    };
    rows.reject(&m, reason, expected, rule);
}

#[test]
fn crih_nil() {
    let m = Mutations::new();
    let (rows, _, _) = crih_every_case();
    rows.accept(&m);
    // Rejected: the list ends before the last binder.
    let (mut rows, blk, slots) = crih_every_case();
    let (fvs, _) = store_all(&mut rows, &every_case(slots[0]));
    let coded = coded(&mut rows, &[0]);
    let mp = rows.exprs(&coded);
    let mut fields = blk.key();
    fields.extend([
        ("mp", mp),
        ("d", 3),
        ("fvs", fvs),
        ("q", 6),
        ("s", 1),
        ("l", 1),
    ]);
    fields.extend(minor_slot(&mut rows, slots[0], 0, slots[2]));
    rows.row("np-classes-crih-nil", &fields);
    let air = air_of(&m, "np-classes-crih-nil");
    rows.reject(
        &m,
        "before the last binder",
        Expect::Air(air),
        "nil before the end",
    );
}

#[test]
fn crih_hit() {
    // Rejected: the field at binder 6 read as an IH at another class than the motive's.
    let m = Mutations::new();
    let (rows, _, _) = crih_every_case();
    rows.accept(&m);
    let (mut rows, blk, slots) = crih_every_case();
    let minor = Minor {
        blk: &blk,
        mp: vec![0],
        d: 3,
        fvs: every_case(slots[0])[6..].to_vec(),
        s: 2,
    };
    assert_eq!(
        minor.row(&mut rows, 0, 0, "np-classes-crih-hit"),
        Some((0, 0))
    );
    let slot = minor_slot(&mut rows, slots[0], 0, slots[2]);
    minor.nil(&mut rows, 1, &slot);
    assume_slot(&mut rows, &blk, 2, &slot, 1);
    blk.assume(&mut rows, Bus::NpIh, &[2, 0, 0, 1]);
    rows.reject(
        &m,
        &format!("{MISSING}NpIh"),
        Expect::Bus(Bus::NpIh),
        "hit at class 1",
    );
}

#[test]
fn crih_skip_head() {
    // Rejected: the bare motive (binder 3) skipped as if its head were not a free variable.
    let reason = "the head is a free variable";
    crih_control("np-classes-crih-skip-head", 3, reason, Expect::Air(""));
}

#[test]
fn crih_skip_motive_miss() {
    // Rejected: the bare motive (binder 3) skipped as if `findIdx?` missed it.
    let reason = &format!("{MISSING}NpFindN");
    crih_control(
        "np-classes-crih-skip-motive-miss",
        3,
        reason,
        Expect::Bus(Bus::NpFindN),
    );
}

#[test]
fn crih_skip_motive_low() {
    // Rejected: the motive applied to a non-motive variable (binder 2, `p = 2 ≥ nP`) skipped as
    // if `p` were a parameter.
    crih_control(
        "np-classes-crih-skip-motive-low",
        2,
        "not below the parameters",
        Expect::Bus(Bus::Range12),
    );
}

#[test]
fn crih_skip_motive_miss_below_the_parameters() {
    // Rejected: the parameter head (binder 1, `p = 0 < nP`) skipped as if `findIdx?` missed it;
    // the `findIdx?` miss at the wrapped `p - nP` is stated by hand, so only the bound fails.
    let m = Mutations::new();
    let (mut rows, blk, slots) = crih_every_case();
    let minor = Minor {
        blk: &blk,
        mp: vec![0],
        d: 3,
        fvs: every_case(slots[0]),
        s: 1,
    };
    let rule = "np-classes-crih-skip-motive-miss";
    minor.row(&mut rows, 1, 0, rule);
    let coded = coded(&mut rows, &[0]);
    let mp = rows.exprs(&coded);
    const BABY_BEAR: u64 = 15 * (1 << 27) + 1;
    rows.assume(Bus::NpFindN, &[mp, BABY_BEAR - 1, 0, 1]);
    let reason = "below the parameters";
    rows.reject(&m, reason, Expect::Bus(Bus::Range12), rule);
}

#[test]
fn crih_skip_noargs() {
    // Rejected: the motive at a constant (binder 4) skipped as if it had no argument.
    let reason = "does not match the rule";
    crih_control("np-classes-crih-skip-noargs", 4, reason, Expect::Air(""));
}

#[test]
fn crih_skip_lasthead() {
    // Rejected: the motive at a variable (binder 5) skipped as if that were no variable.
    let reason = "the last argument's head is a free variable";
    crih_control("np-classes-crih-skip-lasthead", 5, reason, Expect::Air(""));
}

#[test]
fn crih_skip_below() {
    // Rejected: the recursive field (binder 6) skipped as if its variable were below `d`.
    let reason = "at or above d";
    crih_control(
        "np-classes-crih-skip-below",
        6,
        reason,
        Expect::Bus(Bus::Range12),
    );
}

// classReadMinor.

/// Add the rows deriving `NpCRMinor(K, mp, d, dom, s)`, the slot entry stated by hand (its
/// unused `ind` the slot `unused`, its constructor `claim` when given, else the one read); return
/// the slot read, or `None` when `classReadMinor` is `none` (no row is added then).
#[allow(clippy::too_many_arguments)]
pub(super) fn crminor(
    rows: &mut Rows,
    blk: &Blk,
    mp: &[u64],
    d: u64,
    dom: &Cl,
    s: u64,
    unused: u64,
    claim: Option<u64>,
) -> Option<cl::ClassSlot> {
    let (pis, _) = ce::pi_binders(dom);
    let (fvs, concl) = ce::open_pis_at_fvars(pis.len() as u64, dom, d)?;
    let Cl::FVar(p, _) = ce::get_app_fn(&concl) else {
        return None;
    };
    let cls = cl::class_of_motive_var(blk.n_p(), mp, *p)?;
    let last = ce::get_app_args(&concl).last()?.clone();
    let Cl::Const(ctor, _) = ce::get_app_fn(&last) else {
        return None;
    };
    let ctor = *ctor;
    let mut fields = blk.with_hdr(rows);
    let dom_id = store(rows, dom);
    let coded = coded(rows, mp);
    let mp_id = rows.exprs(&coded);
    fields.extend([("mp", mp_id), ("d", d), ("dom", dom_id), ("s", s)]);
    let (piall, _) = pi_all(rows, dom);
    fields.extend(
        piall
            .into_iter()
            .map(|(k, v)| (if k == "pn" { "n" } else { k }, v)),
    );
    let (fvs_id, _) = store_all(rows, &fvs);
    let concl_id = store(rows, &concl);
    rows.assume(
        Bus::NpOpen,
        &[dom_id, pis.len() as u64, d, fvs_id, concl_id],
    );
    let (h, args) = spine(rows, concl_id);
    let args_id = rows.exprs(&args);
    assert_eq!(findn(rows, mp, p - blk.n_p(), 0), cls);
    let (h2, args2) = spine(rows, *args.last().unwrap());
    let args2 = rows.exprs(&args2);
    let slot = minor_slot(rows, unused, cls, claim.unwrap_or(ctor));
    let minor = Minor {
        blk,
        mp: mp.to_vec(),
        d,
        fvs,
        s,
    };
    let ihs = minor.crih(rows, 0, 0, &slot);
    assume_slot(rows, blk, s, &slot, ihs.len() as u64);
    fields.extend([
        ("fvs", fvs_id),
        ("concl", concl_id),
        ("h", h),
        ("args", args_id),
        ("c", cls),
        ("h2", h2),
        ("args2", args2),
    ]);
    fields.extend(slot[1..4].iter().copied());
    fields.push(("n_ihs", ihs.len() as u64));
    rows.row("np-classes-crminor", &fields);
    Some(cl::ClassSlot::Minor(cls, ctor, ihs))
}

/// The `succ` minor premise of `Nat.rec` at depth 1, under the motive `fvar 0`:
/// `(n : Nat) → motive n → motive (succ n)`.
fn succ_minor(slots: &[u64; 4]) -> Cl {
    let n = ce::cnst(slots[0], vec![]);
    let motive = ce::fvar(0, ce::pi(n.clone(), ce::sort(ClLevel::Param(0))));
    ce::pi(
        n,
        ce::pi(
            ce::app(motive.clone(), ce::bvar(0)),
            ce::app(motive, ce::app(ce::cnst(slots[2], vec![]), ce::bvar(1))),
        ),
    )
}

#[test]
fn crminor_succ() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let read = crminor(
        &mut rows,
        &blk,
        &[0],
        2,
        &succ_minor(&slots),
        2,
        slots[0],
        None,
    );
    assert_eq!(read, Some(cl::ClassSlot::Minor(0, slots[2], vec![(0, 0)])));
    rows.accept(&m);
    // Rejected: the slot entry is `zero`'s minor premise, the type concludes at `succ`.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let claim = Some(slots[1]);
    crminor(
        &mut rows,
        &blk,
        &[0],
        2,
        &succ_minor(&slots),
        2,
        slots[0],
        claim,
    );
    rows.reject(
        &m,
        &format!("{MISSING}NpSlot"),
        Expect::Bus(Bus::NpSlot),
        "succ read as zero",
    );
}

/// A minor premise's type with `fields` binders over `nP = 1`, the motives at prefix positions 0
/// and 2 (`fvar 1`, `fvar 3`) and the other prefix variable `fvar 2`; `pick` chooses each
/// binder's shape (every case of the IH filterMap) and the conclusion (including the `none`
/// cases of `classReadMinor`).
fn random_minor(seed: &mut u64, slots: &[u64; 4]) -> Cl {
    let n = ce::cnst(slots[0], vec![]);
    let motive_ty = ce::pi(n.clone(), ce::sort(ClLevel::Param(0)));
    let motive = |t: u64| ce::fvar(1 + 2 * t, motive_ty.clone());
    let fields = pick(seed, 4);
    let mut tys = Vec::new();
    for i in 0..fields {
        let t = pick(seed, 2);
        let j = if i == 0 { None } else { Some(pick(seed, i)) };
        tys.push(match (pick(seed, 8), j) {
            (1, Some(j)) => ce::app(motive(t), ce::bvar(i - 1 - j)),
            (2, Some(j)) => ce::pi(
                n.clone(),
                ce::app(motive(t), ce::app(ce::bvar(i - j), ce::bvar(0))),
            ),
            (3, _) => ce::app(ce::fvar(0, ce::sort0()), n.clone()),
            (4, _) => ce::app(motive(t), n.clone()),
            (5, _) => ce::app(motive(t), ce::fvar(0, ce::sort0())),
            (6, _) => motive(t),
            (7, _) => ce::app(ce::fvar(2, ce::sort0()), n.clone()),
            _ => n.clone(),
        });
    }
    let ctor = ce::cnst(slots[1 + pick(seed, 2) as usize], vec![]);
    let c = motive(pick(seed, 2));
    let mut concl = match (pick(seed, 14), fields) {
        (0, _) => ce::app(n.clone(), ctor),
        (1, f) if f > 0 => ce::app(c, ce::bvar(0)),
        (2, _) => ce::app(ce::fvar(2, ce::sort0()), ctor),
        (3, _) => c,
        (4, f) if f > 0 => ce::app(c, ce::app(ctor, ce::bvar(0))),
        _ => ce::app(c, ctor),
    };
    for ty in tys.into_iter().rev() {
        concl = ce::pi(ty, concl);
    }
    concl
}

/// On 40 generated minor premises, `NpCRMinor` reads con-leche's `classReadMinor 1 [0, 2] 4 dom`
/// (the IHs through `NpCRIh`), and both checkers accept the derivations.
#[test]
fn crminor_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let mut seed = 5;
    let mut read = 0;
    for case in 0..40 {
        let dom = random_minor(&mut seed, &slots);
        let expected = cl::class_read_minor(1, &[0, 2], 4, &dom);
        let got = crminor(&mut rows, &blk, &[0, 2], 4, &dom, case, slots[0], None);
        assert_eq!(got, expected, "case {case}");
        read += usize::from(got.is_some());
    }
    assert!(read >= 20, "only {read} minor premises read");
    rows.accept(&m);
}

// classNPcOf.

/// Add the `ind-member-*` rows deriving `IndMember(c, block)` over the block of member slots
/// `members`; return the bit.
pub(super) fn ind_member(rows: &mut Rows, members: &[u64], c: u64) -> u64 {
    let lnil = rows.levels(&[]);
    let consts: Vec<u64> = members.iter().map(|&m| rows.cnst(m, lnil)).collect();
    let block = rows.exprs(&consts);
    let Some((&t, init)) = members.split_last() else {
        rows.row("ind-member-nil", &[("block", block), ("c", c)]);
        return 0;
    };
    let inner = ind_member(rows, init, c);
    let bit = u64::from(t == c) | inner;
    let p = rows.exprs(&consts[..init.len()]);
    let fields = [
        ("bit", bit),
        ("block", block),
        ("c", c),
        ("entry", *consts.last().unwrap()),
        ("inner", inner),
        ("p", p),
        ("t", t),
    ];
    rows.row("ind-member-snoc", &fields);
    bit
}

/// The rank of slot `c` (0 for an import).
pub(super) fn rank(rows: &Rows, c: u64) -> u64 {
    rows.certificate().slots.rows[c as usize]
        .node
        .role
        .admission_rank()
        .unwrap_or(0)
}

/// Add the row of the `npc` rule `rule` for slot `i` of `blk` (members `members`) and the rows
/// and facts it reads; the view's `indInfo` of `i` has `nparams`.
fn npc_row(rows: &mut Rows, blk: &Blk, members: &[u64], rule: &str, i: u64, nparams: u64) {
    ind_member(rows, members, i);
    let mut fields = if rule == "np-classes-npc-member" {
        blk.with_hdr(rows)
    } else {
        blk.key()
    };
    fields.push(("i", i));
    if rule == "np-classes-npc-ind" {
        let (ty, nil) = (rows.sort_zero(), rows.exprs(&[]));
        blk.assume(rows, Bus::NpViewInd, &[0, i, 0, ty, nparams, 0, nil, nil]);
        fields.extend([
            ("arity", 0),
            ("ty", ty),
            ("nparams", nparams),
            ("n_idx", 0),
            ("all", nil),
            ("ctors", nil),
        ]);
    }
    rows.row(rule, &fields);
}

/// Add the rows deriving `NpNPc(K, i)` over the block of `members`, the source view giving
/// `i` an `indInfo` with `nparams` parameters when `ind` is set and no record otherwise; return
/// the count.
pub(super) fn npc(rows: &mut Rows, blk: &Blk, members: &[u64], i: u64, ind: Option<u64>) -> u64 {
    let (rule, n) = if members.contains(&i) {
        ("np-classes-npc-member", blk.n_p())
    } else if let Some(nparams) = ind {
        ("np-classes-npc-ind", nparams)
    } else {
        blk.assume(rows, Bus::NpViewNot, &[i, 0]);
        ("np-classes-npc-other-kind", 0)
    };
    npc_row(rows, blk, members, rule, i, ind.unwrap_or(0));
    n
}

/// A block of `members` over `nP = 3` with `first` above every slot's rank.
fn npc_block(rows: &mut Rows, slots: &[u64; 4], members: &[u64]) -> Blk {
    let mut blk = Blk::new(rows, members, 3);
    blk.first = slots.iter().map(|&s| rank(rows, s)).max().unwrap() + 1;
    blk
}

#[test]
fn npc_member() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = npc_block(&mut rows, &slots, &slots[..1]);
    assert_eq!(npc(&mut rows, &blk, &slots[..1], slots[0], None), 3);
    rows.accept(&m);
    // Rejected: `Nat.succ` counted as a member.
    let (mut rows, slots) = with_nat();
    let blk = npc_block(&mut rows, &slots, &slots[..1]);
    npc_row(
        &mut rows,
        &blk,
        &slots[..1],
        "np-classes-npc-member",
        slots[2],
        0,
    );
    rows.reject(
        &m,
        "Member(",
        Expect::Bus(Bus::IndMember),
        "succ as a member",
    );
}

#[test]
fn npc_ind() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = npc_block(&mut rows, &slots, &slots[1..2]);
    assert_eq!(npc(&mut rows, &blk, &slots[1..2], slots[0], Some(2)), 2);
    rows.accept(&m);
    // Rejected: the member `Nat` read as a source inductive.
    let (mut rows, slots) = with_nat();
    let blk = npc_block(&mut rows, &slots, &slots[..1]);
    npc_row(
        &mut rows,
        &blk,
        &slots[..1],
        "np-classes-npc-ind",
        slots[0],
        2,
    );
    rows.reject(
        &m,
        "Member(",
        Expect::Bus(Bus::IndMember),
        "member as source",
    );
}

#[test]
fn npc_other_kind() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = npc_block(&mut rows, &slots, &slots[..1]);
    assert_eq!(npc(&mut rows, &blk, &slots[..1], slots[2], None), 0);
    rows.accept(&m);
    // Rejected: no source fact says `Nat.succ` is no inductive.
    let (mut rows, slots) = with_nat();
    let blk = npc_block(&mut rows, &slots, &slots[..1]);
    npc_row(
        &mut rows,
        &blk,
        &slots[..1],
        "np-classes-npc-other-kind",
        slots[2],
        0,
    );
    rows.reject(
        &m,
        &format!("{MISSING}NpViewNot"),
        Expect::Bus(Bus::NpViewNot),
        "succ without a view",
    );
}

#[test]
fn npc_other_kind_in_the_block() {
    // `Nat.rec`, a constant of the block, has no source record (the view's `not-late`).
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let mut blk = Blk::new(&mut rows, &slots[..1], 3);
    blk.first = rank(&rows, slots[3]);
    assert_eq!(npc(&mut rows, &blk, &slots[..1], slots[3], None), 0);
    rows.accept(&m);
}

/// On every block of `Nat`'s slots and every slot (64 cases), `NpNPc` is con-leche's
/// `classNPcOf` over a source environment where `Nat` is an inductive with two parameters and its
/// constructors are constructors.
#[test]
fn npc_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let cv = |name| cenv::ConstantVal {
        name,
        level_params: vec![],
        ty: ce::sort0(),
    };
    let caps = cenv::IndCaps {
        nparams: 2,
        ..Default::default()
    };
    let fe = cenv::Env {
        consts: vec![
            cenv::ConstantInfo::IndInfo(cv(slots[0]), caps),
            cenv::ConstantInfo::CtorInfo(cv(slots[1]), 2, 0, slots[0]),
            cenv::ConstantInfo::CtorInfo(cv(slots[2]), 2, 1, slots[0]),
        ],
        tables: vec![],
    };
    for subset in 0..16 {
        let members: Vec<u64> = (0..4)
            .filter(|b| subset & (1 << b) != 0)
            .map(|b| slots[b])
            .collect();
        let blk = npc_block(&mut rows, &slots, &members);
        let shape = cl::BlockShape {
            members: members
                .iter()
                .map(|&name| cl::MemberShape {
                    cv_t: cv(name),
                    ..Default::default()
                })
                .collect(),
            recs: vec![],
            n_p: 3,
            elim: 0,
            res_sort: ClLevel::Zero,
            large: false,
            is_prop: false,
        };
        for &i in &slots {
            let ind = (i == slots[0]).then_some(2);
            let expected = cl::class_n_pc_of(&shape, &fe, i);
            assert_eq!(
                npc(&mut rows, &blk, &members, i, ind),
                expected,
                "{members:?} {i}"
            );
        }
    }
    rows.accept(&m);
}

// Recursor types of each block shape.

/// A block read by the class reader: its parameter count, members, the source inductives outside
/// it with their parameter counts, and its recursors `(type, rP, mI)`. Names are slot ids.
#[derive(Clone)]
pub(super) struct Fix {
    pub name: &'static str,
    pub n_p: u64,
    pub members: Vec<u64>,
    pub outside: Vec<(u64, u64)>,
    pub recs: Vec<(Cl, u64, u64)>,
}

impl Fix {
    /// The view's parameter count of a source inductive.
    pub(super) fn ind(&self, i: u64) -> Option<u64> {
        self.outside.iter().find(|(o, _)| *o == i).map(|(_, n)| *n)
    }

    /// con-leche's `classNPcOf` over this block.
    pub(super) fn npc(&self, i: u64) -> u64 {
        if self.members.contains(&i) {
            self.n_p
        } else {
            self.ind(i).unwrap_or(0)
        }
    }
}

/// Eight slot ids with `Nat`'s (empty) axiom set: `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec`, then
/// others of the certificate, used as names.
pub(super) fn names(rows: &Rows, slots: &[u64; 4]) -> Vec<u64> {
    let cert = rows.certificate();
    let ax = cert.slots.rows[slots[0] as usize].node.ax;
    let mut names = slots.to_vec();
    names.extend(
        (0..cert.slots.rows.len() as u64)
            .filter(|id| !slots.contains(id) && cert.slots.rows[*id as usize].node.ax == ax),
    );
    assert!(names.len() >= 8, "only {} usable slots", names.len());
    names.truncate(8);
    names
}

/// The recursor types of six blocks over the names `x` (from [`names`]): `Nat`-like, with a
/// parameter, with an index, mutual, reflexive, and nested.
pub(super) fn fixtures(x: &[u64]) -> Vec<Fix> {
    let k = |i: usize| ce::cnst(x[i], vec![]);
    let b = ce::bvar;
    let app = ce::app;
    let apps = |f: Cl, args: &[Cl]| ce::mk_app_n(f, args);
    let pi = ce::pi;
    let u = || ce::sort(ClLevel::Param(0));
    let (n, z, sc, l, e5, e6) = (k(0), k(1), k(2), k(3), k(4), k(5));
    // Nat.rec: (m : N → Sort u) → m zero → ((n : N) → m n → m (succ n)) → (t : N) → m t.
    let nat = pi(
        pi(n.clone(), u()),
        pi(
            app(b(0), z.clone()),
            pi(
                pi(
                    n.clone(),
                    pi(app(b(2), b(0)), app(b(3), app(sc.clone(), b(1)))),
                ),
                pi(n.clone(), app(b(3), b(0))),
            ),
        ),
    );
    // List-like with a parameter α.
    let param = pi(
        ce::sort(ClLevel::Param(1)),
        pi(
            pi(app(n.clone(), b(0)), u()),
            pi(
                app(b(0), app(z.clone(), b(1))),
                pi(
                    pi(
                        b(2),
                        pi(
                            app(n.clone(), b(3)),
                            pi(
                                app(b(3), b(0)),
                                app(b(4), apps(sc.clone(), &[b(5), b(2), b(1)])),
                            ),
                        ),
                    ),
                    pi(app(n.clone(), b(3)), app(b(3), b(0))),
                ),
            ),
        ),
    );
    // Vector-like with a parameter α and an index of type `l`.
    let index = pi(
        ce::sort(ClLevel::Param(1)),
        pi(
            pi(l.clone(), pi(apps(n.clone(), &[b(1), b(0)]), u())),
            pi(
                apps(b(0), &[l.clone(), app(z.clone(), b(1))]),
                pi(
                    pi(
                        b(2),
                        pi(
                            l.clone(),
                            pi(
                                apps(n.clone(), &[b(4), b(0)]),
                                pi(
                                    apps(b(4), &[b(1), b(0)]),
                                    apps(
                                        b(5),
                                        &[b(2), apps(sc.clone(), &[b(6), b(3), b(2), b(1)])],
                                    ),
                                ),
                            ),
                        ),
                    ),
                    pi(
                        l.clone(),
                        pi(apps(n.clone(), &[b(4), b(0)]), apps(b(4), &[b(1), b(0)])),
                    ),
                ),
            ),
        ),
    );
    // Even (`n`) and Odd (`l`): zero, `sc : Odd → Even`, `e5 : Even → Odd`.
    let mutual = |major: Cl| {
        pi(
            pi(n.clone(), u()),
            pi(
                pi(l.clone(), u()),
                pi(
                    app(b(1), z.clone()),
                    pi(
                        pi(
                            l.clone(),
                            pi(app(b(2), b(0)), app(b(4), app(sc.clone(), b(1)))),
                        ),
                        pi(
                            pi(
                                n.clone(),
                                pi(app(b(4), b(0)), app(b(4), app(e5.clone(), b(1)))),
                            ),
                            major,
                        ),
                    ),
                ),
            ),
        )
    };
    // Reflexive: leaf `z`, `sc : (l → N) → N`.
    let reflexive = pi(
        pi(n.clone(), u()),
        pi(
            app(b(0), z.clone()),
            pi(
                pi(
                    pi(l.clone(), n.clone()),
                    pi(
                        pi(l.clone(), app(b(3), app(b(1), b(0)))),
                        app(b(3), app(sc.clone(), b(1))),
                    ),
                ),
                pi(n.clone(), app(b(3), b(0))),
            ),
        ),
    );
    // Nested: `n` with `sc : l n → n`, where `l` is a source inductive with one parameter and
    // constructors `e5`, `e6`.
    let ln = app(l.clone(), n.clone());
    let nested = |major: Cl| {
        pi(
            pi(n.clone(), u()),
            pi(
                pi(ln.clone(), u()),
                pi(
                    pi(
                        ln.clone(),
                        pi(app(b(1), b(0)), app(b(3), app(sc.clone(), b(1)))),
                    ),
                    pi(
                        app(b(1), app(e5.clone(), n.clone())),
                        pi(
                            pi(
                                n.clone(),
                                pi(
                                    ln.clone(),
                                    pi(
                                        app(b(5), b(1)),
                                        pi(
                                            app(b(5), b(1)),
                                            app(b(6), apps(e6.clone(), &[n.clone(), b(3), b(2)])),
                                        ),
                                    ),
                                ),
                            ),
                            major,
                        ),
                    ),
                ),
            ),
        )
    };
    let fix = |name, n_p, members: &[usize], outside: Vec<(u64, u64)>, recs| Fix {
        name,
        n_p,
        members: members.iter().map(|&i| x[i]).collect(),
        outside,
        recs,
    };
    vec![
        fix("nat", 0, &[0], vec![], vec![(nat, 3, 3)]),
        fix("param", 1, &[0], vec![], vec![(param, 4, 4)]),
        fix("index", 1, &[0], vec![], vec![(index, 4, 5)]),
        fix(
            "mutual",
            0,
            &[0, 3],
            vec![],
            vec![
                (mutual(pi(n.clone(), app(b(5), b(0)))), 5, 5),
                (mutual(pi(l.clone(), app(b(4), b(0)))), 5, 5),
            ],
        ),
        fix("reflexive", 0, &[0], vec![], vec![(reflexive, 3, 3)]),
        fix(
            "nested",
            0,
            &[0],
            vec![(x[3], 1)],
            vec![
                (nested(pi(n.clone(), app(b(5), b(0)))), 5, 5),
                (nested(pi(ln.clone(), app(b(4), b(0)))), 5, 5),
            ],
        ),
    ]
}

// classReadSlots.

/// Add the rows deriving `NpCRSlots(K, n, mp, d, e, s)` over the block `fix` (header `blk`,
/// whose `nSlots` must be where the reading ends); motive slots get the constructor field
/// `unused`. Return the slots read; con-leche must read them (`Some`).
#[allow(clippy::too_many_arguments)]
pub(super) fn crslots(
    rows: &mut Rows,
    blk: &Blk,
    fix: &Fix,
    n: u64,
    mp: &[u64],
    d: u64,
    e: &Cl,
    s: u64,
    unused: u64,
) -> Vec<cl::ClassSlot> {
    let e_id = store(rows, e);
    let coded_mp = coded(rows, mp);
    let mp_id = rows.exprs(&coded_mp);
    if n == 0 {
        let mut fields = blk.with_hdr(rows);
        fields.extend([("mp", mp_id), ("d", d), ("e", e_id), ("s", s)]);
        rows.row("np-classes-crslots-nil", &fields);
        return Vec::new();
    }
    let Cl::ForallE(dom, body) = e else {
        panic!("classReadSlots is none at a term that is no binder");
    };
    let (dom, body) = ((**dom).clone(), (**body).clone());
    let (dom_id, body_id) = (store(rows, &dom), store(rows, &body));
    let (piall, res) = pi_all(rows, &dom);
    let mut fields = blk.key();
    fields.extend([
        ("n", n),
        ("mp", mp_id),
        ("d", d),
        ("e", e_id),
        ("s", s),
        ("dom", dom_id),
        ("body", body_id),
    ]);
    fields.extend(piall.into_iter().map(|(k, v)| match k {
        "pn" => ("m", v),
        "pds" => ("bs", v),
        _ => (k, v),
    }));
    let (slot, mp2, rule) = if let Cl::Sort(_) = res {
        let (bs, _) = ce::pi_binders(&dom);
        let mdom = bs.last().expect("a motive binder").clone();
        let Cl::Const(ind, us) = ce::get_app_fn(&mdom).clone() else {
            panic!("the motive's major is no constant");
        };
        let mdom_id = store(rows, &mdom);
        let (h, args) = spine(rows, mdom_id);
        let args_id = rows.exprs(&args);
        let npc = npc(rows, blk, &fix.members, ind, fix.ind(ind));
        let take = args.len().min(npc as usize);
        let ds = rows.exprs(&args[..take]);
        rows.assume(Bus::NpTake, &[args_id, npc, ds]);
        let us_id = levels(rows, &us);
        blk.assume(
            rows,
            Bus::NpSlot,
            &[s, 1, ind, us_id, ds, mp.len() as u64, unused, 0],
        );
        let pos = d - blk.n_p();
        let x = rows.bvar(pos);
        let mut mp2 = mp.to_vec();
        mp2.push(pos);
        let coded2 = coded(rows, &mp2);
        let mp2_id = rows.exprs(&coded2);
        fields.extend(blk.with_hdr(rows).into_iter().skip(2));
        fields.extend([
            ("h", h),
            ("args", args_id),
            ("npc", npc),
            ("ds", ds),
            ("ctor", unused),
            ("n_ihs", 0),
            ("mp2", mp2_id),
            ("x", x),
        ]);
        let args_cl = ce::get_app_args(&mdom);
        let key = cl::ClassKey {
            ind,
            lvls: us,
            ds: args_cl[..take].to_vec(),
        };
        (cl::ClassSlot::Motive(key), mp2, "np-classes-crslots-motive")
    } else {
        let slot = crminor(rows, blk, mp, d, &dom, s, unused, None).expect("a minor premise");
        (slot, mp.to_vec(), "np-classes-crslots-minor")
    };
    let fv = ce::fvar(d, dom);
    let body2 = ce::instantiate1(&body, &fv, 0);
    let (fv_id, body2_id) = (store(rows, &fv), store(rows, &body2));
    rows.assume(Bus::NpInst1, &[body_id, fv_id, 0, body2_id]);
    fields.extend([("fv", fv_id), ("body2", body2_id)]);
    rows.row(rule, &fields);
    let mut rest = crslots(rows, blk, fix, n - 1, &mp2, d + 1, &body2, s + 1, unused);
    rest.insert(0, slot);
    rest
}

/// A fixture's block header with `nSlots = n_slots`, at `first`.
pub(super) fn fix_block(rows: &mut Rows, fix: &Fix, n_slots: u64, first: u64) -> Blk {
    let mut blk = Blk::new(rows, &fix.members, fix.n_p);
    blk.first = first;
    blk.hdr[7] = n_slots;
    blk
}

/// `Nat.rec`'s slots, read from depth 0 (`nP = 0`), in a block whose header has `n_slots`.
fn crslots_nat(n_slots: u64) -> (Rows, Vec<cl::ClassSlot>) {
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    let fix = fixtures(&x).swap_remove(0);
    let blk = fix_block(&mut rows, &fix, n_slots, 100);
    let ty = fix.recs[0].0.clone();
    let read = crslots(&mut rows, &blk, &fix, 3, &[], 0, &ty, 0, x[0]);
    (rows, read)
}

#[test]
fn crslots_nil() {
    let m = Mutations::new();
    let (rows, read) = crslots_nat(3);
    assert_eq!(read.len(), 3);
    rows.accept(&m);
    // Rejected: three slots read where the header has two.
    let (rows, _) = crslots_nat(2);
    rows.reject(
        &m,
        "before the last slot",
        Expect::Air(air_of(&m, "np-classes-crslots-nil")),
        "three of two slots",
    );
}

#[test]
fn crslots_motive() {
    let m = Mutations::new();
    let (rows, read) = crslots_nat(3);
    assert!(matches!(read[0], cl::ClassSlot::Motive(_)));
    rows.accept(&m);
    // Rejected: the motive's position is recorded as 1.
    let (mut rows, _) = crslots_nat(3);
    let one = rows.bvar(1);
    rows.set("np-classes-crslots-motive", 0, "x", one);
    rows.reject(
        &m,
        "do not grow by the motive",
        Expect::Air(air_of(&m, "np-classes-crslots-motive")),
        "motive at 1",
    );
}

#[test]
fn crslots_minor() {
    let m = Mutations::new();
    let (rows, read) = crslots_nat(3);
    assert!(matches!(read[2], cl::ClassSlot::Minor(0, _, _)));
    rows.accept(&m);
    // Rejected: the `zero` minor premise is taken without its reading.
    let (mut rows, _) = crslots_nat(3);
    rows.remove("np-classes-crminor", 0);
    rows.reject(
        &m,
        &format!("{MISSING}NpCRMinor"),
        Expect::Bus(Bus::NpCRMinor),
        "minor unread",
    );
}

/// On every fixture and every number of slots read (prefixes included, 28 readings),
/// `NpCRSlots` reads con-leche's `classReadSlots` from the opened first recursor type, and both
/// checkers accept the derivations.
#[test]
fn crslots_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    let mut readings = 0;
    for (f, fix) in fixtures(&x).iter().enumerate() {
        let (ty, r_p, _) = &fix.recs[0];
        let (_, body) = ce::open_pis_at_fvars(fix.n_p, ty, 0).unwrap();
        for n in 0..=r_p - fix.n_p {
            let npc = |i| fix.npc(i);
            let expected = cl::class_read_slots(&npc, fix.n_p, n, &[], fix.n_p, &body)
                .unwrap_or_else(|| panic!("{} reads {n} slots", fix.name));
            let blk = fix_block(&mut rows, fix, n, 100 + 10 * f as u64 + n);
            let read = crslots(&mut rows, &blk, fix, n, &[], fix.n_p, &body, 0, x[0]);
            assert_eq!(read, expected, "{} at {n}", fix.name);
            readings += 1;
        }
    }
    assert_eq!(readings, 28);
    rows.accept(&m);
}

// classRead.

/// Add the rows deriving `NpCRRecAll(K, 0)` over `blk`'s `nRecs` recursors; `NpCRRec(K, r)` is
/// stated by hand for every `r` in `with`.
pub(super) fn crrecall(rows: &mut Rows, blk: &Blk, with: &[u64]) {
    let fields = blk.with_hdr(rows);
    rows.row("np-classes-crrecall-nil", &fields);
    for r in (0..blk.hdr[5]).rev() {
        if with.contains(&r) {
            blk.assume(rows, Bus::NpCRRec, &[r]);
        }
        let mut fields = blk.key();
        fields.push(("r", r));
        rows.row("np-classes-crrecall-step", &fields);
    }
}

/// The recursor shapes of a fixture.
pub(super) fn rec_shapes(fix: &Fix) -> Vec<cl::RecShape> {
    fix.recs
        .iter()
        .enumerate()
        .map(|(r, (ty, r_p, m_i))| cl::RecShape {
            cv_r: cenv::ConstantVal {
                name: r as u64,
                level_params: vec![],
                ty: ty.clone(),
            },
            r_p: *r_p,
            m_i: *m_i,
            tgt: 0,
            rules: vec![],
            is_k: false,
        })
        .collect()
}

/// con-leche's `classRead` on a fixture.
pub(super) fn class_read(fix: &Fix) -> cl::ClassRead {
    cl::class_read(fix.n_p, &|i| fix.npc(i), &rec_shapes(fix)).expect("classRead reads")
}

/// The fixture's block at `first` with its header (`nP`, `nRecs`, `nSlots`, `recPrefix` from
/// the first recursor) and the first recursor's entry `NpRecE` (class `cls[0]`, slot `rslot`),
/// stated by hand.
pub(super) fn read_block(rows: &mut Rows, fix: &Fix, first: u64, cls: &[u64], rslot: u64) -> Blk {
    let r_p = fix.recs[0].1;
    let mut blk = fix_block(rows, fix, r_p - fix.n_p, first);
    blk.hdr[5] = fix.recs.len() as u64;
    blk.hdr[12] = r_p;
    let (ty, r_p, m_i) = &fix.recs[0];
    let ty = store(rows, ty);
    let values = [0, rslot, m_i - r_p, 0, 0, ty, cls[0], ty];
    blk.assume(rows, Bus::NpRecE, &values);
    blk
}

/// Add the rows deriving `NpCRead(K)` over `fix` (`blk` from [`read_block`]); return the slots
/// read.
pub(super) fn cread(
    rows: &mut Rows,
    blk: &Blk,
    fix: &Fix,
    cls: &[u64],
    rslot: u64,
    unused: u64,
) -> Vec<cl::ClassSlot> {
    let (ty, r_p, m_i) = &fix.recs[0];
    let (fvs, body) = ce::open_pis_at_fvars(fix.n_p, ty, 0).unwrap();
    let (fvs, _) = store_all(rows, &fvs);
    let (ty_id, body_id) = (store(rows, ty), store(rows, &body));
    rows.assume(Bus::NpOpen, &[ty_id, fix.n_p, 0, fvs, body_id]);
    let slots = crslots(
        rows,
        blk,
        fix,
        r_p - fix.n_p,
        &[],
        fix.n_p,
        &body,
        0,
        unused,
    );
    let n_recs = fix.recs.len() as u64;
    crrecall(rows, blk, &(0..n_recs).collect::<Vec<_>>());
    let nil = rows.exprs(&[]);
    let mut fields = blk.with_hdr(rows);
    fields.extend([
        ("rslot", rslot),
        ("r_n_idx", m_i - r_p),
        ("tgt", 0),
        ("n_rules", 0),
        ("ty", ty_id),
        ("cls", cls[0]),
        ("gty", ty_id),
        ("fvs", fvs),
        ("body", body_id),
        ("nil", nil),
    ]);
    rows.row("np-classes-cread", &fields);
    slots
}

#[test]
fn crrecall_nil() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let mut blk = Blk::new(&mut rows, &slots[..1], 0);
    blk.hdr[5] = 2;
    crrecall(&mut rows, &blk, &[0, 1]);
    rows.accept(&m);
    // Rejected: the recursors are walked without the end.
    rows.remove("np-classes-crrecall-nil", 0);
    rows.reject(
        &m,
        &format!("{MISSING}NpCRRecAll"),
        Expect::Bus(Bus::NpCRRecAll),
        "no start",
    );
}

#[test]
fn crrecall_step() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let mut blk = Blk::new(&mut rows, &slots[..1], 0);
    blk.hdr[5] = 2;
    crrecall(&mut rows, &blk, &[0, 1]);
    rows.accept(&m);
    // Rejected: recursor 1's class is not read.
    let (mut rows, slots) = with_nat();
    let mut blk = Blk::new(&mut rows, &slots[..1], 0);
    blk.hdr[5] = 2;
    crrecall(&mut rows, &blk, &[0]);
    rows.reject(
        &m,
        &format!("{MISSING}NpCRRec"),
        Expect::Bus(Bus::NpCRRec),
        "recursor 1 unread",
    );
}

#[test]
fn cread_nat() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    let fix = fixtures(&x).swap_remove(0);
    let blk = read_block(&mut rows, &fix, 100, &[0], x[3]);
    assert_eq!(cread(&mut rows, &blk, &fix, &[0], x[3], x[0]).len(), 3);
    rows.accept(&m);
    // Rejected: a header whose prefix has one binder more than the slots read.
    let (mut rows, slots) = with_nat();
    let mut blk = read_block(&mut rows, &fix, 100, &[0], x[3]);
    blk.hdr[12] = 4;
    let _ = slots;
    cread(&mut rows, &blk, &fix, &[0], x[3], x[0]);
    rows.reject(
        &m,
        &format!("{MISSING}NpCRSlots"),
        Expect::Bus(Bus::NpCRSlots),
        "prefix of 4",
    );
}

/// On the six fixtures, `NpCRead` reads con-leche's `classRead` slots off the first recursor
/// (the recursors' classes are stated by hand until `NpCRRec` has its rule).
#[test]
fn cread_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    for (f, fix) in fixtures(&x).iter().enumerate() {
        let expected = class_read(fix);
        assert_eq!(expected.rec_cls.len(), fix.recs.len());
        let blk = read_block(&mut rows, fix, 200 + f as u64, &expected.rec_cls, x[7]);
        let read = cread(&mut rows, &blk, fix, &expected.rec_cls, x[7], x[0]);
        assert_eq!(read, expected.slots, "{}", fix.name);
    }
    rows.accept(&m);
}

// C24: one class per member.

/// The class fields of class table entries in tests: `ind`, empty arrays, no parameters,
/// indices or constructors, `Sort 0` as the former's type.
pub(super) fn cls_fields(rows: &mut Rows, ind: u64) -> Vec<(&'static str, u64)> {
    let (lnil, enil, ty) = (rows.levels(&[]), rows.exprs(&[]), rows.sort_zero());
    vec![
        ("ind", ind),
        ("lvls", lnil),
        ("ds", enil),
        ("n_pc", 0),
        ("n_idx", 0),
        ("n_ctors", 0),
        ("former_ty", ty),
    ]
}

/// State the class table `NpCls(K, c, …)` by hand: class `c` has the member code `codes[c]`
/// (0 none, `t + 1` member `t`).
pub(super) fn assume_classes(rows: &mut Rows, blk: &Blk, ind: u64, codes: &[u64]) {
    let f = cls_fields(rows, ind);
    for (c, &code) in codes.iter().enumerate() {
        let v = |name: &str| f.iter().find(|(k, _)| *k == name).unwrap().1;
        let values = [
            c as u64,
            v("ind"),
            v("lvls"),
            v("ds"),
            v("n_pc"),
            v("n_idx"),
            code,
            v("n_ctors"),
            v("former_ty"),
        ];
        blk.assume(rows, Bus::NpCls, &values);
    }
}

/// Add the rows deriving `NpMemScan(K, t, 0)` over the class table `codes` (`blk`'s header has
/// `nCls = |codes|`); return the count.
pub(super) fn memscan(rows: &mut Rows, blk: &Blk, ind: u64, codes: &[u64], t: u64) -> u64 {
    let mut fields = blk.with_hdr(rows);
    fields.push(("t", t));
    rows.row("np-classes-memscan-nil", &fields);
    let mut hits = 0;
    for (c, &code) in codes.iter().enumerate().rev() {
        let mut fields = blk.key();
        fields.extend([("t", t), ("c", c as u64), ("hits", hits)]);
        fields.extend(cls_fields(rows, ind));
        if code == t + 1 {
            rows.row("np-classes-memscan-hit", &fields);
            hits += 1;
        } else {
            fields.push(("member", code));
            rows.row("np-classes-memscan-miss", &fields);
        }
    }
    hits
}

/// Add the rows deriving `NpMemScanAll(K, 0)` (`blk`'s header has `nCls = |codes|`), each
/// member's count derived.
pub(super) fn memscanall(rows: &mut Rows, blk: &Blk, ind: u64, codes: &[u64]) {
    let fields = blk.with_hdr(rows);
    rows.row("np-classes-memscanall-nil", &fields);
    for t in (0..blk.hdr[4]).rev() {
        memscan(rows, blk, ind, codes, t);
        let mut fields = blk.key();
        fields.push(("t", t));
        rows.row("np-classes-memscanall-step", &fields);
    }
}

/// A block of `k` members (named `ind`) with the class table `codes`, stated by hand.
fn scan_block(rows: &mut Rows, ind: u64, k: usize, codes: &[u64], first: u64) -> Blk {
    let mut blk = Blk::new(rows, &vec![ind; k], 0);
    blk.first = first;
    blk.hdr[8] = codes.len() as u64;
    assume_classes(rows, &blk, ind, codes);
    blk
}

#[test]
fn memscan_nil() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 2], 1);
    assert_eq!(memscan(&mut rows, &blk, slots[0], &[1, 0, 2], 1), 1);
    rows.accept(&m);
    // Rejected: the count has no end.
    rows.remove("np-classes-memscan-nil", 0);
    rows.reject(
        &m,
        &format!("{MISSING}NpMemScan"),
        Expect::Bus(Bus::NpMemScan),
        "no start",
    );
}

#[test]
fn memscan_hit() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 2], 1);
    memscan(&mut rows, &blk, slots[0], &[1, 0, 2], 0);
    rows.accept(&m);
    // Rejected: class 1 (no member) counted for member 0.
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 2], 1);
    memscan(&mut rows, &blk, slots[0], &[1, 1, 2], 0);
    rows.reject(
        &m,
        &format!("{MISSING}NpCls"),
        Expect::Bus(Bus::NpCls),
        "none counted",
    );
}

#[test]
fn memscan_miss() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 2], 1);
    memscan(&mut rows, &blk, slots[0], &[1, 0, 2], 1);
    rows.accept(&m);
    // Rejected: member 1's class (the first) skipped.
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[2, 0, 1], 1);
    memscan(&mut rows, &blk, slots[0], &[2, 0, 1], 1);
    let hit = rows.remove("np-classes-memscan-hit", 0);
    let mut fields: Vec<(&str, u64)> = hit
        .fields
        .iter()
        .map(|(k, v)| {
            let vlean_cert::Field::Integer(v) = v else {
                unreachable!()
            };
            (k.clone().leak() as &str, *v)
        })
        .collect();
    fields.push(("member", 2));
    rows.row("np-classes-memscan-miss", &fields);
    rows.reject(
        &m,
        "at the member",
        Expect::Air(air_of(&m, "np-classes-memscan-miss")),
        "member skipped",
    );
}

#[test]
fn memscanall_nil() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 2], 1);
    memscanall(&mut rows, &blk, slots[0], &[1, 0, 2]);
    rows.accept(&m);
    // Rejected: the members are walked without the end.
    rows.remove("np-classes-memscanall-nil", 0);
    rows.reject(
        &m,
        &format!("{MISSING}NpMemScanAll"),
        Expect::Bus(Bus::NpMemScanAll),
        "no start",
    );
}

#[test]
fn memscanall_step() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[2, 0, 1], 1);
    memscanall(&mut rows, &blk, slots[0], &[2, 0, 1]);
    rows.accept(&m);
    // Rejected: member 0 has two classes and member 1 none.
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 1], 1);
    memscanall(&mut rows, &blk, slots[0], &[1, 0, 1]);
    rows.reject(
        &m,
        &format!("{MISSING}NpMemScan"),
        Expect::Bus(Bus::NpMemScan),
        "two classes for one member",
    );
}

/// On 40 generated class tables, `NpMemScanAll(K, k)` holds exactly when C24 does: every member
/// is the member of exactly one class (`NestedPublicRelaxedCertificate.lean:235–236`).
#[test]
fn memscanall_agrees_with_the_spec() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let mut held = 0;
    for case in 0..40 {
        let k = 1 + pick(&mut seed_of(case), 3);
        let mut seed = 31 + case;
        let n = pick(&mut seed, 5);
        let codes: Vec<u64> = (0..n).map(|_| pick(&mut seed, k + 1)).collect();
        let holds = (0..k).all(|t| codes.iter().filter(|&&code| code == t + 1).count() == 1);
        let counts: Vec<u64> = (0..k)
            .map(|t| {
                let blk = scan_block(
                    &mut rows,
                    slots[0],
                    k as usize,
                    &codes,
                    1000 + 10 * case + t,
                );
                memscan(&mut rows, &blk, slots[0], &codes, t)
            })
            .collect();
        assert_eq!(counts.iter().all(|&c| c == 1), holds, "{codes:?}");
        if holds {
            let blk = scan_block(&mut rows, slots[0], k as usize, &codes, 2000 + case);
            memscanall(&mut rows, &blk, slots[0], &codes);
            held += 1;
        }
    }
    assert!(held >= 5, "only {held} tables pass");
    rows.accept(&m);
}

fn seed_of(case: u64) -> u64 {
    case * 7919 + 3
}

// classRead's motive positions.

/// Add the row of `rule` (`motpos-motive` or `-minor`) at slot `s` over the positions `mp`; the
/// slot entry `NpSlot(K, s, motive, …)` is stated by hand (`ind` as both names, class `cls`).
#[allow(clippy::too_many_arguments)]
fn motpos_row(
    rows: &mut Rows,
    blk: &Blk,
    ind: u64,
    s: u64,
    mp: &[u64],
    rule: &str,
    motive: bool,
    cls: u64,
) {
    let (lnil, enil) = (rows.levels(&[]), rows.exprs(&[]));
    let slot = [s, u64::from(motive), ind, lnil, enil, cls, ind, 0];
    blk.assume(rows, Bus::NpSlot, &slot);
    let coded_mp = coded(rows, mp);
    let mp_id = rows.exprs(&coded_mp);
    let mut fields = blk.key();
    fields.extend([
        ("s", s),
        ("mp", mp_id),
        ("ind", ind),
        ("lvls", lnil),
        ("ds", enil),
        ("cls", cls),
        ("ctor", ind),
        ("n_ihs", 0),
    ]);
    if rule == "np-classes-motpos-motive" {
        let mut mp2 = mp.to_vec();
        mp2.push(s);
        let coded2 = coded(rows, &mp2);
        let mp2_id = rows.exprs(&coded2);
        let x = rows.bvar(s);
        fields.extend([("mp2", mp2_id), ("x", x)]);
    }
    rows.row(rule, &fields);
}

/// Add the rows deriving `NpMotPos(K, s, …)` for every `s ≤ |motives|` over slots whose motive
/// flags are `motives` (each entry stated by hand); return the motive positions.
pub(super) fn motpos(rows: &mut Rows, blk: &Blk, ind: u64, motives: &[bool]) -> Vec<u64> {
    let nil = rows.exprs(&[]);
    let mut fields = blk.key();
    fields.push(("mp", nil));
    rows.row("np-classes-motpos-nil", &fields);
    let mut mp = Vec::new();
    for (s, &motive) in motives.iter().enumerate() {
        let s = s as u64;
        if motive {
            let rule = "np-classes-motpos-motive";
            motpos_row(rows, blk, ind, s, &mp, rule, true, mp.len() as u64);
            mp.push(s);
        } else {
            motpos_row(rows, blk, ind, s, &mp, "np-classes-motpos-minor", false, 0);
        }
    }
    mp
}

#[test]
fn motpos_nil() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    assert_eq!(
        motpos(&mut rows, &blk, slots[0], &[true, false, false]),
        [0]
    );
    rows.accept(&m);
    // Rejected: the positions start at `[0]`.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let x = rows.bvar(0);
    let mp = rows.exprs(&[x]);
    let mut fields = blk.key();
    fields.push(("mp", mp));
    rows.row("np-classes-motpos-nil", &fields);
    let air = air_of(&m, "np-classes-motpos-nil");
    rows.reject(&m, "do not start empty", Expect::Air(air), "nil at [0]");
}

/// A row of `rule` at slot 0 whose entry is a motive iff `motive`, after the `nil` row.
fn motpos_control(rule: &str, motive: bool) -> (Rows, Mutations) {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let nil = rows.exprs(&[]);
    let mut fields = blk.key();
    fields.push(("mp", nil));
    rows.row("np-classes-motpos-nil", &fields);
    motpos_row(&mut rows, &blk, slots[0], 0, &[], rule, motive, 0);
    (rows, m)
}

#[test]
fn motpos_motive() {
    let (rows, m) = motpos_control("np-classes-motpos-motive", true);
    rows.accept(&m);
    // Rejected: a minor premise's slot kept as a motive.
    let (rows, m) = motpos_control("np-classes-motpos-motive", false);
    let reason = format!("{MISSING}NpSlot");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpSlot), "minor kept");
}

#[test]
fn motpos_minor() {
    let (rows, m) = motpos_control("np-classes-motpos-minor", false);
    rows.accept(&m);
    // Rejected: a motive's slot dropped.
    let (rows, m) = motpos_control("np-classes-motpos-minor", true);
    let reason = format!("{MISSING}NpSlot");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpSlot), "motive dropped");
}

/// On 32 generated slot layouts, `NpMotPos(K, |slots|, mp)` gives con-leche's motive slots
/// (`ClassRead.motiveSlot`, the same filter over `List.range`).
#[test]
fn motpos_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let mut seed = 7;
    for case in 0..32 {
        let len = pick(&mut seed, 7);
        let motives: Vec<bool> = (0..len).map(|_| pick(&mut seed, 2) == 1).collect();
        let read = cl::ClassRead {
            slots: motives
                .iter()
                .map(|&motive| match motive {
                    true => cl::ClassSlot::Motive(cl::ClassKey::default()),
                    false => cl::ClassSlot::Minor(0, 0, vec![]),
                })
                .collect(),
            rec_cls: vec![],
        };
        let expected: Vec<u64> = (0..).map_while(|c| cl::motive_slot(&read, c)).collect();
        let mut blk = Blk::new(&mut rows, &slots[..1], 0);
        blk.first = 300 + case;
        let read = motpos(&mut rows, &blk, slots[0], &motives);
        assert_eq!(read, expected, "{motives:?}");
    }
    rows.accept(&m);
}

// classRead's recursor classes.

/// `e` with the head of its conclusion after `n` binders replaced by `head`.
fn with_head(e: &Cl, n: u64, head: &Cl) -> Cl {
    if n == 0 {
        return ce::mk_app_n(head.clone(), &ce::get_app_args(e));
    }
    let Cl::ForallE(t, b) = e else {
        panic!("fewer than {n} binders");
    };
    ce::pi((**t).clone(), with_head(b, n - 1, head))
}

/// The block of `fix` at `first` read for its recursors' classes (`nP`, `nSlots`, `nRecs`,
/// `recPrefix` of the first recursor), with the motive positions derived over con-leche's slots
/// of the first recursor; return the block and the positions.
fn rec_block(rows: &mut Rows, fix: &Fix, first: u64, ind: u64) -> (Blk, Vec<u64>) {
    let read = class_read(&Fix {
        recs: fix.recs[..1].to_vec(),
        ..fix.clone()
    });
    let r_p = fix.recs[0].1;
    let mut blk = fix_block(rows, fix, r_p - fix.n_p, first);
    blk.hdr[5] = fix.recs.len() as u64;
    blk.hdr[12] = r_p;
    let motives: Vec<bool> = read
        .slots
        .iter()
        .map(|slot| matches!(slot, cl::ClassSlot::Motive(_)))
        .collect();
    let mp = motpos(rows, &blk, ind, &motives);
    (blk, mp)
}

/// Add the `reccls` row of recursor `r` (type `ty`, major at `m_i`) over `blk` and the motive
/// positions `mp`, claiming class `cls`, and the facts it reads except `NpMotPos` and `NpFindN`.
#[allow(clippy::too_many_arguments)]
fn reccls_row(
    rows: &mut Rows,
    blk: &Blk,
    r: u64,
    ty: &Cl,
    m_i: u64,
    mp: &[u64],
    rslot: u64,
    cls: u64,
) {
    let (fvs, concl) = ce::open_pis_at_fvars(m_i + 1, ty, 0).expect("the recursor's binders");
    let (fvs, _) = store_all(rows, &fvs);
    let (ty_id, concl_id) = (store(rows, ty), store(rows, &concl));
    let r_n_idx = m_i - blk.hdr[12];
    blk.assume(
        rows,
        Bus::NpRecE,
        &[r, rslot, r_n_idx, 0, 0, ty_id, cls, ty_id],
    );
    rows.assume(Bus::NpOpen, &[ty_id, m_i + 1, 0, fvs, concl_id]);
    let (head, args) = spine(rows, concl_id);
    let args = rows.exprs(&args);
    let coded_mp = coded(rows, mp);
    let mp_id = rows.exprs(&coded_mp);
    let mut fields = blk.with_hdr(rows);
    fields.extend([
        ("r", r),
        ("rslot", rslot),
        ("r_n_idx", r_n_idx),
        ("tgt", 0),
        ("n_rules", 0),
        ("ty", ty_id),
        ("cls", cls),
        ("gty", ty_id),
        ("fvs", fvs),
        ("concl", concl_id),
        ("head", head),
        ("args", args),
        ("mp", mp_id),
    ]);
    rows.row("np-classes-reccls", &fields);
}

/// Add the rows deriving `NpCRRec(K, r)` for recursor `r` of type `ty` (major at `m_i`) over
/// `blk` and the positions `mp`; return its class, or `None` (no `reccls` row) where the
/// conclusion's head is no free variable or `classOfMotiveVar` is `none`.
#[allow(clippy::too_many_arguments)]
fn reccls(
    rows: &mut Rows,
    blk: &Blk,
    r: u64,
    ty: &Cl,
    m_i: u64,
    mp: &[u64],
    rslot: u64,
) -> Option<u64> {
    let (_, concl) = ce::open_pis_at_fvars(m_i + 1, ty, 0)?;
    let Cl::FVar(p, _) = ce::get_app_fn(&concl) else {
        return None;
    };
    let p = *p;
    if p < blk.n_p() {
        return None;
    }
    let cls = findn(rows, mp, p - blk.n_p(), 0);
    if cls == mp.len() as u64 {
        return None;
    }
    reccls_row(rows, blk, r, ty, m_i, mp, rslot, cls);
    Some(cls)
}

#[test]
fn reccls_nat() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    let fix = fixtures(&x).swap_remove(0);
    let (ty, _, m_i) = fix.recs[0].clone();
    let (blk, mp) = rec_block(&mut rows, &fix, 400, x[0]);
    assert_eq!(reccls(&mut rows, &blk, 0, &ty, m_i, &mp, x[3]), Some(0));
    rows.accept(&m);
    // Rejected: a recursor concluding at the successor's minor premise (`fvar 2`, no motive)
    // read as class 1.
    let (mut rows, _) = with_nat();
    let (blk, mp) = rec_block(&mut rows, &fix, 400, x[0]);
    let minor = with_head(&ty, m_i + 1, &ce::bvar(m_i - 2));
    assert_eq!(findn(&mut rows, &mp, 2, 0), 1);
    reccls_row(&mut rows, &blk, 0, &minor, m_i, &mp, x[3], 1);
    let reason = "the head is not a motive";
    rows.reject(&m, reason, Expect::Bus(Bus::Range12), "class 1 of 1");
}

/// On the six fixtures, every recursor with its conclusion's head moved to each binder in turn
/// (and to a constant): `NpCRRec` reads con-leche's `classRead` class of a second recursor of
/// that type, and has no row exactly where `classRead` is `none`.
#[test]
fn reccls_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    let (mut read, mut none, mut first) = (0, 0, 500);
    for fix in &fixtures(&x) {
        for (ty, r_p, m_i) in &fix.recs {
            let n = m_i + 1;
            for j in 0..=n {
                let head = match j < n {
                    true => ce::bvar(n - 1 - j),
                    false => ce::cnst(x[1], vec![]),
                };
                let variant = with_head(ty, n, &head);
                let two = Fix {
                    recs: vec![fix.recs[0].clone(), (variant.clone(), *r_p, *m_i)],
                    ..fix.clone()
                };
                let shapes = rec_shapes(&two);
                let expected =
                    cl::class_read(fix.n_p, &|i| fix.npc(i), &shapes).map(|rd| rd.rec_cls[1]);
                first += 1;
                let (blk, mp) = rec_block(&mut rows, fix, first, x[0]);
                let got = reccls(&mut rows, &blk, 1, &variant, *m_i, &mp, x[3]);
                assert_eq!(got, expected, "{} at binder {j}", fix.name);
                match got {
                    Some(_) => read += 1,
                    None => none += 1,
                }
            }
        }
    }
    assert!(read >= 10 && none >= 20, "{read} read, {none} none");
    rows.accept(&m);
}

// C21–C23: the classes' keys, majors, constructors and pins.

/// The header arrays in `NpHdrA` order.
const HDRA: [&str; 12] = [
    "hdra_params",
    "hdra_holes",
    "hdra_t_holes",
    "hdra_phs",
    "hdra_chs",
    "hdra_id_lv",
    "hdra_sh_lv",
    "hdra_rec_lv",
    "hdra_elim",
    "hdra_names",
    "hdra_recs",
    "hdra_member_apps",
];

/// The header arrays `NpHdrA(K, …)` with `params` and `shLv` (the others empty, `names` the
/// block), stated by hand; return the row fields.
fn with_hdra(rows: &mut Rows, blk: &Blk, params: u64, sh_lv: u64) -> Vec<(&'static str, u64)> {
    let (enil, lnil, zero) = (rows.exprs(&[]), rows.levels(&[]), rows.zero());
    let values = [
        params, enil, enil, enil, enil, lnil, sh_lv, lnil, zero, blk.block, enil, enil,
    ];
    blk.assume(rows, Bus::NpHdrA, &values);
    HDRA.iter().copied().zip(values).collect()
}

/// Class `c`'s key, the motive slot `c` of `ind` at the levels `lvls` over `ds`, moved to `params`
/// (`NpMap` op 7, read at the row's empty level array `lnil`: op 7 reads none,
/// `docs/nested-public/contract.md` §1.1); its entry and the move are stated by hand. Return the
/// row fields (with the header and its arrays, `shLv = sh_lv`) and the moved parameters.
#[allow(clippy::too_many_arguments)]
fn key_fields(
    rows: &mut Rows,
    blk: &Blk,
    c: u64,
    ind: u64,
    lvls: u64,
    ds: &[Cl],
    params: &[Cl],
    sh_lv: u64,
) -> (Vec<(&'static str, u64)>, Vec<Cl>) {
    let dsc: Vec<Cl> = ds
        .iter()
        .map(|d| cl::target_canon_params(params, d))
        .collect();
    let (ds_id, _) = store_all(rows, ds);
    let (dsc_id, _) = store_all(rows, &dsc);
    let (params_id, _) = store_all(rows, params);
    blk.assume(rows, Bus::NpSlot, &[c, 1, ind, lvls, ds_id, c, ind, 0]);
    let lnil = rows.levels(&[]);
    rows.assume(Bus::NpMap, &[7, 0, 0, 0, params_id, lnil, ds_id, dsc_id]);
    let mut fields = blk.with_hdr(rows);
    fields.extend(with_hdra(rows, blk, params_id, sh_lv));
    fields.extend([
        ("c", c),
        ("s", c),
        ("ind", ind),
        ("lvls", lvls),
        ("ds", ds_id),
        ("ctor", ind),
        ("n_ihs", 0),
        ("dsc", dsc_id),
        ("lnil", lnil),
    ]);
    (fields, dsc)
}

/// The block parameter `fvar 0 : Sort 0` and a recursor opener at it, `fvar 0 : Sort u`.
fn param_and_opener() -> (Cl, Cl) {
    let opener = ce::fvar(0, ce::sort(ClLevel::Param(0)));
    (ce::fvar(0, ce::sort0()), opener)
}

/// A control's departure from the honest facts it states by hand.
#[derive(Clone, Copy)]
struct Lie {
    /// `NpScopeA` of the moved parameters is stated.
    scoped: bool,
    /// The `NpCls` value at this position (`c` at 0) is stated one higher.
    cls: Option<usize>,
    /// The member index a `major-member` row claims.
    t: u64,
    /// The member index `NpMem` is stated at.
    mem_t: u64,
    /// The stated `nestOcc` bit of the outside parameters.
    nested: u64,
    /// The stated `isEquiv` code of the outside family's sort with the block's.
    same: u64,
    /// The stated residue of the outside family's type is a constant.
    headed: bool,
    /// The fact of this bus is not stated (`major-outside`'s family reads).
    omit: Option<Bus>,
}

const HONEST: Lie = Lie {
    scoped: true,
    cls: None,
    t: 0,
    mem_t: 0,
    nested: 1,
    same: 2,
    headed: false,
    omit: None,
};

impl Lie {
    /// Whether the fact of `bus` is stated.
    fn states(&self, bus: Bus) -> bool {
        self.omit != Some(bus)
    }
}

/// State `NpCls(K, values…)` by hand, changed as `lie` says.
fn assume_cls_lie(rows: &mut Rows, blk: &Blk, mut values: [u64; 9], lie: Lie) {
    if let Some(at) = lie.cls {
        values[at] += 1;
    }
    blk.assume(rows, Bus::NpCls, &values);
}

/// State `NpScopeA(xs, nP, 0)` (family `occur`) when `lie` says so.
fn assume_scope(rows: &mut Rows, blk: &Blk, xs: u64, lie: Lie) {
    if lie.scoped {
        rows.assume(Bus::NpScopeA, &[xs, blk.n_p(), 0]);
    }
}

/// Add the `key` row of class `c` (of `ind`, no levels) over `ds`, its scope stated when
/// `scoped`; return the moved parameters.
fn key_row(
    rows: &mut Rows,
    blk: &Blk,
    c: u64,
    ind: u64,
    ds: &[Cl],
    params: &[Cl],
    scoped: bool,
) -> Vec<Cl> {
    let lnil = rows.levels(&[]);
    let (fields, dsc) = key_fields(rows, blk, c, ind, lnil, ds, params, lnil);
    let (dsc_id, _) = store_all(rows, &dsc);
    let lie = Lie { scoped, ..HONEST };
    assume_scope(rows, blk, dsc_id, lie);
    rows.row("np-classes-key", &fields);
    dsc
}

#[test]
fn key() {
    let m = Mutations::new();
    let (param, opener) = param_and_opener();
    let params = std::slice::from_ref(&param);
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let nat = ce::cnst(slots[0], vec![]);
    let dsc = key_row(&mut rows, &blk, 0, slots[0], &[opener, nat], params, true);
    assert_eq!(dsc[0], param);
    rows.accept(&m);
    // Rejected: a loose bound variable, and a free variable at the boundary `fvarB = nP + 1`,
    // whose scope no `NpScopeA` states.
    for (ds, label) in [
        (ce::bvar(0), "bvar 0"),
        (ce::fvar(1, ce::sort0()), "fvar 1"),
    ] {
        let (mut rows, slots) = with_nat();
        let blk = Blk::new(&mut rows, &slots[..1], 1);
        key_row(&mut rows, &blk, 0, slots[0], &[ds], params, false);
        let reason = format!("{MISSING}NpScopeA");
        rows.reject(&m, &reason, Expect::Bus(Bus::NpScopeA), label);
    }
    // Rejected: the move read at a nonempty level array, with the map stated there (op 7 reads
    // no level array, so `classKeyCanon` is read at `lnil`, `docs/nested-public/contract.md` §1.1).
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let lnil = rows.levels(&[]);
    let nat = ce::cnst(slots[0], vec![]);
    let (mut fields, dsc) = key_fields(&mut rows, &blk, 0, slots[0], lnil, &[nat], params, lnil);
    let zero = rows.zero();
    let levels = rows.levels(&[zero]);
    let get = |name: &str| fields.iter().find(|(n, _)| *n == name).unwrap().1;
    let (params_id, ds_id, dsc_id) = (get("hdra_params"), get("ds"), get("dsc"));
    rows.assume(Bus::NpMap, &[7, 0, 0, 0, params_id, levels, ds_id, dsc_id]);
    let (dsc_stored, _) = store_all(&mut rows, &dsc);
    assert_eq!(dsc_stored, dsc_id);
    rows.assume(Bus::NpScopeA, &[dsc_id, blk.n_p(), 0]);
    for field in fields.iter_mut().filter(|(n, _)| *n == "lnil") {
        field.1 = levels;
    }
    rows.row("np-classes-key", &fields);
    let air = air_of(&m, "np-classes-key");
    rows.reject(
        &m,
        "lnil is not the empty level array",
        Expect::Air(air),
        "nonempty lnil",
    );
}

/// On 36 generated keys over `nP = 1`, `NpKeyOk` reads con-leche's `classKeyCanon`: the moved
/// parameters of every key are con-leche's, and the keys whose parameters con-leche scopes
/// (`bvarB = 0`, `fvarB ≤ nP`) are accepted with that scope stated as `NpScopeA`.
#[test]
fn key_agrees_with_conleche() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let (param, opener) = param_and_opener();
    let nat = ce::cnst(slots[0], vec![]);
    let atoms = [
        opener.clone(),
        param.clone(),
        ce::fvar(1, ce::sort0()),
        ce::bvar(0),
        nat.clone(),
        ce::app(nat.clone(), opener),
        ce::lam(nat.clone(), ce::bvar(0)),
        ce::app(nat.clone(), ce::bvar(1)),
    ];
    let params = [param];
    let mut seed = 11;
    let (mut scoped, mut out) = (0, 0);
    for c in 0..36 {
        let len = pick(&mut seed, 4);
        let ds: Vec<Cl> = (0..len)
            .map(|_| atoms[pick(&mut seed, atoms.len() as u64) as usize].clone())
            .collect();
        let key = cl::ClassKey {
            ind: slots[0],
            lvls: vec![],
            ds: ds.clone(),
        };
        let canon = cl::class_key_canon(&params, &key);
        let holds = canon
            .ds
            .iter()
            .all(|x| ce::bvar_b(x) == 0 && ce::fvar_b(x) <= 1);
        if holds {
            let dsc = key_row(&mut rows, &blk, c, slots[0], &ds, &params, true);
            assert_eq!(dsc, canon.ds);
            scoped += 1;
        } else {
            out += 1;
        }
    }
    assert!(scoped >= 8 && out >= 8, "{scoped} scoped, {out} not");
    rows.accept(&m);
}

/// Add the `major-member` row of class 0, the key of `ind` at `lvls` over `ds` (header levels
/// `sh_lv`), as member `lie.t` of the block of `members` with two constructors, and the facts
/// it reads, stated as `lie` says.
#[allow(clippy::too_many_arguments)]
fn major_member_row(
    rows: &mut Rows,
    blk: &Blk,
    members: &[u64],
    ind: u64,
    lvls: u64,
    sh_lv: u64,
    ds: &[Cl],
    params: &[Cl],
    lie: Lie,
) {
    let (mut fields, dsc) = key_fields(rows, blk, 0, ind, lvls, ds, params, sh_lv);
    let n_p = blk.n_p();
    let take = |xs: &[Cl]| xs[..xs.len().min(n_p as usize)].to_vec();
    let (pt, _) = store_all(rows, &take(params));
    let (params_id, _) = store_all(rows, params);
    let (dsc_id, _) = store_all(rows, &dsc);
    let (dsc_take, _) = store_all(rows, &take(&dsc));
    rows.assume(Bus::NpTake, &[dsc_id, n_p, dsc_take]);
    rows.assume(Bus::NpTake, &[params_id, n_p, pt]);
    let ty = rows.sort_zero();
    let t = lie.t;
    let lnil = rows.levels(&[]);
    let consts: Vec<u64> = members.iter().map(|&m| rows.cnst(m, lnil)).collect();
    let pre = rows.exprs(&consts[..t as usize]);
    rows.assume(Bus::NpTake, &[blk.block, t, pre]);
    ind_member(rows, &members[..t as usize], ind);
    blk.assume(rows, Bus::NpMem, &[lie.mem_t, ind, 0, 2, ty, ty]);
    assume_cls_lie(rows, blk, [0, ind, lvls, pt, n_p, 0, t + 1, 2, ty], lie);
    fields.extend([
        ("t", t),
        ("pre", pre),
        ("m_n_idx", 0),
        ("m_n_ctors", 2),
        ("m_type", ty),
        ("m_type_r", ty),
        ("pt", pt),
        ("former_ty", ty),
    ]);
    rows.row("np-classes-major-member", &fields);
}

#[test]
fn major_member() {
    let m = Mutations::new();
    let (param, opener) = param_and_opener();
    let params = std::slice::from_ref(&param);
    let ds = [opener.clone()];
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let lnil = rows.levels(&[]);
    major_member_row(
        &mut rows,
        &blk,
        &slots[..1],
        slots[0],
        lnil,
        lnil,
        &ds,
        params,
        HONEST,
    );
    rows.accept(&m);
    // Rejected: the key at a level the block does not have.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let (lnil, u) = (rows.levels(&[]), rows.param(0));
    let us = rows.levels(&[u]);
    major_member_row(
        &mut rows,
        &blk,
        &slots[..1],
        slots[0],
        us,
        lnil,
        &ds,
        params,
        HONEST,
    );
    let air = air_of(&m, "np-classes-major-member");
    rows.reject(&m, "not the block's", Expect::Air(air), "levels [u]");
    // Rejected: the key at another parameter than the block's.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let lnil = rows.levels(&[]);
    let other = [ce::fvar(1, ce::sort0())];
    major_member_row(
        &mut rows,
        &blk,
        &slots[..1],
        slots[0],
        lnil,
        lnil,
        &other,
        params,
        HONEST,
    );
    let reason = format!("{MISSING}NpTake");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpTake), "parameter fvar 1");
    // Rejected: the member's entry at another index.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 1);
    let lnil = rows.levels(&[]);
    let lie = Lie { mem_t: 1, ..HONEST };
    major_member_row(
        &mut rows,
        &blk,
        &slots[..1],
        slots[0],
        lnil,
        lnil,
        &ds,
        params,
        lie,
    );
    let reason = format!("{MISSING}NpMem");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpMem), "member 1");
    // Rejected: `Nat` at member 1 of the block `[Nat, Nat]`, whose first index is 0.
    let (mut rows, slots) = with_nat();
    let twice = [slots[0], slots[0]];
    let blk = Blk::new(&mut rows, &twice, 1);
    let lnil = rows.levels(&[]);
    let lie = Lie {
        t: 1,
        mem_t: 1,
        ..HONEST
    };
    major_member_row(
        &mut rows, &blk, &twice, slots[0], lnil, lnil, &ds, params, lie,
    );
    let reason = "missing structural premise Member(";
    rows.reject(
        &m,
        reason,
        Expect::Bus(Bus::IndMember),
        "not the first index",
    );
    // Rejected: a class table entry with another `nIdx`, `member` or `nCtors` than the member's.
    for (at, label) in [(5, "nIdx"), (6, "member"), (7, "nCtors")] {
        let (mut rows, slots) = with_nat();
        let blk = Blk::new(&mut rows, &slots[..1], 1);
        let lnil = rows.levels(&[]);
        let lie = Lie {
            cls: Some(at),
            ..HONEST
        };
        major_member_row(
            &mut rows,
            &blk,
            &slots[..1],
            slots[0],
            lnil,
            lnil,
            &ds,
            params,
            lie,
        );
        let reason = format!("{MISSING}NpCls");
        rows.reject(&m, &reason, Expect::Bus(Bus::NpCls), label);
    }
}

/// Add the `major-outside` row of class 0, the key of the outside family `ind : Prop → Prop`
/// (one parameter, constructor `ctor`) over `ds`, and the facts it reads, stated as `lie` says.
/// `short`: the family has two universe parameters and type `Prop → Sort (param 1)`, read at
/// the one level `[zero]` (review RV-gemini-classes B1).
#[allow(clippy::too_many_arguments)]
fn major_outside_row(
    rows: &mut Rows,
    blk: &Blk,
    members: &[u64],
    ind: u64,
    ctor: u64,
    ds: &[Cl],
    lie: Lie,
    short: bool,
) {
    let (param, _) = param_and_opener();
    let lnil = rows.levels(&[]);
    let lvls = if short {
        let z = rows.zero();
        rows.levels(&[z])
    } else {
        lnil
    };
    let arity = if short { 2 } else { 0 };
    let (mut fields, dsc) = key_fields(rows, blk, 0, ind, lvls, ds, &[param], lnil);
    ind_member(rows, members, ind);
    let kc = rows.cnst(ctor, lnil);
    let cs = rows.exprs(&[kc]);
    if lie.states(Bus::NpContainerRes) {
        blk.assume(rows, Bus::NpContainerRes, &[ind, 1, cs]);
    }
    let (dsc_id, _) = store_all(rows, &dsc);
    let dst: Vec<Cl> = dsc[..dsc.len().min(1)].to_vec();
    let (dst_id, _) = store_all(rows, &dst);
    rows.assume(Bus::NpTake, &[dsc_id, 1, dst_id]);
    assume_scope(rows, blk, dst_id, lie);
    rows.assume(Bus::NpOccAny, &[dst_id, blk.block, 0, 0, 0, lie.nested]);
    let vty = if short {
        ce::pi(ce::sort0(), ce::sort(ClLevel::Param(1)))
    } else {
        ce::pi(ce::sort0(), ce::sort0())
    };
    let vty_id = store(rows, &vty);
    let ki = rows.cnst(ind, lnil);
    let (all, ctors) = (rows.exprs(&[ki]), cs);
    if lie.states(Bus::NpViewInd) {
        blk.assume(
            rows,
            Bus::NpViewInd,
            &[0, ind, arity, vty_id, 1, 0, all, ctors],
        );
    }
    let (mut piall, _) = pi_all(rows, &vty);
    if lie.headed {
        // The type's residue stated as the family's own constant.
        let (pds, headed) = (piall[1].1, ki);
        rows.assume(Bus::NpPiAll, &[vty_id, 1, pds, headed]);
        piall[2].1 = headed;
    }
    if lie.states(Bus::NpLInst) {
        // Raw `param 1` is past `[zero]` and stays: the instantiation is the type itself.
        rows.assume(Bus::NpLInst, &[vty_id, lvls, vty_id]);
    }
    let ty = ce::inst_pis_with(&dst, &vty).expect("the family binds its parameter");
    let ty_id = store(rows, &ty);
    if lie.states(Bus::NpInstPis) {
        rows.assume(Bus::NpInstPis, &[dst_id, vty_id, ty_id]);
    }
    let (ipiall, res) = pi_all(rows, &ty);
    let Cl::Sort(s) = res else {
        panic!("the instance is no sort")
    };
    let s = level(rows, &s);
    rows.assume(Bus::ClEq, &[s, blk.hdr[13], lie.same]);
    let former_ty = rows.sort_zero();
    let n_idx = ipiall[0].1;
    let values = [0, ind, lvls, dst_id, 1, n_idx, 0, 1, former_ty];
    assume_cls_lie(rows, blk, values, lie);
    fields.extend([
        ("np", 1),
        ("cs", cs),
        ("dst", dst_id),
        ("arity", arity),
        ("vty", vty_id),
        ("nparams", 1),
        ("v_n_idx", 0),
        ("all", all),
        ("ctors", ctors),
        ("ty0", vty_id),
        ("ty", ty_id),
        ("former_ty", former_ty),
    ]);
    fields.extend(former_pi(piall));
    fields.extend(ipiall.into_iter().map(|(k, v)| match k {
        "pn" => ("n_idx", v),
        "pds" => ("ibs", v),
        _ => ("ires", v),
    }));
    rows.row("np-classes-major-outside", &fields);
}

/// A rejected `major-outside` control: parameters, family (`None`: outside), lie, reason,
/// expected failure and label.
type OutsideCase = (Vec<Cl>, Option<u64>, Lie, String, Expect, &'static str);

/// A block of `Nat` over `nP = 1` whose sort is `Prop`, and two slots outside it.
fn outside_block(rows: &mut Rows, slots: &[u64; 4]) -> (Blk, u64, u64) {
    let x = names(rows, slots);
    let mut blk = Blk::new(rows, &slots[..1], 1);
    blk.hdr[13] = rows.zero();
    (blk, x[4], x[5])
}

/// The rows of [`major_outside_row`] over `ds` with `lie`, at the family `ind` (the outside
/// slot when `None`), and the row set.
fn major_outside_control(ds: &[Cl], ind: Option<u64>, lie: Lie) -> Rows {
    let (mut rows, slots) = with_nat();
    let (blk, outside, ctor) = outside_block(&mut rows, &slots);
    let ind = ind.map_or(outside, |i| slots[i as usize]);
    major_outside_row(&mut rows, &blk, &slots[..1], ind, ctor, ds, lie, false);
    rows
}

/// RV-gemini-classes B1: a family with two universe parameters read at one level, `[zero]`, of
/// type `Prop → Sort (param 1)` in a block of sort `param 1`. In Lean the leftover parameter is
/// `num 1`, encoded `param 2` (`L = 1`), whose sort differs from the block's `num 0`; the raw
/// instantiation leaves it `param 1`, the block's sort, so the level list must cover the family's
/// parameters.
#[test]
fn major_outside_reads_every_level_parameter() {
    let m = Mutations::new();
    let (_, opener) = param_and_opener();
    let (mut rows, slots) = with_nat();
    let nat = ce::cnst(slots[0], vec![]);
    let (mut blk, outside, ctor) = outside_block(&mut rows, &slots);
    blk.hdr[13] = rows.param(1);
    let ds = [nat, opener];
    major_outside_row(
        &mut rows,
        &blk,
        &slots[..1],
        outside,
        ctor,
        &ds,
        HONEST,
        true,
    );
    rows.reject(
        &m,
        "fewer levels",
        Expect::Bus(Bus::Range12),
        "major-outside at [zero] of two",
    );
}

#[test]
fn major_outside() {
    let m = Mutations::new();
    let (_, opener) = param_and_opener();
    let (_, slots) = with_nat();
    let nat = ce::cnst(slots[0], vec![]);
    let ds = [nat.clone(), opener.clone()];
    major_outside_control(&ds, None, HONEST).accept(&m);
    let air = air_of(&m, "np-classes-major-outside");
    let missing = |bus: &str| format!("{MISSING}{bus}");
    let cases: Vec<OutsideCase> = vec![
        // The family's sort is not the block's.
        (
            ds.to_vec(),
            None,
            Lie { same: 1, ..HONEST },
            missing("ClEq"),
            Expect::Bus(Bus::ClEq),
            "another sort",
        ),
        // Parameters that mention no member.
        (
            vec![opener.clone(), nat.clone()],
            None,
            Lie {
                nested: 0,
                ..HONEST
            },
            missing("NpOccAny"),
            Expect::Bus(Bus::NpOccAny),
            "no member",
        ),
        // A member (`Nat`) taken as an outside family.
        (
            ds.to_vec(),
            Some(0),
            HONEST,
            "missing structural premise Member(".into(),
            Expect::Bus(Bus::IndMember),
            "member",
        ),
        // Fewer parameters than the container's.
        (
            vec![],
            None,
            HONEST,
            "fewer parameters".into(),
            Expect::Air(air),
            "no parameter",
        ),
        // Parameters out of scope (a loose bound variable).
        (
            vec![ce::bvar(0)],
            None,
            Lie {
                scoped: false,
                nested: 1,
                ..HONEST
            },
            missing("NpScopeA"),
            Expect::Bus(Bus::NpScopeA),
            "bvar 0",
        ),
        // A family whose type does not end in a sort.
        (
            ds.to_vec(),
            None,
            Lie {
                headed: true,
                ..HONEST
            },
            "does not end in a sort".into(),
            Expect::Air(air),
            "headed former",
        ),
        // Class table entries with another `nPc`, `nIdx`, `member` or `nCtors`.
        (
            ds.to_vec(),
            None,
            Lie {
                cls: Some(4),
                ..HONEST
            },
            missing("NpCls"),
            Expect::Bus(Bus::NpCls),
            "nPc",
        ),
        (
            ds.to_vec(),
            None,
            Lie {
                cls: Some(5),
                ..HONEST
            },
            missing("NpCls"),
            Expect::Bus(Bus::NpCls),
            "nIdx",
        ),
        (
            ds.to_vec(),
            None,
            Lie {
                cls: Some(6),
                ..HONEST
            },
            missing("NpCls"),
            Expect::Bus(Bus::NpCls),
            "member",
        ),
        (
            ds.to_vec(),
            None,
            Lie {
                cls: Some(7),
                ..HONEST
            },
            missing("NpCls"),
            Expect::Bus(Bus::NpCls),
            "nCtors",
        ),
    ];
    // pubOutsideIdx's and targetCtorsOf's reads, each unstated: no container, no `indInfo`, no
    // level instance, no parameter instance.
    for bus in [
        Bus::NpContainerRes,
        Bus::NpViewInd,
        Bus::NpLInst,
        Bus::NpInstPis,
    ] {
        let lie = Lie {
            omit: Some(bus),
            ..HONEST
        };
        let reason = missing(&format!("{bus:?}"));
        let label = format!("no {bus:?}");
        major_outside_control(&ds, None, lie).reject(&m, &reason, Expect::Bus(bus), &label);
    }
    for (ds, ind, lie, reason, expected, label) in cases {
        major_outside_control(&ds, ind, lie).reject(&m, &reason, expected, label);
    }
}

/// The class fields of an entry of `ind` with `n_ctors` constructors and parameters `ds`.
fn cls_of(rows: &mut Rows, ind: u64, ds: u64, n_ctors: u64) -> Vec<(&'static str, u64)> {
    let (lnil, ty) = (rows.levels(&[]), rows.sort_zero());
    vec![
        ("ind", ind),
        ("lvls", lnil),
        ("ds", ds),
        ("n_pc", 0),
        ("n_idx", 0),
        ("n_ctors", n_ctors),
        ("former_ty", ty),
    ]
}

/// State `NpCls(K, c, …cls, member)` by hand.
fn assume_cls(rows: &mut Rows, blk: &Blk, c: u64, cls: &[(&'static str, u64)], member: u64) {
    let v = |name: &str| cls.iter().find(|(k, _)| *k == name).unwrap().1;
    let values = [
        c,
        v("ind"),
        v("lvls"),
        v("ds"),
        v("n_pc"),
        v("n_idx"),
        member,
        v("n_ctors"),
        v("former_ty"),
    ];
    blk.assume(rows, Bus::NpCls, &values);
}

/// Add the rows deriving `NpClsCtors(K, 0, 0)` for class 0 of `ind` with the constructors
/// `ctors` (`(slot, nF)`, the class table's) against `real` (the member's or the container's):
/// member 0 when `member`, else an outside class.
fn clsctors(
    rows: &mut Rows,
    blk: &Blk,
    ind: u64,
    member: bool,
    ctors: &[(u64, u64)],
    real: &[(u64, u64)],
    entry: Option<(u64, u64)>,
) {
    let enil = rows.exprs(&[]);
    let cls = cls_of(rows, ind, enil, ctors.len() as u64);
    let code = u64::from(member);
    assume_cls(rows, blk, 0, &cls, code);
    let mut fields = blk.key();
    fields.extend([("c", 0), ("member", code)]);
    fields.extend(cls.iter().copied());
    rows.row("np-classes-clsctors-nil", &fields);
    let lnil = rows.levels(&[]);
    let entries: Vec<u64> = real.iter().map(|&(k, _)| rows.cnst(k, lnil)).collect();
    let cs = rows.exprs(&entries);
    if !member {
        blk.assume(rows, Bus::NpContainerRes, &[ind, 0, cs]);
    }
    let ty = rows.sort_zero();
    for (j, (&(slot, nf), &(k, real_nf))) in ctors.iter().zip(real).enumerate().rev() {
        let j = j as u64;
        blk.assume(rows, Bus::NpClsCtor, &[0, j, slot, nf]);
        let mut fields = blk.key();
        fields.extend([("c", 0), ("j", j), ("slot", slot), ("nf", nf)]);
        fields.extend(cls.iter().copied());
        if member {
            blk.assume(rows, Bus::NpCtorE, &[0, j, k, real_nf, ty, ty]);
            fields.extend([("t", 0), ("cty", ty), ("cty_r", ty)]);
            rows.row("np-classes-clsctors-member", &fields);
        } else {
            get(rows, &entries, j as usize);
            // The entry of `k`, at the stated container and `ok` bit.
            let (container, ok) = entry.unwrap_or((ind, 1));
            blk.assume(rows, Bus::NpCtorEntry, &[container, k, ok, 0, real_nf]);
            fields.extend([("cs", cs), ("x", entries[j as usize]), ("e_n_pc", 0)]);
            rows.row("np-classes-clsctors-outside", &fields);
        }
    }
}

#[test]
fn clsctors_nil() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    clsctors(&mut rows, &blk, slots[0], true, &[], &[], None);
    rows.accept(&m);
    // Rejected: a class with two constructors ended at 0.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let enil = rows.exprs(&[]);
    let cls = cls_of(&mut rows, slots[0], enil, 2);
    assume_cls(&mut rows, &blk, 0, &cls, 1);
    let mut fields = blk.key();
    fields.extend([("c", 0), ("member", 1)]);
    fields.extend(cls_of(&mut rows, slots[0], enil, 0));
    rows.row("np-classes-clsctors-nil", &fields);
    let reason = format!("{MISSING}NpCls");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpCls), "end at 0");
}

#[test]
fn clsctors_member() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let ctors = [(slots[1], 0), (slots[2], 1)];
    clsctors(&mut rows, &blk, slots[0], true, &ctors, &ctors, None);
    rows.accept(&m);
    // Rejected: the table's successor with no field.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    let table = [(slots[1], 0), (slots[2], 0)];
    clsctors(&mut rows, &blk, slots[0], true, &table, &ctors, None);
    let reason = format!("{MISSING}NpCtorE");
    rows.reject(
        &m,
        &reason,
        Expect::Bus(Bus::NpCtorE),
        "succ without a field",
    );
}

#[test]
fn clsctors_outside() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let (blk, ind, ctor) = outside_block(&mut rows, &slots);
    clsctors(
        &mut rows,
        &blk,
        ind,
        false,
        &[(ctor, 1)],
        &[(ctor, 1)],
        None,
    );
    rows.accept(&m);
    // Rejected: the table names another constructor than the container's.
    let (mut rows, slots) = with_nat();
    let (blk, ind, ctor) = outside_block(&mut rows, &slots);
    let other = slots[1];
    clsctors(
        &mut rows,
        &blk,
        ind,
        false,
        &[(other, 1)],
        &[(ctor, 1)],
        None,
    );
    let entry = [ind, other, 1, 0, 1];
    blk.assume(&mut rows, Bus::NpCtorEntry, &entry);
    let air = air_of(&m, "np-classes-clsctors-outside");
    rows.reject(
        &m,
        "not the class table's",
        Expect::Air(air),
        "another constructor",
    );
    // Rejected: the container's constructor not kept (`ok = 0`), or kept for another container.
    for (entry, label) in [((0, 0), "ok 0"), ((1, 1), "another container")] {
        let (mut rows, slots) = with_nat();
        let (blk, ind, ctor) = outside_block(&mut rows, &slots);
        let entry = (if entry.0 == 0 { ind } else { slots[0] }, entry.1);
        clsctors(
            &mut rows,
            &blk,
            ind,
            false,
            &[(ctor, 1)],
            &[(ctor, 1)],
            Some(entry),
        );
        let reason = format!("{MISSING}NpCtorEntry");
        rows.reject(&m, &reason, Expect::Bus(Bus::NpCtorEntry), label);
    }
}

/// `NpPiAll` fields of a family's stored type, named as the `major` and `pins` rows name them.
fn former_pi(piall: Vec<(&'static str, u64)>) -> Vec<(&'static str, u64)> {
    piall
        .into_iter()
        .map(|(k, v)| match k {
            "pn" => ("pn", v),
            "pds" => ("pbs", v),
            _ => ("pres", v),
        })
        .collect()
}

#[test]
fn pins_member() {
    let m = Mutations::new();
    for member in [1, 0] {
        let (mut rows, slots) = with_nat();
        let blk = Blk::new(&mut rows, &slots[..1], 0);
        let enil = rows.exprs(&[]);
        let cls = cls_of(&mut rows, slots[0], enil, 0);
        assume_cls(&mut rows, &blk, 0, &cls, member);
        let mut fields = blk.key();
        fields.extend([("c", 0), ("member", member)]);
        fields.extend(cls);
        rows.row("np-classes-pins-member", &fields);
        if member == 1 {
            rows.accept(&m);
        } else {
            // Rejected: an outside class taken for a member.
            let air = air_of(&m, "np-classes-pins-member");
            rows.reject(&m, "at an outside class", Expect::Air(air), "outside");
        }
    }
}

/// Add the rows deriving `NpPins(K, 0)` for the outside class 0 of `ind : Prop → Prop` over the
/// parameters `ds`, each typed by a stated `NpInfer` when `typed`; the family's `indInfo` with
/// `arity` level parameters is stated by hand.
fn pins_outside(rows: &mut Rows, blk: &Blk, ind: u64, ds: &[u64], typed: bool, arity: u64) {
    let ds_id = rows.exprs(ds);
    let cls = cls_of(rows, ind, ds_id, 0);
    assume_cls(rows, blk, 0, &cls, 0);
    let mut fields = blk.key();
    fields.extend([("c", 0), ("j", ds.len() as u64)]);
    fields.extend(cls.iter().copied());
    rows.row("np-classes-pinsds-nil", &fields);
    let header = blk.with_hdr(rows);
    let aty = rows.sort_zero();
    for j in (0..ds.len()).rev() {
        get(rows, ds, j);
        if typed {
            blk.assume(rows, Bus::NpInfer, &[1, 0, blk.n_p(), ds[j], aty]);
        }
        let mut fields = header.clone();
        fields.extend([
            ("c", 0),
            ("j", j as u64),
            ("a", ds[j]),
            ("aty", aty),
            ("ih", 0),
        ]);
        fields.extend(cls.iter().copied());
        rows.row("np-classes-pinsds-step", &fields);
    }
    let vty = ce::pi(ce::sort0(), ce::sort0());
    let vty_id = store(rows, &vty);
    let lnil = rows.levels(&[]);
    let ki = rows.cnst(ind, lnil);
    let (all, enil) = (rows.exprs(&[ki]), rows.exprs(&[]));
    let info = [0, ind, arity, vty_id, 1, 0, all, enil];
    blk.assume(rows, Bus::NpViewInd, &info);
    let (piall, _) = pi_all(rows, &vty);
    rows.assume(Bus::NpLInst, &[vty_id, lnil, vty_id]);
    blk.assume(rows, Bus::NpSpine, &[1, 0, blk.n_p(), vty_id, ds_id, 0]);
    let mut fields = header;
    fields.push(("c", 0));
    fields.extend(cls);
    fields.extend([
        ("arity", arity),
        ("vty", vty_id),
        ("nparams", 1),
        ("v_n_idx", 0),
        ("all", all),
        ("ctors", enil),
        ("ty0", vty_id),
        ("sh", 0),
    ]);
    fields.extend(former_pi(piall));
    rows.row("np-classes-pins-outside", &fields);
}

/// A row set with the outside block of [`outside_block`] and its family's parameter `Nat`.
fn pins_block() -> (Rows, Blk, u64, u64) {
    let (mut rows, slots) = with_nat();
    let (blk, ind, _) = outside_block(&mut rows, &slots);
    let lnil = rows.levels(&[]);
    let nat = rows.cnst(slots[0], lnil);
    (rows, blk, ind, nat)
}

#[test]
fn pins_outside_typed() {
    let m = Mutations::new();
    let (mut rows, blk, ind, nat) = pins_block();
    pins_outside(&mut rows, &blk, ind, &[nat], true, 0);
    rows.accept(&m);
    // Rejected: the family has one level parameter, the class none.
    let (mut rows, blk, ind, nat) = pins_block();
    pins_outside(&mut rows, &blk, ind, &[nat], true, 1);
    let air = air_of(&m, "np-classes-pins-outside");
    rows.reject(&m, "level count", Expect::Air(air), "arity 1");
}

#[test]
fn pinsds_nil() {
    let m = Mutations::new();
    let (mut rows, blk, ind, _) = pins_block();
    pins_outside(&mut rows, &blk, ind, &[], true, 0);
    rows.accept(&m);
    // Rejected: the parameters end before the class's only one.
    let (mut rows, blk, ind, nat) = pins_block();
    let ds = rows.exprs(&[nat]);
    let cls = cls_of(&mut rows, ind, ds, 0);
    assume_cls(&mut rows, &blk, 0, &cls, 0);
    let mut fields = blk.key();
    fields.extend([("c", 0), ("j", 0)]);
    fields.extend(cls);
    rows.row("np-classes-pinsds-nil", &fields);
    let air = air_of(&m, "np-classes-pinsds-nil");
    rows.reject(
        &m,
        "before the last parameter",
        Expect::Air(air),
        "end at 0",
    );
}

#[test]
fn pinsds_step() {
    let m = Mutations::new();
    let (mut rows, blk, ind, nat) = pins_block();
    let nat_nat = rows.app(nat, nat);
    pins_outside(&mut rows, &blk, ind, &[nat, nat_nat], true, 0);
    rows.accept(&m);
    // Rejected: an untyped parameter.
    let (mut rows, blk, ind, nat) = pins_block();
    pins_outside(&mut rows, &blk, ind, &[nat], false, 0);
    let reason = format!("{MISSING}NpInfer");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpInfer), "untyped");
}

// C20–C24 over the classes.

/// Add the class chain's rows over `n` classes, each class's facts (`NpKeyOk`, `NpMajor`,
/// `NpPins`, `NpClsCtors(K, c, 0)`) stated by hand except `NpPins` of `unpinned`.
fn classes_steps(rows: &mut Rows, blk: &Blk, n: u64, unpinned: Option<u64>) {
    let fields = blk.with_hdr(rows);
    rows.row("np-classes-classes-step-nil", &fields);
    for c in (0..n).rev() {
        blk.assume(rows, Bus::NpKeyOk, &[c]);
        blk.assume(rows, Bus::NpMajor, &[c]);
        if unpinned != Some(c) {
            blk.assume(rows, Bus::NpPins, &[c]);
        }
        blk.assume(rows, Bus::NpClsCtors, &[c, 0]);
        let mut fields = blk.key();
        fields.push(("c", c));
        rows.row("np-classes-classes-step-step", &fields);
    }
}

/// Add the `done` row over the slots whose motive flags are `motives` (positions derived),
/// `NpCRead` and `NpMemScanAll(K, 0)` stated by hand.
fn classes_done(rows: &mut Rows, blk: &Blk, ind: u64, motives: &[bool]) {
    let mp = motpos(rows, blk, ind, motives);
    let coded_mp = coded(rows, &mp);
    let mp = rows.exprs(&coded_mp);
    blk.assume(rows, Bus::NpCRead, &[]);
    blk.assume(rows, Bus::NpMemScanAll, &[0]);
    let mut fields = blk.with_hdr(rows);
    fields.push(("mp", mp));
    rows.row("np-classes-classes-done", &fields);
}

/// A block of `Nat` with `n_cls` classes over `n_slots` slots.
fn classes_block(rows: &mut Rows, nat: u64, n_slots: u64, n_cls: u64) -> Blk {
    let mut blk = Blk::new(rows, &[nat], 0);
    blk.hdr[7] = n_slots;
    blk.hdr[8] = n_cls;
    blk
}

#[test]
fn classes_step_nil() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = classes_block(&mut rows, slots[0], 3, 2);
    classes_steps(&mut rows, &blk, 2, None);
    rows.accept(&m);
    // Rejected: the classes are walked without the end.
    rows.remove("np-classes-classes-step-nil", 0);
    let reason = format!("{MISSING}NpClassesStep");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpClassesStep), "no start");
}

#[test]
fn classes_step_step() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = classes_block(&mut rows, slots[0], 3, 2);
    classes_steps(&mut rows, &blk, 2, None);
    rows.accept(&m);
    // Rejected: class 1's pins unchecked.
    let (mut rows, slots) = with_nat();
    let blk = classes_block(&mut rows, slots[0], 3, 2);
    classes_steps(&mut rows, &blk, 2, Some(1));
    let reason = format!("{MISSING}NpPins");
    rows.reject(&m, &reason, Expect::Bus(Bus::NpPins), "class 1 unpinned");
}

#[test]
fn classes_done_counts_the_motives() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let blk = classes_block(&mut rows, slots[0], 2, 1);
    classes_steps(&mut rows, &blk, 1, None);
    classes_done(&mut rows, &blk, slots[0], &[true, false]);
    rows.accept(&m);
    // Rejected: two motives read for one class (C22).
    let (mut rows, slots) = with_nat();
    let blk = classes_block(&mut rows, slots[0], 2, 1);
    classes_steps(&mut rows, &blk, 1, None);
    classes_done(&mut rows, &blk, slots[0], &[true, true]);
    let air = air_of(&m, "np-classes-classes-done");
    rows.reject(&m, "not the classes", Expect::Air(air), "two motives");
}

/// A numeric field of the `nth` row of `rule`.
fn field_of(rows: &Rows, rule: &str, nth: usize, name: &str) -> u64 {
    let row = rows
        .certificate()
        .rules
        .iter()
        .filter(|r| r.rule == rule)
        .nth(nth)
        .unwrap_or_else(|| panic!("no row {nth} of {rule}"));
    let vlean_cert::Field::Integer(n) = row.fields[name] else {
        panic!("{name} is not a number")
    };
    n
}

/// The review's controls of `pins-outside`, `crslots-motive`, `crslots-minor`, `crminor`,
/// `cread`, `reccls` and `classes-done`, premise by premise.
#[test]
fn classes_premises_one_at_a_time() {
    let m = Mutations::new();
    // `pins-outside`.
    let pins = || {
        let (mut rows, blk, ind, nat) = pins_block();
        pins_outside(&mut rows, &blk, ind, &[nat], true, 0);
        rows
    };
    for bus in [Bus::NpSpine, Bus::NpViewInd, Bus::NpLInst] {
        let rows = super::harness::dropping(move |b, _| b == bus, pins);
        rows.reject(
            &m,
            MISSING,
            Expect::Bus(bus),
            &format!("pins-outside without {bus:?}"),
        );
    }
    let mut rows = pins();
    rows.remove("np-classes-pinsds-step", 0);
    rows.reject_at(
        &m,
        &format!("{MISSING}NpPinsDs"),
        &[],
        &[Bus::NpPinsDs],
        "pins-outside without its parameters typed",
    );
    let mut rows = pins();
    let r = "np-classes-pins-outside";
    let (vty, pn, pbs) = (
        field_of(&rows, r, 0, "vty"),
        field_of(&rows, r, 0, "pn"),
        field_of(&rows, r, 0, "pbs"),
    );
    rows.assume(Bus::NpPiAll, &[vty, pn, pbs, vty]);
    rows.set(r, 0, "pres", vty);
    rows.reject_at(
        &m,
        "the former does not end in a sort",
        &["group-np-class"],
        &[],
        "pins-outside at a definition-headed former",
    );
    // `crslots-motive` and `crslots-minor` (the slots of `Nat.rec`).
    for rule in ["np-classes-crslots-motive", "np-classes-crslots-minor"] {
        let (mut rows, _) = crslots_nat(3);
        rows.set(rule, 0, "n", 0);
        let reason = if rule == "np-classes-crslots-motive" {
            "with no slot left"
        } else {
            "NpCRSlots("
        };
        rows.reject_at(
            &m,
            reason,
            &[],
            &[Bus::Range12, Bus::NpCRSlots],
            &format!("{rule} at n = 0"),
        );
        let (mut rows, _) = crslots_nat(3);
        let s0 = rows.sort_zero();
        rows.set(rule, 0, "e", s0);
        let buses: &[Bus] = if rule == "np-classes-crslots-minor" {
            &[Bus::NpCRSlots]
        } else {
            &[]
        };
        let reason = if rule == "np-classes-crslots-motive" {
            "the term is not the binder"
        } else {
            "NpCRSlots("
        };
        rows.reject_at(
            &m,
            reason,
            &["group-np-class"],
            buses,
            &format!("{rule} at a term that is no pi"),
        );
    }
    let (mut rows, _) = crslots_nat(3);
    let r = "np-classes-crslots-minor";
    let (dom, mm, bs) = (
        field_of(&rows, r, 0, "dom"),
        field_of(&rows, r, 0, "m"),
        field_of(&rows, r, 0, "bs"),
    );
    let s0 = rows.sort_zero();
    rows.assume(Bus::NpPiAll, &[dom, mm, bs, s0]);
    rows.set(r, 0, "res", s0);
    rows.reject_at(
        &m,
        "the binder ends in a sort",
        &["group-np-class"],
        &[],
        "crslots-minor at a motive binder",
    );
    let r = "np-classes-crslots-motive";
    let (mut rows, _) = crslots_nat(3);
    let (dom, mm, bs) = (
        field_of(&rows, r, 0, "dom"),
        field_of(&rows, r, 0, "m"),
        field_of(&rows, r, 0, "bs"),
    );
    let res = rows.bvar(0);
    rows.assume(Bus::NpPiAll, &[dom, mm, bs, res]);
    rows.set(r, 0, "res", res);
    rows.reject_at(
        &m,
        "the binder does not end in a sort",
        &["group-np-class"],
        &[],
        "crslots-motive at a binder that is no sort",
    );
    let (mut rows, _) = crslots_nat(3);
    let (dom, mm, res) = (
        field_of(&rows, r, 0, "dom"),
        field_of(&rows, r, 0, "m"),
        field_of(&rows, r, 0, "res"),
    );
    let nil = rows.exprs(&[]);
    rows.assume(Bus::NpPiAll, &[dom, mm, nil, res]);
    rows.set(r, 0, "bs", nil);
    rows.reject_at(
        &m,
        "the motive has no binder",
        &["group-np-class"],
        &[Bus::Spine],
        "crslots-motive without binders",
    );
    let (mut rows, _) = crslots_nat(3);
    let s0 = rows.sort_zero();
    rows.set(r, 0, "h", s0);
    rows.reject_at(
        &m,
        "missing structural premise Spine(",
        &["group-np-class"],
        &[Bus::Spine],
        "crslots-motive at a head that is no constant",
    );
    let (mut rows, _) = crslots_nat(3);
    let npc = rows
        .certificate()
        .rules
        .iter()
        .find(|r| r.rule.starts_with("np-classes-npc-"))
        .unwrap()
        .rule
        .clone();
    rows.remove(&npc, 0);
    rows.reject_at(
        &m,
        &format!("{MISSING}NpNPc"),
        &[],
        &[Bus::NpNPc],
        "crslots-motive without the family's parameter count",
    );
    let rows = super::harness::dropping(|b, _| b == Bus::NpTake, || crslots_nat(3).0);
    rows.reject_at(
        &m,
        &format!("{MISSING}NpTake"),
        &[],
        &[Bus::NpTake],
        "crslots-motive without the parameters taken",
    );
    // `crminor` on `Nat.succ`'s minor premise.
    let minor = || {
        let (mut rows, slots) = with_nat();
        let blk = Blk::new(&mut rows, &slots[..1], 0);
        crminor(
            &mut rows,
            &blk,
            &[0],
            2,
            &succ_minor(&slots),
            2,
            slots[0],
            None,
        );
        rows
    };
    for name in ["h", "h2"] {
        let mut rows = minor();
        let s0 = rows.sort_zero();
        rows.set("np-classes-crminor", 0, name, s0);
        let buses: &[Bus] = if name == "h" {
            &[Bus::Spine]
        } else {
            &[Bus::Spine, Bus::NpSlot]
        };
        rows.reject_at(
            &m,
            "missing structural premise Spine(",
            &["group-np-class"],
            buses,
            &format!("crminor at {name} of another shape"),
        );
    }
    let mut rows = minor();
    let first = rows
        .certificate()
        .rules
        .iter()
        .position(|r| r.rule.starts_with("np-classes-crih-"))
        .unwrap();
    let name = rows.certificate().rules[first].rule.clone();
    rows.remove(&name, 0);
    rows.reject_at(
        &m,
        &format!("{MISSING}NpCRIh"),
        &[],
        &[Bus::NpCRIh],
        "crminor without its inductive hypotheses",
    );
    // `cread`, `reccls` and `classes-done`.
    let (mut rows, slots) = with_nat();
    let x = names(&rows, &slots);
    let fix = fixtures(&x).swap_remove(0);
    let read = |rows: &mut Rows| {
        let blk = read_block(rows, &fix, 100, &[0], x[3]);
        cread(rows, &blk, &fix, &[0], x[3], x[0]);
    };
    read(&mut rows);
    let s0 = rows.sort_zero();
    let one = rows.exprs(&[s0]);
    rows.set("np-classes-cread", 0, "nil", one);
    rows.reject_at(
        &m,
        "the motive positions do not start empty",
        &["group-np-class"],
        &[Bus::NpCRSlots],
        "cread at a nonempty start",
    );
    let (mut rows, _) = with_nat();
    read(&mut rows);
    rows.remove("np-classes-crrecall-nil", 0);
    rows.reject_at(
        &m,
        &format!("{MISSING}NpCRRecAll"),
        &[],
        &[Bus::NpCRRecAll],
        "cread without the recursors' classes",
    );
    // `reccls` at a conclusion whose head is no variable, and opened at `mI` instead of
    // `mI + 1` binders.
    let rec = |rows: &mut Rows| {
        let (ty, _, m_i) = fix.recs[0].clone();
        let (blk, mp) = rec_block(rows, &fix, 400, x[0]);
        reccls(rows, &blk, 0, &ty, m_i, &mp, x[3]);
        (ty, m_i)
    };
    let (mut rows, _) = with_nat();
    rec(&mut rows);
    let s0 = rows.sort_zero();
    rows.set("np-classes-reccls", 0, "head", s0);
    rows.reject_at(
        &m,
        "missing structural premise Spine(",
        &["group-np-class"],
        &[Bus::Spine],
        "reccls at a head that is no variable",
    );
    let m_i = fix.recs[0].2;
    let rows = super::harness::dropping(
        move |b, v| b == Bus::NpOpen && v[1] == m_i + 1,
        || {
            let (mut rows, _) = with_nat();
            rec(&mut rows);
            rows
        },
    );
    rows.reject_at(
        &m,
        &format!("{MISSING}NpOpen"),
        &[],
        &[Bus::NpOpen],
        "reccls without the opening at mI + 1",
    );
    // `classes-done` without the read, the classes' walk, or the members' scan.
    let done = |skip: &'static str| {
        let (mut rows, slots) = with_nat();
        let blk = classes_block(&mut rows, slots[0], 2, 1);
        classes_steps(&mut rows, &blk, 1, None);
        let rows = super::harness::dropping(
            move |b, _| {
                (skip == "read" && b == Bus::NpCRead) || (skip == "scan" && b == Bus::NpMemScanAll)
            },
            move || {
                classes_done(&mut rows, &blk, slots[0], &[true, false]);
                rows
            },
        );
        rows
    };
    done("read").reject_at(
        &m,
        &format!("{MISSING}NpCRead"),
        &[],
        &[Bus::NpCRead],
        "classes-done without the read",
    );
    done("scan").reject_at(
        &m,
        &format!("{MISSING}NpMemScanAll"),
        &[],
        &[Bus::NpMemScanAll],
        "classes-done without the members' scan",
    );
    let mut rows = done("");
    rows.remove("np-classes-classes-step-step", 0);
    rows.reject_at(
        &m,
        &format!("{MISSING}NpClassesStep"),
        &[],
        &[Bus::NpClassesStep],
        "classes-done without the classes' walk",
    );
}
