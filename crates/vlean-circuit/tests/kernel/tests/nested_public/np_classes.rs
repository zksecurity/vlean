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
    "np-classes-crih-skip-motive",
    "np-classes-crih-skip-noargs",
    "np-classes-crih-skip-lasthead",
    "np-classes-crih-skip-below",
    "np-classes-crminor",
    "np-classes-npc-member",
    "np-classes-npc-ind",
    "np-classes-npc-other-kind",
    "np-classes-npc-other-block",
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
    /// The case of the IH filterMap at binder `q`, and its `low` bit for `skip-motive`.
    fn case(&self, q: usize) -> (&'static str, u64) {
        let ty = ce::fvar_type_d(&self.fvs[q]);
        let res = ce::pi_result(&ty).clone();
        let Cl::FVar(p, _) = ce::get_app_fn(&res) else {
            return ("np-classes-crih-skip-head", 0);
        };
        if *p < self.blk.n_p() {
            return ("np-classes-crih-skip-motive", 1);
        }
        if cl::class_of_motive_var(self.blk.n_p(), &self.mp, *p).is_none() {
            return ("np-classes-crih-skip-motive", 0);
        }
        let Some(a) = ce::get_app_args(&res).last().cloned() else {
            return ("np-classes-crih-skip-noargs", 0);
        };
        match ce::get_app_fn(&a) {
            Cl::FVar(f, _) if *f >= self.d => ("np-classes-crih-hit", 0),
            Cl::FVar(..) => ("np-classes-crih-skip-below", 0),
            _ => ("np-classes-crih-skip-lasthead", 0),
        }
    }

    /// Add the row of `rule` at binder `q` with `l` IHs before it, and the rows and facts it
    /// reads except the rest of the binders; return the IH `(field, class)` of a hit.
    fn row(&self, rows: &mut Rows, q: usize, l: u64, rule: &str, low: u64) -> Option<(u64, u64)> {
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
            if rule == "np-classes-crih-skip-motive" {
                fields.push(("low", low));
                if low == 0 {
                    findn(rows, &self.mp, rel, 0);
                }
            } else {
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
            let (rule, low) = self.case(q);
            let at = l + ihs.len() as u64;
            if let Some((field, t)) = self.row(rows, q, at, rule, low) {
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
fn crih_control(rule: &str, q: usize, low: u64, reason: &str, expected: Expect) {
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
    let ih = minor.row(&mut rows, q, if q == 6 { 1 } else { 0 }, rule, low);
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
        minor.row(&mut rows, 0, 0, "np-classes-crih-hit", 0),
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
    crih_control("np-classes-crih-skip-head", 3, 0, reason, Expect::Air(""));
}

#[test]
fn crih_skip_motive() {
    // Rejected: the bare motive (binder 3) skipped as if `findIdx?` missed it.
    let reason = &format!("{MISSING}NpFindN");
    crih_control(
        "np-classes-crih-skip-motive",
        3,
        0,
        reason,
        Expect::Bus(Bus::NpFindN),
    );
}

#[test]
fn crih_skip_noargs() {
    // Rejected: the motive at a constant (binder 4) skipped as if it had no argument.
    let reason = "does not match the rule";
    crih_control("np-classes-crih-skip-noargs", 4, 0, reason, Expect::Air(""));
}

#[test]
fn crih_skip_lasthead() {
    // Rejected: the motive at a variable (binder 5) skipped as if that were no variable.
    let reason = "the last argument's head is a free variable";
    crih_control(
        "np-classes-crih-skip-lasthead",
        5,
        0,
        reason,
        Expect::Air(""),
    );
}

#[test]
fn crih_skip_below() {
    // Rejected: the recursive field (binder 6) skipped as if its variable were below `d`.
    let reason = "at or above d";
    crih_control(
        "np-classes-crih-skip-below",
        6,
        0,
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
    } else if rank(rows, i) >= blk.first {
        ("np-classes-npc-other-block", 0)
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
fn npc_other_block() {
    let m = Mutations::new();
    let (mut rows, slots) = with_nat();
    let mut blk = Blk::new(&mut rows, &slots[..1], 3);
    blk.first = rank(&rows, slots[3]);
    assert_eq!(npc(&mut rows, &blk, &slots[..1], slots[3], None), 0);
    rows.accept(&m);
    // Rejected: `Nat.rec` read as a block constant of a later block.
    let (mut rows, slots) = with_nat();
    let mut blk = Blk::new(&mut rows, &slots[..1], 3);
    blk.first = rank(&rows, slots[3]) + 1;
    npc_row(
        &mut rows,
        &blk,
        &slots[..1],
        "np-classes-npc-other-block",
        slots[3],
        0,
    );
    rows.reject(
        &m,
        "before the block",
        Expect::Bus(Bus::Range12),
        "rec before",
    );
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

/// Add the rows deriving `NpCRRecAll(K, n)`; `NpCRRec(K, r)` (its rule waits for a contract
/// fix) is stated by hand for every `r < n` in `with`.
pub(super) fn crrecall(rows: &mut Rows, blk: &Blk, n: u64, with: &[u64]) {
    rows.row("np-classes-crrecall-nil", &blk.key());
    for r in 0..n {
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
    crrecall(rows, blk, n_recs, &(0..n_recs).collect::<Vec<_>>());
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
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    crrecall(&mut rows, &blk, 2, &[0, 1]);
    rows.accept(&m);
    // Rejected: the recursors are walked without the start.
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
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    crrecall(&mut rows, &blk, 2, &[0, 1]);
    rows.accept(&m);
    // Rejected: recursor 1's class is not read.
    let (mut rows, slots) = with_nat();
    let blk = Blk::new(&mut rows, &slots[..1], 0);
    crrecall(&mut rows, &blk, 2, &[0]);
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

/// Add the rows deriving `NpMemScan(K, t, |codes|)` over the class table `codes`; return the
/// count.
pub(super) fn memscan(rows: &mut Rows, blk: &Blk, ind: u64, codes: &[u64], t: u64) -> u64 {
    let mut fields = blk.key();
    fields.push(("t", t));
    rows.row("np-classes-memscan-nil", &fields);
    let mut hits = 0;
    for (c, &code) in codes.iter().enumerate() {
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

/// Add the rows deriving `NpMemScanAll(K, k)` (`blk`'s header has `nCls = |codes|`), each
/// member's count derived.
pub(super) fn memscanall(rows: &mut Rows, blk: &Blk, ind: u64, codes: &[u64]) {
    rows.row("np-classes-memscanall-nil", &blk.key());
    for t in 0..blk.hdr[4] {
        memscan(rows, blk, ind, codes, t);
        let mut fields = blk.with_hdr(rows);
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
    // Rejected: the count starts nowhere.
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
    // Rejected: member 1's class skipped.
    let (mut rows, slots) = with_nat();
    let blk = scan_block(&mut rows, slots[0], 2, &[1, 0, 2], 1);
    memscan(&mut rows, &blk, slots[0], &[1, 0, 2], 1);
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
    // Rejected: the members are walked without the start.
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
