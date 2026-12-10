//! Controls of the `generator` rules (`docs/nested-public/generator.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror (`vlean_conleche::generator`).
use vlean_circuit::air::Bus;
use vlean_conleche::classes::{BlockShape, ClassKey, ClassRead, ClassSlot, MemberShape};
use vlean_conleche::env::ConstantVal;
use vlean_conleche::expr::{self as ce, Expr as Cl};
use vlean_conleche::generator::{self as cg, ClassField};
use vlean_conleche::level::Level as ClLevel;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/generator.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-generator-scan-nil",
    "np-generator-scan-hit",
    "np-generator-scan-miss",
    "np-generator-scan-motive",
    "np-generator-minorslot",
    "np-generator-ihscan-nil",
    "np-generator-ihscan-hit",
    "np-generator-ihscan-miss",
    "np-generator-fields-nil",
    "np-generator-fields-ord",
    "np-generator-fields-rec",
];

const MISSING: &str = "missing structural premise NestedPublic(";

/// A pseudo-random number below `n` (a linear congruential generator).
fn pick(seed: &mut u64, n: u64) -> u64 {
    *seed = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    (*seed >> 33) % n
}

// The block context: certificate slots, the key and the header, stated by hand (family `header`).

/// A row set over a certificate with the slots of `Nat` (its former, constructors and recursor),
/// and those slots.
fn with_nat() -> (Rows, [u64; 4]) {
    let cert = emit(INDUCTIVES, &["Nat"]);
    let slots = ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]
        .map(|name| nested::slot_named(&cert, name) as u64);
    (Rows::from_certificate(cert), slots)
}

/// The header fields in `NpHdr` order.
const HDR: [&str; 16] = [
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

/// Positions in [`HDR`].
const N_P: usize = 2;
const N_SLOTS: usize = 7;

/// A block: its key `(block, first)` and its scalar header.
#[derive(Clone)]
struct Blk {
    block: u64,
    first: u64,
    hdr: [u64; 16],
}

impl Blk {
    /// The block of the member slots `members` at `first = 1`, with `nP = n_p`; the other header
    /// values are set by the caller where a rule reads them.
    fn new(rows: &mut Rows, members: &[u64], n_p: u64) -> Self {
        let lnil = rows.levels(&[]);
        let consts: Vec<u64> = members.iter().map(|&m| rows.cnst(m, lnil)).collect();
        let block = rows.exprs(&consts);
        let sort = rows.param(0);
        let mut hdr = [0; 16];
        hdr[N_P] = n_p;
        hdr[4] = members.len() as u64;
        hdr[13] = sort;
        Self {
            block,
            first: 1,
            hdr,
        }
    }

    fn key(&self) -> Vec<(&'static str, u64)> {
        vec![("block", self.block), ("first", self.first)]
    }

    /// The key and `fields`.
    fn with(&self, fields: &[(&'static str, u64)]) -> Vec<(&'static str, u64)> {
        [self.key(), fields.to_vec()].concat()
    }

    /// The header fields of a row, and the header fact stated by hand.
    fn hdr_fields(&self, rows: &mut Rows) -> Vec<(&'static str, u64)> {
        let mut fact = vec![self.block, self.first];
        fact.extend(self.hdr);
        rows.assume(Bus::NpHdr, &fact);
        HDR.iter().copied().zip(self.hdr).collect()
    }

    /// State a keyed fact `bus(K, values…)` by hand.
    fn assume(&self, rows: &mut Rows, bus: Bus, values: &[u64]) {
        let fact = [&[self.block, self.first][..], values].concat();
        rows.assume(bus, &fact);
    }
}

// The slots of the class reading (`NpSlot`, `NpIh`, family `header`).

/// A slot of `rd.slots`: a motive of class `cls`, or a minor premise of class `cls` and
/// constructor `ctor` with its IHs `(field, class)`.
#[derive(Clone, Debug)]
enum Slot {
    Motive(u64),
    Minor(u64, u64, Vec<(u64, u64)>),
}

impl Slot {
    /// The `NpSlot` fields after `s`: `motive, ind, lvls, ds, cls, ctor, nIhs`; a minor's unused
    /// `ind`, and a motive's unused `ctor`, are the slot `unused`, the arrays empty.
    fn entry(&self, rows: &mut Rows, unused: u64) -> [u64; 7] {
        let (lnil, enil) = (rows.levels(&[]), rows.exprs(&[]));
        match self {
            Slot::Motive(cls) => [1, unused, lnil, enil, *cls, unused, 0],
            Slot::Minor(cls, ctor, ihs) => [0, unused, lnil, enil, *cls, *ctor, ihs.len() as u64],
        }
    }

    /// The row fields of the entry, with the slot's class and constructor as `cls`, `sctor`.
    fn fields(&self, rows: &mut Rows, unused: u64) -> Vec<(&'static str, u64)> {
        let [_, ind, lvls, ds, cls, ctor, n_ihs] = self.entry(rows, unused);
        vec![
            ("ind", ind),
            ("lvls", lvls),
            ("ds", ds),
            ("n_ihs", n_ihs),
            ("cls", cls),
            ("sctor", ctor),
        ]
    }

    /// State `NpSlot(K, s, …)` by hand.
    fn assume(&self, rows: &mut Rows, blk: &Blk, s: u64, unused: u64) {
        let entry = self.entry(rows, unused);
        blk.assume(rows, Bus::NpSlot, &[&[s][..], &entry].concat());
    }

    /// The con-leche slot; motive keys are not read by the generator's scans.
    fn conleche(&self) -> ClassSlot {
        match self {
            Slot::Motive(_) => ClassSlot::Motive(ClassKey::default()),
            Slot::Minor(cls, ctor, ihs) => ClassSlot::Minor(*cls, *ctor, ihs.clone()),
        }
    }
}

// classMinorSlot: the scan and the exactly-one rule.

/// Add the rows deriving `NpMinorScan(K, cls, ctor, s, …)` for every `s ≤ |slots|`, stating each
/// slot by hand; return the final `(hits, at)`.
fn scan(
    rows: &mut Rows,
    blk: &Blk,
    slots: &[Slot],
    cls: u64,
    ctor: u64,
    unused: u64,
) -> (u64, u64) {
    let base = [("c", cls), ("ctor", ctor)];
    rows.row("np-generator-scan-nil", &blk.with(&base));
    let (mut hits, mut at) = (0, 0);
    for (s, slot) in slots.iter().enumerate() {
        let s = s as u64;
        slot.assume(rows, blk, s, unused);
        let mut fields = blk.with(&base);
        fields.extend([("s", s), ("hits", hits), ("at", at)]);
        let mut entry = slot.fields(rows, unused);
        let rule = match slot {
            Slot::Minor(c2, k2, _) if *c2 == cls && *k2 == ctor => {
                entry.truncate(4);
                (hits, at) = (hits + 1, s);
                "np-generator-scan-hit"
            }
            Slot::Minor(..) => "np-generator-scan-miss",
            Slot::Motive(_) => "np-generator-scan-motive",
        };
        fields.extend(entry);
        rows.row(rule, &fields);
    }
    (hits, at)
}

/// A block over `Nat`'s slots with the slots `slots` (`nSlots` in the header).
fn slots_block(rows: &mut Rows, nat: u64, slots: &[Slot]) -> Blk {
    let mut blk = Blk::new(rows, &[nat], 0);
    blk.hdr[N_SLOTS] = slots.len() as u64;
    blk
}

/// `Nat.rec`'s slots: the motive, then the minor premises of `zero` and `succ` (one IH, field 0).
fn nat_slots(s: &[u64; 4]) -> Vec<Slot> {
    vec![
        Slot::Motive(0),
        Slot::Minor(0, s[1], vec![]),
        Slot::Minor(0, s[2], vec![(0, 0)]),
    ]
}

#[test]
fn scan_nil() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(scan(&mut rows, &blk, &slots, 0, s[2], s[0]), (1, 2));
    rows.accept(&m);
    // Rejected: the first slot read after a hit the empty prefix does not have.
    rows.set("np-generator-scan-motive", 0, "hits", 1);
    rows.reject(
        &m,
        &format!("{MISSING}NpMinorScan"),
        Expect::Bus(Bus::NpMinorScan),
        "a hit before the first slot",
    );
}

#[test]
fn scan_hit() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(scan(&mut rows, &blk, &slots, 0, s[1], s[0]), (1, 1));
    rows.accept(&m);
    // Rejected: a hit at `succ`'s slot for `zero`.
    let (mut rows, s) = with_nat();
    let blk = slots_block(&mut rows, s[0], &slots);
    scan(&mut rows, &blk, &slots[..2], 0, s[1], s[0]);
    slots[2].assume(&mut rows, &blk, 2, s[0]);
    let fields = blk.with(&[
        ("c", 0),
        ("ctor", s[1]),
        ("s", 2),
        ("hits", 1),
        ("at", 1),
        ("ind", s[0]),
        ("lvls", rows.levels(&[])),
        ("ds", rows.exprs(&[])),
        ("n_ihs", 1),
    ]);
    rows.row("np-generator-scan-hit", &fields);
    rows.reject(
        &m,
        &format!("{MISSING}NpSlot"),
        Expect::Bus(Bus::NpSlot),
        "a hit at another constructor",
    );
}

#[test]
fn scan_miss() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(scan(&mut rows, &blk, &slots, 0, s[2], s[0]), (1, 2));
    rows.accept(&m);
    // Rejected: a miss at the matching minor premise (`succ`, class 0).
    let (mut rows, s) = with_nat();
    let blk = slots_block(&mut rows, s[0], &slots);
    scan(&mut rows, &blk, &slots[..2], 0, s[2], s[0]);
    slots[2].assume(&mut rows, &blk, 2, s[0]);
    let mut fields = blk.with(&[("c", 0), ("ctor", s[2]), ("s", 2), ("hits", 0), ("at", 0)]);
    fields.extend(slots[2].fields(&mut rows, s[0]));
    rows.row("np-generator-scan-miss", &fields);
    rows.reject(
        &m,
        "at a matching minor premise",
        Expect::Air(air_of(&m, "np-generator-scan-miss")),
        "a miss at the hit",
    );
}

#[test]
fn scan_motive() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    scan(&mut rows, &blk, &slots, 0, s[1], s[0]);
    rows.accept(&m);
    // Rejected: a motive row at the minor premise of `zero` skips the hit.
    let (mut rows, s) = with_nat();
    let blk = slots_block(&mut rows, s[0], &slots);
    scan(&mut rows, &blk, &slots[..1], 0, s[1], s[0]);
    slots[1].assume(&mut rows, &blk, 1, s[0]);
    let mut fields = blk.with(&[("c", 0), ("ctor", s[1]), ("s", 1), ("hits", 0), ("at", 0)]);
    fields.extend(slots[1].fields(&mut rows, s[0]));
    rows.row("np-generator-scan-motive", &fields);
    rows.reject(
        &m,
        &format!("{MISSING}NpSlot"),
        Expect::Bus(Bus::NpSlot),
        "a motive row at a minor premise",
    );
}

/// Add the rows deriving `NpMinorSlot(K, cls, ctor, s)` over `slots`: the scan, and the
/// `minorslot` row at the scan's last hit; return `(hits, at)`.
fn minorslot(
    rows: &mut Rows,
    blk: &Blk,
    slots: &[Slot],
    cls: u64,
    ctor: u64,
    unused: u64,
) -> (u64, u64) {
    let (hits, at) = scan(rows, blk, slots, cls, ctor, unused);
    let mut fields = blk.with(&[("c", cls), ("ctor", ctor), ("s", at)]);
    fields.extend(blk.hdr_fields(rows));
    rows.row("np-generator-minorslot", &fields);
    (hits, at)
}

#[test]
fn minorslot_exactly_one() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(minorslot(&mut rows, &blk, &slots, 0, s[2], s[0]), (1, 2));
    rows.accept(&m);
    // Rejected: two minor premises for `succ` (`[x]` fails on two hits).
    let (mut rows, s) = with_nat();
    let mut slots = nat_slots(&s);
    slots.push(Slot::Minor(0, s[2], vec![]));
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(minorslot(&mut rows, &blk, &slots, 0, s[2], s[0]), (2, 3));
    rows.reject(
        &m,
        &format!("{MISSING}NpMinorScan"),
        Expect::Bus(Bus::NpMinorScan),
        "two minor premises",
    );
}

/// On 40 generated slot lists, `NpMinorSlot(K, c, C, s)` is derivable exactly when con-leche's
/// `classMinorSlot` returns `ok (s, ihs)`: the scan counts one hit at `s`; otherwise it counts
/// none or several, and the `minorslot` row is refused.
#[test]
fn minorslot_agrees_with_conleche() {
    let m = Mutations::new();
    let mut seed = 7;
    let (mut ok, mut failed) = (0, 0);
    for case in 0..40 {
        let (mut rows, s) = with_nat();
        let ctors = [s[1], s[2], s[3]];
        let n = 1 + pick(&mut seed, 5);
        let slots: Vec<Slot> = (0..n)
            .map(|_| match pick(&mut seed, 3) {
                0 => Slot::Motive(pick(&mut seed, 2)),
                _ => Slot::Minor(
                    pick(&mut seed, 2),
                    ctors[pick(&mut seed, 3) as usize],
                    vec![],
                ),
            })
            .collect();
        let (cls, ctor) = (pick(&mut seed, 2), ctors[pick(&mut seed, 2) as usize]);
        let rd = ClassRead {
            slots: slots.iter().map(Slot::conleche).collect(),
            rec_cls: vec![],
        };
        let expected = cg::class_minor_slot(&rd, cls, ctor);
        let blk = slots_block(&mut rows, s[0], &slots);
        let (hits, at) = minorslot(&mut rows, &blk, &slots, cls, ctor, s[0]);
        match expected {
            Ok((slot, _)) => {
                assert_eq!((hits, at), (1, slot), "case {case}");
                rows.accept(&m);
                ok += 1;
            }
            Err(_) => {
                assert_ne!(hits, 1, "case {case}");
                if failed < 4 {
                    rows.reject(
                        &m,
                        &format!("{MISSING}NpMinorScan"),
                        Expect::Bus(Bus::NpMinorScan),
                        &format!("case {case}"),
                    );
                }
                failed += 1;
            }
        }
    }
    assert!(ok >= 8 && failed >= 8, "{ok} ok, {failed} failed");
}

// classFieldsOf's IH filter.

/// Add the `ihscan-nil` row of the minor slot `slot` at `s` (stated by hand) for field `i`.
fn ihscan_start(rows: &mut Rows, blk: &Blk, s: u64, slot: &Slot, i: u64, unused: u64) {
    slot.assume(rows, blk, s, unused);
    let mut fields = blk.with(&[("s", s), ("i", i)]);
    fields.extend(slot.fields(rows, unused));
    rows.row("np-generator-ihscan-nil", &fields);
}

/// Add the rows deriving `NpIhScan(K, s, i, l, …)` for every `l ≤ |ihs|`, from the end, stating
/// the minor slot `slot` and its IHs by hand; return `(hits, t)` at `l = 0`.
fn ihscan(rows: &mut Rows, blk: &Blk, s: u64, slot: &Slot, i: u64, unused: u64) -> (u64, u64) {
    let Slot::Minor(_, _, ihs) = slot else {
        unreachable!("IHs of a motive")
    };
    ihscan_start(rows, blk, s, slot, i, unused);
    let (mut hits, mut t) = (0, 0);
    for (l, &(field, cls)) in ihs.iter().enumerate().rev() {
        let l = l as u64;
        blk.assume(rows, Bus::NpIh, &[s, l, field, cls]);
        let fields = blk.with(&[
            ("s", s),
            ("i", i),
            ("l", l),
            ("hits", hits),
            ("t", t),
            ("field", field),
            ("cls", cls),
        ]);
        let rule = if field == i {
            (hits, t) = (hits + 1, cls);
            "np-generator-ihscan-hit"
        } else {
            "np-generator-ihscan-miss"
        };
        rows.row(rule, &fields);
    }
    (hits, t)
}

/// A minor premise of class 0 whose IHs have fields 0, 2, 2 at classes 1, 0, 1.
fn ihs_slot(ctor: u64) -> Slot {
    Slot::Minor(0, ctor, vec![(0, 1), (2, 0), (2, 1)])
}

#[test]
fn ihscan_nil() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    assert_eq!(ihscan(&mut rows, &blk, 3, &ihs_slot(s[2]), 0, s[0]), (1, 1));
    rows.accept(&m);
    // Rejected: the last IH read after a hit past the end.
    rows.set("np-generator-ihscan-miss", 0, "hits", 1);
    rows.reject(
        &m,
        &format!("{MISSING}NpIhScan"),
        Expect::Bus(Bus::NpIhScan),
        "a hit past the end",
    );
}

#[test]
fn ihscan_hit() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    assert_eq!(ihscan(&mut rows, &blk, 3, &ihs_slot(s[2]), 2, s[0]), (2, 0));
    rows.accept(&m);
    // Rejected: a hit at an IH of another field.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![(1, 0)]);
    ihscan_start(&mut rows, &blk, 3, &slot, 2, s[0]);
    blk.assume(&mut rows, Bus::NpIh, &[3, 0, 1, 0]);
    let fields = blk.with(&[
        ("s", 3),
        ("i", 2),
        ("l", 0),
        ("hits", 0),
        ("t", 0),
        ("field", 1),
        ("cls", 0),
    ]);
    rows.row("np-generator-ihscan-hit", &fields);
    rows.reject(
        &m,
        "ihscan-hit at another field",
        Expect::Air(air_of(&m, "np-generator-ihscan-hit")),
        "a hit at another field",
    );
}

#[test]
fn ihscan_miss() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    assert_eq!(ihscan(&mut rows, &blk, 3, &ihs_slot(s[2]), 1, s[0]), (0, 0));
    rows.accept(&m);
    // Rejected: a miss at an IH of the field.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![(0, 1)]);
    ihscan_start(&mut rows, &blk, 3, &slot, 0, s[0]);
    blk.assume(&mut rows, Bus::NpIh, &[3, 0, 0, 1]);
    let fields = blk.with(&[
        ("s", 3),
        ("i", 0),
        ("l", 0),
        ("hits", 0),
        ("t", 0),
        ("field", 0),
        ("cls", 1),
    ]);
    rows.row("np-generator-ihscan-miss", &fields);
    rows.reject(
        &m,
        "ihscan-miss at the field",
        Expect::Air(air_of(&m, "np-generator-ihscan-miss")),
        "a miss at the field",
    );
}

/// On 40 generated IH lists, the scan counts `ihs.filter (·.1 == i)` (`GenRec.lean:243`) and ends
/// at the first kept IH's class, the class `classFieldsOf` reads at `[(_, t)]`.
#[test]
fn ihscan_agrees_with_the_filter() {
    let m = Mutations::new();
    let mut seed = 11;
    for case in 0..40 {
        let (mut rows, s) = with_nat();
        let blk = Blk::new(&mut rows, &[s[0]], 0);
        let ihs: Vec<(u64, u64)> = (0..pick(&mut seed, 5))
            .map(|_| (pick(&mut seed, 3), pick(&mut seed, 3)))
            .collect();
        let i = pick(&mut seed, 3);
        let hits: Vec<_> = ihs.iter().filter(|h| h.0 == i).collect();
        let expected = (hits.len() as u64, hits.first().map_or(0, |h| h.1));
        let slot = Slot::Minor(0, s[2], ihs);
        assert_eq!(
            ihscan(&mut rows, &blk, 1, &slot, i, s[0]),
            expected,
            "case {case}"
        );
        if case % 4 == 0 {
            rows.accept(&m);
        }
    }
}

// Storing con-leche terms.

/// Store a con-leche level.
fn level(rows: &mut Rows, l: &ClLevel) -> u64 {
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
fn levels(rows: &mut Rows, us: &[ClLevel]) -> u64 {
    let ids: Vec<u64> = us.iter().map(|u| level(rows, u)).collect();
    rows.levels(&ids)
}

/// Store a con-leche term; constant names are slot ids.
fn store(rows: &mut Rows, e: &Cl) -> u64 {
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
fn store_all(rows: &mut Rows, es: &[Cl]) -> (u64, Vec<u64>) {
    let ids: Vec<u64> = es.iter().map(|e| store(rows, e)).collect();
    (rows.exprs(&ids), ids)
}

/// Add the `get-last`/`get-prev` rows deriving `Get(entries, i)` and return the array.
fn get(rows: &mut Rows, entries: &[u64], i: usize) -> u64 {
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

/// Assume `NpPiAll(e) = (ds, res)` (family `tele`); return the row fields `pds`, `pres` and the
/// count.
fn pi_all(rows: &mut Rows, e: &Cl) -> (Vec<(&'static str, u64)>, u64) {
    let (ds, res) = ce::pi_binders(e);
    let id = store(rows, e);
    let (pds, _) = store_all(rows, &ds);
    let res_id = store(rows, &res);
    rows.assume(Bus::NpPiAll, &[id, ds.len() as u64, pds, res_id]);
    (vec![("pds", pds), ("pres", res_id)], ds.len() as u64)
}

// classFieldsOf.

/// The block shape of the members `members` (names only), as `classFieldsOf` reads it.
fn shape(members: &[u64]) -> BlockShape {
    BlockShape {
        members: members
            .iter()
            .map(|&name| MemberShape {
                cv_t: ConstantVal {
                    name,
                    ..ConstantVal::default()
                },
                ..MemberShape::default()
            })
            .collect(),
        recs: vec![],
        n_p: 0,
        elim: 0,
        res_sort: ClLevel::Zero,
        large: false,
        is_prop: false,
    }
}

/// A kind as `NpKind` codes it: `(code, t, tele)`.
fn kind_code(k: &ClassField) -> (u64, u64, u64) {
    match k {
        ClassField::Ordinary => (0, 0, 0),
        ClassField::Recursive(t, tele) => (1, *t, *tele),
    }
}

/// Add the rows deriving `NpFieldsOf(K, cls, j, s, fvs, 0)` over the opened fields `fvs` of the
/// block of `members`, stating the minor slot `slot` at `s`, `NpOcc`, `NpPiAll` and the kinds by
/// hand. Returns the kinds, or `None` where no rule applies at some field (`classFieldsOf`
/// throws); with `force`, that field then gets the row of the rule its occurrence bit selects
/// (read at a wrong IH count).
#[allow(clippy::too_many_arguments)]
fn fields_of(
    rows: &mut Rows,
    blk: &Blk,
    members: &[u64],
    (cls, j, s): (u64, u64, u64),
    slot: &Slot,
    fvs: &[Cl],
    unused: u64,
    force: bool,
) -> Option<Vec<ClassField>> {
    let (arr, ids) = store_all(rows, fvs);
    let key = blk.with(&[("c", cls), ("j", j), ("s", s), ("fvs", arr)]);
    let n = fvs.len() as u64;
    rows.row("np-generator-fields-nil", &[&key[..], &[("i", n)]].concat());
    let mut kinds = Vec::new();
    for i in (0..fvs.len()).rev() {
        let Cl::FVar(fidx, w) = &fvs[i] else {
            unreachable!("opened fields are variables")
        };
        let w_id = store(rows, w);
        let occ = ce::nest_occ(members, 0, 0, w);
        rows.assume(Bus::NpOcc, &[w_id, blk.block, 0, 0, occ as u64]);
        let (hits, t) = ihscan(rows, blk, s, slot, i as u64, unused);
        let kind = match (occ, hits) {
            (false, 0) => ClassField::Ordinary,
            (true, 1) => ClassField::Recursive(t, ce::pi_binders(w).0.len() as u64),
            _ if force => {
                if occ {
                    ClassField::Recursive(t, ce::pi_binders(w).0.len() as u64)
                } else {
                    ClassField::Ordinary
                }
            }
            _ => return None,
        };
        get(rows, &ids, i);
        let mut fields = [
            &key[..],
            &[("i", i as u64), ("f", ids[i]), ("fidx", *fidx), ("w", w_id)],
        ]
        .concat();
        let (code, t, tele) = kind_code(&kind);
        blk.assume(rows, Bus::NpKind, &[cls, j, i as u64, code, t, tele]);
        let rule = if code == 0 {
            fields.extend([("kt", 0), ("ktele", 0)]);
            "np-generator-fields-ord"
        } else {
            fields.extend([("t", t), ("tele", tele)]);
            fields.extend(pi_all(rows, w).0);
            "np-generator-fields-rec"
        };
        rows.row(rule, &fields);
        if !matches!((occ, hits), (false, 0) | (true, 1)) {
            return None;
        }
        kinds.push(kind);
    }
    kinds.reverse();
    Some(kinds)
}

/// The variable `fvar d : ty`.
fn fv(d: u64, ty: Cl) -> Cl {
    ce::fvar(d, ty)
}

#[test]
fn fields_nil() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[1], vec![]);
    let got = fields_of(&mut rows, &blk, &[s[0]], (0, 0, 1), &slot, &[], s[0], false);
    assert_eq!(got, Some(vec![]));
    rows.accept(&m);
    // Rejected: the end of the fields claimed before the last field.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let (arr, _) = store_all(&mut rows, &[fv(0, ce::sort0())]);
    let fields = blk.with(&[("c", 0), ("j", 0), ("s", 1), ("fvs", arr), ("i", 0)]);
    rows.row("np-generator-fields-nil", &fields);
    rows.reject(
        &m,
        "before the end of the fields",
        Expect::Bus(Bus::Range12),
        "nil before the end",
    );
}

#[test]
fn fields_ord() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![(1, 0)]);
    let nat = ce::cnst(s[0], vec![]);
    let fvs = [fv(0, ce::sort0()), fv(1, nat)];
    let got = fields_of(
        &mut rows,
        &blk,
        &[s[0]],
        (0, 1, 2),
        &slot,
        &fvs,
        s[0],
        false,
    );
    assert_eq!(
        got,
        Some(vec![ClassField::Ordinary, ClassField::Recursive(0, 0)])
    );
    rows.accept(&m);
    // Rejected: an ordinary field with an IH (`| _, _ => throw`).
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![(0, 0)]);
    let fvs = [fv(0, ce::sort0())];
    let got = fields_of(&mut rows, &blk, &[s[0]], (0, 1, 2), &slot, &fvs, s[0], true);
    assert_eq!(got, None);
    rows.reject(
        &m,
        &format!("{MISSING}NpIhScan"),
        Expect::Bus(Bus::NpIhScan),
        "an ordinary field with an IH",
    );
}

#[test]
fn fields_rec() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![(0, 1)]);
    let nat = ce::cnst(s[0], vec![]);
    let fvs = [fv(3, ce::pi(ce::sort0(), nat))];
    let got = fields_of(
        &mut rows,
        &blk,
        &[s[0]],
        (0, 1, 2),
        &slot,
        &fvs,
        s[0],
        false,
    );
    assert_eq!(got, Some(vec![ClassField::Recursive(1, 1)]));
    rows.accept(&m);
    // Rejected: a recursive field without an IH.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![]);
    let fvs = [fv(3, ce::cnst(s[0], vec![]))];
    let got = fields_of(&mut rows, &blk, &[s[0]], (0, 1, 2), &slot, &fvs, s[0], true);
    assert_eq!(got, None);
    rows.reject(
        &m,
        &format!("{MISSING}NpIhScan"),
        Expect::Bus(Bus::NpIhScan),
        "a recursive field without an IH",
    );
}

/// On 40 generated field lists (ordinary, recursive, reflexive and negative field types) and IH
/// lists, `NpFieldsOf(K, c, j, s, fvs, 0)` is derived exactly when con-leche's `classFieldsOf`
/// returns `ok kinds`, with those kinds; where it throws, the row the field's occurrence bit
/// selects is refused.
#[test]
fn fields_agree_with_conleche() {
    let m = Mutations::new();
    let mut seed = 23;
    let (mut ok, mut failed) = (0, 0);
    for case in 0..40 {
        let (mut rows, s) = with_nat();
        let blk = Blk::new(&mut rows, &[s[0]], 0);
        let nat = ce::cnst(s[0], vec![]);
        let other = ce::cnst(s[3], vec![]);
        let n = pick(&mut seed, 4);
        let mut ihs = Vec::new();
        let fvs: Vec<Cl> = (0..n)
            .map(|i| {
                let ty = match pick(&mut seed, 5) {
                    0 => ce::sort0(),
                    1 => nat.clone(),
                    2 => ce::pi(ce::sort0(), nat.clone()),
                    3 => other.clone(),
                    _ => ce::pi(nat.clone(), ce::sort0()),
                };
                let recursive = ce::nest_occ(&[s[0]], 0, 0, &ty);
                let count = match (recursive, pick(&mut seed, 6)) {
                    (_, 0) => 2,
                    (r, 1) => 1 - r as u64,
                    (r, _) => r as u64,
                };
                for _ in 0..count {
                    ihs.push((i, pick(&mut seed, 2)));
                }
                fv(2 + i, ty)
            })
            .collect();
        let slot = Slot::Minor(0, s[2], ihs.clone());
        let expected = cg::class_fields_of(&shape(&[s[0]]), s[2], &ihs, 0, &fvs).ok();
        let got = fields_of(&mut rows, &blk, &[s[0]], (0, 1, 2), &slot, &fvs, s[0], true);
        assert_eq!(got, expected, "case {case}");
        if got.is_some() {
            rows.accept(&m);
            ok += 1;
        } else {
            rows.reject(
                &m,
                &format!("{MISSING}NpIhScan"),
                Expect::Bus(Bus::NpIhScan),
                &format!("case {case}"),
            );
            failed += 1;
        }
    }
    assert!(ok >= 8 && failed >= 8, "{ok} ok, {failed} failed");
}
