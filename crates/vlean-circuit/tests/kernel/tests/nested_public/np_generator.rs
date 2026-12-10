//! Controls of the `generator` rules (`docs/nested-public/generator.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror (`vlean_conleche::generator`).
use vlean_circuit::air::Bus;
use vlean_conleche::classes::{ClassKey, ClassRead, ClassSlot};
use vlean_conleche::generator as cg;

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

/// Add the rows deriving `NpIhScan(K, s, i, l, …)` for every `l ≤ |ihs|`, stating each IH of slot
/// `s` by hand; return the final `(hits, t)`.
fn ihscan(rows: &mut Rows, blk: &Blk, slot: u64, ihs: &[(u64, u64)], i: u64) -> (u64, u64) {
    rows.row(
        "np-generator-ihscan-nil",
        &blk.with(&[("s", slot), ("i", i)]),
    );
    let (mut hits, mut t) = (0, 0);
    for (l, &(field, cls)) in ihs.iter().enumerate() {
        let l = l as u64;
        blk.assume(rows, Bus::NpIh, &[slot, l, field, cls]);
        let fields = blk.with(&[
            ("s", slot),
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

/// An IH list with fields 0, 2, 2 at classes 1, 0, 1.
const IHS: [(u64, u64); 3] = [(0, 1), (2, 0), (2, 1)];

#[test]
fn ihscan_nil() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    assert_eq!(ihscan(&mut rows, &blk, 3, &IHS, 0), (1, 1));
    rows.accept(&m);
    // Rejected: the first IH read after a hit.
    rows.set("np-generator-ihscan-hit", 0, "hits", 1);
    rows.reject(
        &m,
        &format!("{MISSING}NpIhScan"),
        Expect::Bus(Bus::NpIhScan),
        "a hit before the first IH",
    );
}

#[test]
fn ihscan_hit() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    assert_eq!(ihscan(&mut rows, &blk, 3, &IHS, 2), (2, 1));
    rows.accept(&m);
    // Rejected: a hit at an IH of another field.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    ihscan(&mut rows, &blk, 3, &IHS[..1], 2);
    blk.assume(&mut rows, Bus::NpIh, &[3, 1, 1, 0]);
    let fields = blk.with(&[
        ("s", 3),
        ("i", 2),
        ("l", 1),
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
    assert_eq!(ihscan(&mut rows, &blk, 3, &IHS, 1), (0, 0));
    rows.accept(&m);
    // Rejected: a miss at an IH of the field.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    rows.row("np-generator-ihscan-nil", &blk.with(&[("s", 3), ("i", 0)]));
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
/// at the last hit's class, which is the class `classFieldsOf` reads on one hit.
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
        let expected = (hits.len() as u64, hits.last().map_or(0, |h| h.1));
        assert_eq!(ihscan(&mut rows, &blk, 1, &ihs, i), expected, "case {case}");
        if case % 4 == 0 {
            rows.accept(&m);
        }
    }
}
