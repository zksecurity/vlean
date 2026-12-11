//! Controls of the `generator` rules (`docs/nested-public/generator.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, and a comparison of each relation with
//! its `vlean-conleche` mirror (`vlean_conleche::generator`).
use vlean_circuit::air::Bus;
use vlean_conleche::classes::{BlockShape, ClassKey, ClassRead, ClassSlot, MemberShape};
use vlean_conleche::env::ConstantVal;
use vlean_conleche::expr::{self as ce, Expr as Cl};
use vlean_conleche::generator::{self as cg, ClassField};
use vlean_conleche::level::{self as cl_level, Level as ClLevel};
use vlean_conleche::positivity::NestCtorNf;
use vlean_conleche::{Name, ANONYMOUS};

use std::collections::HashMap;

use super::harness::{air_of, Rows};
use super::*;
use vlean_conleche::classes::TargetMajor;
use vlean_conleche::generator::{ClassCtor, ClassGen};

/// The rules of `docs/nested-public/generator.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-generator-scan-nil",
    "np-generator-scan-hit",
    "np-generator-scan-miss-cls",
    "np-generator-scan-miss-ctor",
    "np-generator-scan-motive",
    "np-generator-minorslot",
    "np-generator-ihscan-nil",
    "np-generator-ihscan-hit",
    "np-generator-ihscan-miss",
    "np-generator-fields-nil",
    "np-generator-fields-ord",
    "np-generator-fields-rec",
    "np-generator-formerty-member",
    "np-generator-formerty-outside",
    "np-generator-ctor-member",
    "np-generator-ctor-outside",
    "np-generator-ctorgenall-nil",
    "np-generator-ctorgenall-cons",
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
const N_CLS: usize = 8;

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
            Slot::Minor(c2, ..) if *c2 != cls => "np-generator-scan-miss-cls",
            Slot::Minor(..) => {
                entry.remove(4);
                "np-generator-scan-miss-ctor"
            }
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

/// A miss row of `rule` at slot 2 (`succ`'s minor premise, class 0), scanning for `(cls, ctor)`.
fn scan_miss_row(rule: &str, cls: u64, ctor: impl Fn(&[u64; 4]) -> u64) -> Rows {
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    let (hits, at) = scan(&mut rows, &blk, &slots[..2], cls, ctor(&s), s[0]);
    slots[2].assume(&mut rows, &blk, 2, s[0]);
    let fields = [
        ("c", cls),
        ("ctor", ctor(&s)),
        ("s", 2),
        ("hits", hits),
        ("at", at),
    ];
    let mut fields = blk.with(&fields);
    fields.extend(slots[2].fields(&mut rows, s[0]));
    if rule == "np-generator-scan-miss-ctor" {
        fields.retain(|(name, _)| *name != "cls");
    }
    rows.row(rule, &fields);
    rows
}

#[test]
fn scan_miss_cls() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(scan(&mut rows, &blk, &slots, 1, s[2], s[0]), (0, 0));
    rows.accept(&m);
    // Rejected: a class miss at a minor premise of the class.
    let rows = scan_miss_row("np-generator-scan-miss-cls", 0, |s| s[1]);
    rows.reject(
        &m,
        "scan-miss-cls at the class",
        Expect::Air(air_of(&m, "np-generator-scan-miss-cls")),
        "a class miss at the class",
    );
}

#[test]
fn scan_miss_ctor() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    let slots = nat_slots(&s);
    let blk = slots_block(&mut rows, s[0], &slots);
    assert_eq!(scan(&mut rows, &blk, &slots, 0, s[2], s[0]), (1, 2));
    rows.accept(&m);
    // Rejected: a constructor miss at the matching minor premise (`succ`, class 0).
    let rows = scan_miss_row("np-generator-scan-miss-ctor", 0, |s| s[2]);
    rows.reject(
        &m,
        "scan-miss-ctor at the constructor",
        Expect::Air(air_of(&m, "np-generator-scan-miss-ctor")),
        "a constructor miss at the hit",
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
        Cl::Lit(ce::Literal::NatVal(n)) => match n.limbs() {
            [] => rows.nat(0),
            [v] => rows.nat(*v),
            _ => unreachable!("a small literal"),
        },
        Cl::Lit(_) => unreachable!("no string literal is generated"),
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

// The con-leche corpus: generator inputs of real blocks.

/// An s-expression of the con-leche corpus: an atom, a `( … )` form or a `[ … ]` list.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Sx {
    A(String),
    F(Vec<Sx>),
    L(Vec<Sx>),
}

fn parse(text: &str) -> Sx {
    fn go(toks: &[&str], i: &mut usize) -> Sx {
        let t = toks[*i];
        *i += 1;
        match t {
            "(" | "[" => {
                let close = if t == "(" { ")" } else { "]" };
                let mut out = Vec::new();
                while toks[*i] != close {
                    out.push(go(toks, i));
                }
                *i += 1;
                if t == "(" {
                    Sx::F(out)
                } else {
                    Sx::L(out)
                }
            }
            _ => Sx::A(t.to_string()),
        }
    }
    let spaced = text
        .replace('(', " ( ")
        .replace(')', " ) ")
        .replace('[', " [ ")
        .replace(']', " ] ");
    let toks: Vec<&str> = spaced.split_whitespace().collect();
    go(&toks, &mut 0)
}

/// Decoding of the corpus (`crates/vlean-conleche/tests/differential.rs`), with `(ref id)`
/// resolved against its definitions.
struct Dec<'a> {
    defs: &'a HashMap<String, Sx>,
}

impl Dec<'_> {
    fn r<'b>(&'b self, s: &'b Sx) -> &'b Sx {
        match s {
            Sx::F(v) if v.len() == 2 && v[0] == Sx::A("ref".into()) => {
                let Sx::A(id) = &v[1] else {
                    panic!("ref {s:?}")
                };
                &self.defs[id]
            }
            _ => s,
        }
    }

    fn form<'b>(&'b self, s: &'b Sx, tag: &str) -> &'b [Sx] {
        match self.r(s) {
            Sx::F(v) if v[0] == Sx::A(tag.into()) => &v[1..],
            other => panic!("expected ({tag} …), got {other:?}"),
        }
    }

    fn atom<'b>(&'b self, s: &'b Sx) -> &'b str {
        match self.r(s) {
            Sx::A(x) => x,
            other => panic!("expected an atom, got {other:?}"),
        }
    }

    fn nat(&self, s: &Sx) -> u64 {
        self.atom(s).parse().unwrap()
    }

    fn name(&self, s: &Sx) -> Name {
        match self.atom(s) {
            "anon" => ANONYMOUS,
            x => x.parse().unwrap(),
        }
    }

    fn list<T>(&self, s: &Sx, g: impl Fn(&Self, &Sx) -> T) -> Vec<T> {
        match self.r(s) {
            Sx::L(v) => v.iter().map(|x| g(self, x)).collect(),
            other => panic!("expected a list, got {other:?}"),
        }
    }

    fn level(&self, s: &Sx) -> ClLevel {
        match self.r(s) {
            Sx::A(x) if x == "z" => ClLevel::Zero,
            Sx::F(v) => match (self.atom(&v[0]), &v[1..]) {
                ("s", [x]) => cl_level::succ(self.level(x)),
                ("p", [x]) => ClLevel::Param(self.name(x)),
                ("max", [x, y]) => cl_level::max(self.level(x), self.level(y)),
                ("imax", [x, y]) => cl_level::imax(self.level(x), self.level(y)),
                _ => panic!("level {s:?}"),
            },
            _ => panic!("level {s:?}"),
        }
    }

    fn levels(&self, s: &Sx) -> Vec<ClLevel> {
        self.list(s, |d, x| d.level(x))
    }

    fn expr(&self, s: &Sx) -> Cl {
        let Sx::F(v) = self.r(s) else {
            panic!("expr {s:?}")
        };
        let x = &v[1..];
        match self.atom(&v[0]) {
            "bv" => ce::bvar(self.nat(&x[0])),
            "fv" => ce::fvar(self.nat(&x[0]), self.expr(&x[1])),
            "sort" => ce::sort(self.level(&x[0])),
            "c" => ce::cnst(self.name(&x[0]), self.levels(&x[1])),
            "app" => ce::app(self.expr(&x[0]), self.expr(&x[1])),
            "lam" => ce::lam(self.expr(&x[0]), self.expr(&x[1])),
            "pi" => ce::pi(self.expr(&x[0]), self.expr(&x[1])),
            "proj" => ce::proj(self.name(&x[0]), self.nat(&x[1]), self.expr(&x[2])),
            "nat" => Cl::Lit(ce::Literal::NatVal(ce::NatLit::from_u128(
                self.atom(&x[0]).parse().unwrap(),
            ))),
            tag => panic!("expr {tag}"),
        }
    }

    fn exprs(&self, s: &Sx) -> Vec<Cl> {
        self.list(s, |d, x| d.expr(x))
    }

    fn pair<A, B>(
        &self,
        s: &Sx,
        g: impl Fn(&Self, &Sx) -> A,
        h: impl Fn(&Self, &Sx) -> B,
    ) -> (A, B) {
        let x = self.form(s, "t");
        (g(self, &x[0]), h(self, &x[1]))
    }

    fn cv(&self, s: &Sx) -> ConstantVal {
        let x = self.form(s, "cv");
        ConstantVal {
            name: self.name(&x[0]),
            level_params: self.list(&x[1], |d, y| d.name(y)),
            ty: self.expr(&x[2]),
        }
    }

    fn ckey(&self, s: &Sx) -> ClassKey {
        let x = self.form(s, "ckey");
        ClassKey {
            ind: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
        }
    }

    fn slot(&self, s: &Sx) -> ClassSlot {
        let Sx::F(v) = self.r(s) else {
            panic!("slot {s:?}")
        };
        match self.atom(&v[0]) {
            "motive" => ClassSlot::Motive(self.ckey(&v[1])),
            "minor" => ClassSlot::Minor(
                self.nat(&v[1]),
                self.name(&v[2]),
                self.list(&v[3], |d, y| d.pair(y, |d, z| d.nat(z), |d, z| d.nat(z))),
            ),
            t => panic!("slot {t}"),
        }
    }

    fn major(&self, s: &Sx) -> TargetMajor {
        let x = self.form(s, "major");
        TargetMajor {
            ind: self.name(&x[0]),
            lvls: self.levels(&x[1]),
            ds: self.exprs(&x[2]),
            n_pc: self.nat(&x[3]),
            n_idx: self.nat(&x[4]),
            ctors: self.list(&x[5], |d, y| d.pair(y, |d, z| d.cv(z), |d, z| d.nat(z))),
            member: match self.r(&x[6]) {
                Sx::A(n) if n == "none" => None,
                other => Some(self.nat(&self.form(other, "some")[0])),
            },
            nfs: self.list(&x[7], |d, y| {
                let z = d.form(y, "ctornf");
                NestCtorNf {
                    ctor: d.name(&z[0]),
                    lvls: d.levels(&z[1]),
                    ds: d.exprs(&z[2]),
                    ty: d.expr(&z[3]),
                }
            }),
            pfvs: self.exprs(&x[8]),
        }
    }

    fn field(&self, s: &Sx) -> ClassField {
        match self.r(s) {
            Sx::A(x) if x == "ordinary" => ClassField::Ordinary,
            _ => {
                let x = self.form(s, "recursive");
                ClassField::Recursive(self.nat(&x[0]), self.nat(&x[1]))
            }
        }
    }

    fn cctor(&self, s: &Sx) -> ClassCtor {
        let x = self.form(s, "cctor");
        ClassCtor {
            cv: self.cv(&x[0]),
            n_f: self.nat(&x[1]),
            kinds: self.list(&x[2], |d, y| d.field(y)),
            ty_d: self.expr(&x[3]),
            ty_n: self.expr(&x[4]),
        }
    }

    fn gen(&self, s: &Sx) -> ClassGen {
        let x = self.form(s, "gen");
        ClassGen {
            n_p: self.nat(&x[0]),
            params: self.exprs(&x[1]),
            cls: self.list(&x[2], |d, y| d.major(y)),
            former_tys: self.exprs(&x[3]),
            slots: self.list(&x[4], |d, y| d.slot(y)),
            ctors: self.list(&x[5], |d, y| d.list(y, |d, z| d.cctor(z))),
            elim: self.level(&x[6]),
            pre: self.exprs(&x[7]),
        }
    }
}

/// The generator inputs of the corpus's `prefixBinders` cases: the 14 blocks of
/// `crates/vlean-conleche/tests/lean/Corpus.lean` (Nat-like, with parameters, indexed, mutual,
/// structures, reflexive, nested), as the real con-leche computed them, with `pre` computed by
/// the mirror.
fn corpus_gens() -> Vec<ClassGen> {
    let text = include_str!("../../../../../vlean-conleche/tests/fixtures/corpus.sexp");
    let mut defs = HashMap::new();
    let mut gens = Vec::new();
    for line in text.lines() {
        if line.starts_with("(def ") {
            let Sx::F(v) = parse(line) else { panic!() };
            let Sx::A(id) = &v[1] else { panic!() };
            defs.insert(id.clone(), v[2].clone());
        } else if line.starts_with("(case K74 prefixBinders ") {
            let Sx::F(v) = parse(line) else { panic!() };
            let Sx::F(args) = &v[3] else { panic!() };
            let mut g = Dec { defs: &defs }.gen(&args[1]);
            g.pre = g
                .prefix_binders()
                .expect("the corpus's prefixes are generated");
            gens.push(g);
        }
    }
    assert_eq!(gens.len(), 14);
    gens
}

/// Constant names renamed to certificate slots (the corpus's names are free numbers).
struct Renamer {
    pool: Vec<u64>,
    map: HashMap<Name, u64>,
}

impl Renamer {
    fn name(&mut self, n: Name) -> u64 {
        let next = self.map.len();
        *self
            .map
            .entry(n)
            .or_insert_with(|| *self.pool.get(next).expect("enough certificate slots"))
    }

    fn expr(&mut self, e: &Cl) -> Cl {
        match e {
            Cl::FVar(i, ty) => ce::fvar(*i, self.expr(ty)),
            Cl::Const(n, us) => ce::cnst(self.name(*n), us.clone()),
            Cl::App(f, a) => ce::app(self.expr(f), self.expr(a)),
            Cl::Lam(t, b) => ce::lam(self.expr(t), self.expr(b)),
            Cl::ForallE(t, b) => ce::pi(self.expr(t), self.expr(b)),
            Cl::LetE(t, x, b) => ce::let_e(self.expr(t), self.expr(x), self.expr(b)),
            Cl::Proj(s, i, t) => ce::proj(self.name(*s), *i, self.expr(t)),
            _ => e.clone(),
        }
    }

    fn exprs(&mut self, es: &[Cl]) -> Vec<Cl> {
        es.iter().map(|e| self.expr(e)).collect()
    }

    fn cv(&mut self, cv: &ConstantVal) -> ConstantVal {
        ConstantVal {
            name: self.name(cv.name),
            level_params: cv.level_params.clone(),
            ty: self.expr(&cv.ty),
        }
    }

    fn gen(&mut self, g: &ClassGen) -> ClassGen {
        let cls = g
            .cls
            .iter()
            .map(|m| TargetMajor {
                ind: self.name(m.ind),
                lvls: m.lvls.clone(),
                ds: self.exprs(&m.ds),
                n_pc: m.n_pc,
                n_idx: m.n_idx,
                ctors: m.ctors.iter().map(|(cv, n)| (self.cv(cv), *n)).collect(),
                member: m.member,
                nfs: vec![],
                pfvs: self.exprs(&m.pfvs),
            })
            .collect();
        let slots = g
            .slots
            .iter()
            .map(|s| match s {
                ClassSlot::Motive(k) => ClassSlot::Motive(ClassKey {
                    ind: self.name(k.ind),
                    lvls: k.lvls.clone(),
                    ds: self.exprs(&k.ds),
                }),
                ClassSlot::Minor(c, n, ihs) => ClassSlot::Minor(*c, self.name(*n), ihs.clone()),
            })
            .collect();
        let ctors = g
            .ctors
            .iter()
            .map(|xs| {
                xs.iter()
                    .map(|x| ClassCtor {
                        cv: self.cv(&x.cv),
                        n_f: x.n_f,
                        kinds: x.kinds.clone(),
                        ty_d: self.expr(&x.ty_d),
                        ty_n: self.expr(&x.ty_n),
                    })
                    .collect()
            })
            .collect();
        ClassGen {
            n_p: g.n_p,
            params: self.exprs(&g.params),
            cls,
            former_tys: self.exprs(&g.former_tys),
            slots,
            ctors,
            elim: g.elim.clone(),
            pre: self.exprs(&g.pre),
        }
    }
}

/// A corpus block over certificate slots: the rows, the key and header, the renamed generator
/// input, the member names in member order, and a slot for unused slot fields.
struct Fx {
    rows: Rows,
    blk: Blk,
    g: ClassGen,
    members: Vec<u64>,
    unused: u64,
}

/// The corpus block `g` over the slots of a certificate.
fn fixture(g: &ClassGen) -> Fx {
    let cert = emit(
        INDUCTIVES,
        &[
            "Nat",
            "Bool",
            "Eq",
            "Prod",
            "LeftTree",
            "Chain",
            "And",
            "Exists",
            "Acc",
            "BranchPair",
            "List",
            "Or",
            "VecLike",
        ],
    );
    let pool: Vec<u64> = cert
        .slots
        .rows
        .iter()
        .map(|row| row.id(cert.slots.providers).unwrap())
        .collect();
    let unused = pool[0];
    let mut names = Renamer {
        pool: pool[1..].to_vec(),
        map: HashMap::new(),
    };
    let g = names.gen(g);
    let mut members: Vec<(u64, u64)> = g
        .cls
        .iter()
        .filter_map(|m| m.member.map(|t| (t, m.ind)))
        .collect();
    members.sort();
    let members: Vec<u64> = members.into_iter().map(|(_, ind)| ind).collect();
    let mut rows = Rows::from_certificate(cert);
    let mut blk = Blk::new(&mut rows, &members, g.n_p);
    blk.hdr[N_SLOTS] = g.slots.len() as u64;
    blk.hdr[N_CLS] = g.cls.len() as u64;
    Fx {
        rows,
        blk,
        g,
        members,
        unused,
    }
}

impl Fx {
    /// The slots of the class reading as the tests state them.
    fn slots(&self) -> Vec<Slot> {
        let mut motives = 0;
        self.g
            .slots
            .iter()
            .map(|s| match s {
                ClassSlot::Motive(_) => {
                    motives += 1;
                    Slot::Motive(motives - 1)
                }
                ClassSlot::Minor(c, n, ihs) => Slot::Minor(*c, *n, ihs.clone()),
            })
            .collect()
    }

    /// The class entry's fields `NpCls(K, c, …)`, stated by hand, with `member` coded.
    fn cls(&mut self, c: usize) -> Vec<(&'static str, u64)> {
        let m = self.g.cls[c].clone();
        let lvls = levels(&mut self.rows, &m.lvls);
        let (ds, _) = store_all(&mut self.rows, &m.ds);
        let former_ty = store(&mut self.rows, &self.g.former_tys[c]);
        let member = m.member.map_or(0, |t| t + 1);
        let values = [
            c as u64,
            m.ind,
            lvls,
            ds,
            m.n_pc,
            m.n_idx,
            member,
            m.ctors.len() as u64,
            former_ty,
        ];
        self.blk.assume(&mut self.rows, Bus::NpCls, &values);
        vec![
            ("ind", m.ind),
            ("lvls", lvls),
            ("ds", ds),
            ("n_pc", m.n_pc),
            ("n_idx", m.n_idx),
            ("n_ctors", m.ctors.len() as u64),
            ("former_ty", former_ty),
        ]
    }

    /// Add the rows deriving `NpCtorGen(K, c, j)` (`pubCtorWith` on the datum `tyN` of the
    /// constructor), stating the other families' facts by hand from the mirror. Returns whether
    /// the generator entry (`tyD`, kinds) is the mirror's `pubCtorWith`.
    fn ctor(&mut self, c: usize, j: usize) -> bool {
        let (g, k) = (self.g.clone(), self.members.len() as u64);
        let (m, x) = (&g.cls[c], &g.ctors[c][j]);
        let slots = self.slots();
        let (hits, s) = minorslot(
            &mut self.rows,
            &self.blk,
            &slots,
            c as u64,
            x.cv.name,
            self.unused,
        );
        assert_eq!(hits, 1);
        let ty_d = store(&mut self.rows, &x.ty_d);
        let ty_n = store(&mut self.rows, &x.ty_n);
        let gen_ctor = [c as u64, j as u64, x.cv.name, x.n_f, ty_d, ty_n, s];
        self.blk.assume(&mut self.rows, Bus::NpGenCtor, &gen_ctor);
        let mut fields = self.blk.with(&[("c", c as u64), ("j", j as u64)]);
        fields.extend(self.cls(c));
        fields.extend([
            ("slot", x.cv.name),
            ("n_f", x.n_f),
            ("ty_d", ty_d),
            ("ty_n", ty_n),
            ("s", s),
        ]);
        let cv = &m.ctors[j].0;
        let (at, rule) = if let Some(t) = m.member {
            // The shape type `T*` is the corpus's constructor type; its raw type is not read.
            let at = cv.ty.clone();
            let at_id = store(&mut self.rows, &at);
            let ctor_e = [t, j as u64, x.cv.name, x.n_f, at_id, at_id];
            self.blk.assume(&mut self.rows, Bus::NpCtorE, &ctor_e);
            fields.extend([("t", t), ("ce_type", at_id), ("ce_type_r", at_id)]);
            (at, "np-generator-ctor-member")
        } else {
            let at = ce::instantiate_level_params(&cv.level_params, &m.lvls, &cv.ty);
            let (vtype, at_id) = (store(&mut self.rows, &cv.ty), store(&mut self.rows, &at));
            let lvls = levels(&mut self.rows, &m.lvls);
            let arity = cv.level_params.len() as u64;
            let view = [0, x.cv.name, arity, vtype, m.n_pc, x.n_f, m.ind];
            self.blk.assume(&mut self.rows, Bus::NpViewCtor, &view);
            self.rows.assume(Bus::NpLInst, &[vtype, lvls, at_id]);
            fields.extend([
                ("arity", arity),
                ("vtype", vtype),
                ("v_np", m.n_pc),
                ("v_nf", x.n_f),
                ("parent", m.ind),
                ("at", at_id),
            ]);
            (at, "np-generator-ctor-outside")
        };
        let inst = ce::inst_pis_with(&m.ds, &at).expect("the parameters instantiate");
        let (ds, _) = store_all(&mut self.rows, &m.ds);
        let (at_id, inst_id) = (store(&mut self.rows, &at), store(&mut self.rows, &inst));
        self.rows.assume(Bus::NpInstPis, &[ds, at_id, inst_id]);
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        let d = g.n_p + k;
        let (fvs, body) = ce::open_pis_at_fvars(x.n_f, &x.ty_n, d).expect("the datum opens");
        let (fvs_id, _) = store_all(&mut self.rows, &fvs);
        let body_id = store(&mut self.rows, &body);
        self.rows
            .assume(Bus::NpOpen, &[ty_n, x.n_f, d, fvs_id, body_id]);
        fields.extend([("fvs", fvs_id), ("body", body_id)]);
        let members = self.members.clone();
        let kinds = fields_of(
            &mut self.rows,
            &self.blk,
            &members,
            (c as u64, j as u64, s),
            &slots[s as usize],
            &fvs,
            self.unused,
            false,
        );
        for (i, kind) in x.kinds.iter().enumerate() {
            let (code, t, tele) = kind_code(kind);
            let fact = [c as u64, j as u64, i as u64, code, t, tele];
            self.blk.assume(&mut self.rows, Bus::NpKind, &fact);
        }
        self.rows.row(rule, &fields);
        inst == x.ty_d && kinds.as_ref() == Some(&x.kinds)
    }

    /// Add the rows deriving `NpCtorGenAll(K, c, 0)`: every constructor of class `c`.
    fn ctorgenall(&mut self, c: usize) {
        let n = self.g.ctors[c].len();
        let mut fields = self.blk.with(&[("c", c as u64)]);
        fields.extend(self.cls(c));
        let member = self.g.cls[c].member.map_or(0, |t| t + 1);
        fields.push(("member", member));
        self.rows.row("np-generator-ctorgenall-nil", &fields);
        for j in (0..n).rev() {
            assert!(self.ctor(c, j), "class {c} constructor {j}");
            let fields = self.blk.with(&[("c", c as u64), ("j", j as u64)]);
            self.rows.row("np-generator-ctorgenall-cons", &fields);
        }
    }
}

/// The corpus block whose generator input satisfies `pred`.
fn corpus_block(pred: impl Fn(&ClassGen) -> bool) -> Fx {
    fixture(
        corpus_gens()
            .iter()
            .find(|g| pred(g))
            .expect("a corpus block"),
    )
}

/// The Nat-like block `N` (one class, `zero` and `succ`).
fn nat_like() -> Fx {
    corpus_block(|g| g.n_p == 0 && g.cls.len() == 1 && g.ctors[0].len() == 2)
}

/// A nested block (a class outside the block).
fn nested() -> Fx {
    corpus_block(|g| g.cls.iter().any(|m| m.member.is_none()))
}

#[test]
fn formerty_member() {
    let m = Mutations::new();
    let mut fx = nat_like();
    let former_ty = store(&mut fx.rows, &fx.g.former_tys[0]);
    let mut fields = fx.blk.with(&[("c", 0), ("t", 0)]);
    fields.extend(fx.cls(0));
    let mem = [0, fx.members[0], 0, 2, former_ty, former_ty];
    fx.blk.assume(&mut fx.rows, Bus::NpMem, &mem);
    fields.extend([
        ("mslot", fx.members[0]),
        ("m_n_idx", 0),
        ("m_n_ctors", 2),
        ("mtype", former_ty),
    ]);
    fx.rows.row("np-generator-formerty-member", &fields);
    fx.rows.accept(&m);
    // Rejected: the class's former type is not the member's shape type.
    let mut fx = nat_like();
    let mut fields = fx.blk.with(&[("c", 0), ("t", 0)]);
    fields.extend(fx.cls(0));
    let other = fx.rows.sort_zero();
    let mem = [0, fx.members[0], 0, 2, other, other];
    fx.blk.assume(&mut fx.rows, Bus::NpMem, &mem);
    fields.extend([
        ("mslot", fx.members[0]),
        ("m_n_idx", 0),
        ("m_n_ctors", 2),
        ("mtype", other),
    ]);
    fx.rows.row("np-generator-formerty-member", &fields);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMem"),
        Expect::Bus(Bus::NpMem),
        "another former type",
    );
}

/// The row of `formerty-outside` for a class of `Nat` (stated as outside the block) whose source
/// view type is `vtype`; the class's former type is `vtype` (no level parameter).
fn formerty_outside_row(rows: &mut Rows, nat: u64, vtype: &Cl) {
    let blk = Blk::new(rows, &[nat], 0);
    let ty = store(rows, vtype);
    let (lnil, enil) = (rows.levels(&[]), rows.exprs(&[]));
    blk.assume(rows, Bus::NpCls, &[0, nat, lnil, enil, 0, 0, 0, 2, ty]);
    let view = [0, nat, 0, ty, 0, 0, enil, enil];
    blk.assume(rows, Bus::NpViewInd, &view);
    let (pi, _) = pi_all(rows, vtype);
    rows.assume(Bus::NpLInst, &[ty, lnil, ty]);
    let mut fields = blk.with(&[
        ("c", 0),
        ("ind", nat),
        ("lvls", lnil),
        ("ds", enil),
        ("n_pc", 0),
        ("n_idx", 0),
        ("n_ctors", 2),
        ("former_ty", ty),
        ("arity", 0),
        ("vtype", ty),
        ("nparams", 0),
        ("v_n_idx", 0),
        ("all", enil),
        ("ctors", enil),
        ("pn", ce::pi_binders(vtype).0.len() as u64),
    ]);
    fields.extend(pi);
    rows.row("np-generator-formerty-outside", &fields);
}

#[test]
fn formerty_outside() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    formerty_outside_row(&mut rows, s[0], &ce::sort(cl_level::succ(ClLevel::Zero)));
    rows.accept(&m);
    // Rejected: a former whose telescope ends in a variable (`formerDefHeaded`).
    let (mut rows, s) = with_nat();
    formerty_outside_row(&mut rows, s[0], &ce::pi(ce::sort0(), ce::bvar(0)));
    rows.reject(
        &m,
        "definition-headed",
        Expect::Air(air_of(&m, "np-generator-formerty-outside")),
        "a definition-headed former",
    );
}

#[test]
fn ctor_member() {
    let m = Mutations::new();
    let mut fx = nat_like();
    assert!(fx.ctor(0, 1));
    fx.rows.accept(&m);
    // Rejected: a generator entry whose declared telescope is not the class's specialization.
    let mut fx = nat_like();
    fx.g.ctors[0][1].ty_d = ce::sort0();
    assert!(!fx.ctor(0, 1));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpInstPis"),
        Expect::Bus(Bus::NpInstPis),
        "another declared telescope",
    );
}

#[test]
fn ctor_outside() {
    let m = Mutations::new();
    let mut fx = nested();
    let c = fx.g.cls.iter().position(|m| m.member.is_none()).unwrap();
    assert!(fx.ctor(c, 0));
    fx.rows.accept(&m);
    // Rejected: the constructor read in the source view under another parent.
    let mut fx = nested();
    assert!(fx.ctor(c, 0));
    fx.rows
        .set("np-generator-ctor-outside", 0, "parent", fx.unused);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpViewCtor"),
        Expect::Bus(Bus::NpViewCtor),
        "another parent",
    );
}

#[test]
fn ctorgenall_nil() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.ctorgenall(0);
    fx.rows.accept(&m);
    // Rejected: the end of the constructors of an outside class (the class is a member).
    fx.rows.set("np-generator-ctorgenall-nil", 0, "member", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpCls"),
        Expect::Bus(Bus::NpCls),
        "another class",
    );
}

#[test]
fn ctorgenall_cons() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.ctorgenall(0);
    fx.rows.accept(&m);
    // Rejected: the list without the generator entry of `zero`.
    fx.rows.remove("np-generator-ctor-member", 1);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpCtorGen"),
        Expect::Bus(Bus::NpCtorGen),
        "a missing constructor",
    );
}

/// On every corpus block (Nat-like, with parameters, indexed, Prop-valued, structures, mutual,
/// reflexive, nested), `NpCtorGenAll(K, c, 0)` is derived for every class with the generator
/// entries con-leche computed (`pubCtorWith` agrees with `classCtorOf`'s `tyD` and kinds); on a
/// block whose recursive field loses its IH (`classFieldsOf` throws), the field's row is
/// refused.
#[test]
fn ctor_agrees_with_conleche() {
    let m = Mutations::new();
    let gens = corpus_gens();
    for (b, g) in gens.iter().enumerate() {
        let mut fx = fixture(g);
        for c in 0..fx.g.cls.len() {
            fx.ctorgenall(c);
        }
        fx.rows.accept(&m);
        // The failing input: the first recursive field's minor premise without IHs.
        let Some((c, j)) = (0..g.cls.len())
            .flat_map(|c| (0..g.ctors[c].len()).map(move |j| (c, j)))
            .find(|&(c, j)| {
                g.ctors[c][j]
                    .kinds
                    .iter()
                    .any(|k| *k != ClassField::Ordinary)
            })
        else {
            continue;
        };
        let mut fx = fixture(g);
        let x = fx.g.ctors[c][j].clone();
        let slots = fx.slots();
        let s = slots
            .iter()
            .position(
                |sl| matches!(sl, Slot::Minor(c2, n, _) if *c2 == c as u64 && *n == x.cv.name),
            )
            .unwrap();
        let ClassSlot::Minor(_, _, ihs) = &mut fx.g.slots[s] else {
            unreachable!()
        };
        ihs.clear();
        let mut rd = ClassRead {
            slots: fx.g.slots.clone(),
            rec_cls: vec![],
        };
        let (_, read) = cg::class_minor_slot(&rd, c as u64, x.cv.name).unwrap();
        let d = fx.g.n_p + fx.members.len() as u64;
        let (fvs, _) = ce::open_pis_at_fvars(x.n_f, &x.ty_n, d).unwrap();
        let shape = shape(&fx.members);
        assert!(
            cg::class_fields_of(&shape, x.cv.name, &read, 0, &fvs).is_err(),
            "block {b}"
        );
        rd.rec_cls.clear();
        let slots = fx.slots();
        let members = fx.members.clone();
        let got = fields_of(
            &mut fx.rows,
            &fx.blk,
            &members,
            (c as u64, j as u64, s as u64),
            &slots[s],
            &fvs,
            fx.unused,
            true,
        );
        assert_eq!(got, None, "block {b}");
        fx.rows.reject(
            &m,
            &format!("{MISSING}NpIhScan"),
            Expect::Bus(Bus::NpIhScan),
            &format!("block {b}"),
        );
    }
}
