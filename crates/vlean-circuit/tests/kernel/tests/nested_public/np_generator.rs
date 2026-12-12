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
    "np-generator-major",
    "np-generator-motivety",
    "np-generator-ihparts",
    "np-generator-minorty",
    "np-generator-minorihs-nil",
    "np-generator-minorihs-ord",
    "np-generator-minorihs-rec",
    "np-generator-pre-motive",
    "np-generator-pre-minor",
    "np-generator-prefind-hit",
    "np-generator-prefind-miss",
    "np-generator-preall-nil",
    "np-generator-preall-step",
    "np-generator-rectype",
    "np-generator-recofscan-nil",
    "np-generator-recofscan-miss",
    "np-generator-recof",
    "np-generator-rule",
    "np-generator-ruleihs-nil",
    "np-generator-ruleihs-ord",
    "np-generator-ruleihs-rec",
    "np-generator-genstep-nil",
    "np-generator-genstep-step",
    "np-generator-gen",
];

const MISSING: &str = "missing structural premise NestedPublic(";

// Aimed mutations: a knob skews one quantity at one place of the derivation helpers (a depth, a
// level list, the closing function, …) and leaves every other read consistent, so that a rejected
// control fails at exactly the premise the knob names.
thread_local! {
    static KNOBS: std::cell::RefCell<Vec<&'static str>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Whether the knob `k` is set on this test's thread.
fn knob(k: &str) -> bool {
    KNOBS.with(|ks| ks.borrow().contains(&k))
}

/// Run `f` with the knob `k` set.
fn with_knob<T>(k: &'static str, f: impl FnOnce() -> T) -> T {
    KNOBS.with(|ks| ks.borrow_mut().push(k));
    let out = f();
    KNOBS.with(|ks| ks.borrow_mut().retain(|x| *x != k));
    out
}

/// Whether no knob is set: the derivation is the honest one.
fn honest() -> bool {
    KNOBS.with(|ks| ks.borrow().is_empty())
}

/// `assert_eq!` on an honest derivation only (a knob makes the rows differ from the mirror).
macro_rules! honest_eq {
    ($($t:tt)*) => {
        if honest() {
            assert_eq!($($t)*);
        }
    };
}

/// `1` when the knob `k` is set, else `0`.
fn skew(k: &str) -> u64 {
    u64::from(knob(k))
}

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
    /// The `NpSlot` fields after `s`: `motive, ind, lvls, ds, cls, ctor, nIhs`, with the header's
    /// pins of unused fields (a motive's `ctor = ind`, here the slot `unused`, and `nIhs = 0`; a
    /// minor's `ind = ctor` and empty arrays).
    fn entry(&self, rows: &mut Rows, unused: u64) -> [u64; 7] {
        let (lnil, enil) = (rows.levels(&[]), rows.exprs(&[]));
        match self {
            Slot::Motive(cls) => [1, unused, lnil, enil, *cls, unused, 0],
            Slot::Minor(cls, ctor, ihs) => [0, *ctor, lnil, enil, *cls, *ctor, ihs.len() as u64],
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
    let n = ds.len() as u64 + skew("piall");
    rows.assume(Bus::NpPiAll, &[id, n, pds, res_id]);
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
    let sz = rows.sort_zero();
    fields_of_with(
        rows,
        blk,
        members,
        (cls, j, s),
        slot,
        fvs,
        unused,
        force,
        (sz, sz),
    )
}

/// [`fields_of`], the generator entry `NpGenCtor(K, cls, j, …)` read by `fields-nil` stated with
/// the types `(tyD, tyN)` (its other fields: the slot's constructor, `nF = |fvs|`, the slot `s`).
#[allow(clippy::too_many_arguments)]
fn fields_of_with(
    rows: &mut Rows,
    blk: &Blk,
    members: &[u64],
    (cls, j, s): (u64, u64, u64),
    slot: &Slot,
    fvs: &[Cl],
    unused: u64,
    force: bool,
    (ty_d, ty_n): (u64, u64),
) -> Option<Vec<ClassField>> {
    let (arr, ids) = store_all(rows, fvs);
    let key = blk.with(&[("c", cls), ("j", j), ("s", s), ("fvs", arr)]);
    let n = fvs.len() as u64;
    let gslot = match slot {
        Slot::Minor(_, ctor, _) => *ctor,
        Slot::Motive(_) => unused,
    };
    blk.assume(rows, Bus::NpGenCtor, &[cls, j, gslot, n, ty_d, ty_n, s]);
    let entry = [
        ("gslot", gslot),
        ("n_f", n),
        ("gty_d", ty_d),
        ("gty_n", ty_n),
        ("gs", s),
    ];
    rows.row(
        "np-generator-fields-nil",
        &[&key[..], &[("i", n)], &entry].concat(),
    );
    let mut kinds = Vec::new();
    for i in (0..fvs.len()).rev() {
        let Cl::FVar(fidx, w) = &fvs[i] else {
            unreachable!("opened fields are variables")
        };
        let w_id = store(rows, w);
        let occ = ce::nest_occ(members, 0, 0, w);
        let bit = occ as u64 ^ skew("occ");
        rows.assume(Bus::NpOcc, &[w_id, blk.block, 0, 0, bit]);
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
        let kind_fact = [cls, j, i as u64, code, t, tele + skew("kind")];
        blk.assume(rows, Bus::NpKind, &kind_fact);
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
    let sz = rows.sort_zero();
    blk.assume(&mut rows, Bus::NpGenCtor, &[0, 0, s[1], 0, sz, sz, 1]);
    let fields = blk.with(&[
        ("c", 0),
        ("j", 0),
        ("s", 1),
        ("fvs", arr),
        ("i", 0),
        ("gslot", s[1]),
        ("n_f", 0),
        ("gty_d", sz),
        ("gty_n", sz),
        ("gs", 1),
    ]);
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
/// input, the member names in member order, a slot for unused slot fields, and the recursors
/// (`recCls[r]` with the generated constant `cvGs[r]`, renamed).
struct Fx {
    rows: Rows,
    blk: Blk,
    g: ClassGen,
    members: Vec<u64>,
    unused: u64,
    recs: Vec<(u64, ConstantVal)>,
}

/// The corpus block `g` over the slots of a certificate.
fn fixture(g: &ClassGen) -> Fx {
    fixture_recs(g, &[])
}

/// The corpus block `g` over the slots of a certificate, with its recursors `recs`.
fn fixture_recs(g: &ClassGen, recs: &[(u64, ConstantVal)]) -> Fx {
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
    let recs = recs.iter().map(|(cls, cv)| (*cls, names.cv(cv))).collect();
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
        recs,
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
            let lvls = match knob("linst") {
                false => levels(&mut self.rows, &m.lvls),
                true => self.rows.levels(&[]),
            };
            // The knob `arity`: a view one universe parameter wider than the class's levels.
            let arity = cv.level_params.len() as u64 + skew("arity");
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
        let ids = match knob("instpis") {
            false => ds,
            true => self.rows.exprs(&[at_id]),
        };
        self.rows.assume(Bus::NpInstPis, &[ids, at_id, inst_id]);
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        let d = g.n_p + k + skew("open-depth");
        let (fvs, body) = ce::open_pis_at_fvars(x.n_f, &x.ty_n, d).expect("the datum opens");
        let (fvs_id, _) = store_all(&mut self.rows, &fvs);
        let body_id = store(&mut self.rows, &body);
        self.rows
            .assume(Bus::NpOpen, &[ty_n, x.n_f, d, fvs_id, body_id]);
        fields.extend([("fvs", fvs_id), ("body", body_id)]);
        let members = self.members.clone();
        let kinds = fields_of_with(
            &mut self.rows,
            &self.blk,
            &members,
            (c as u64, j as u64, s),
            &slots[s as usize],
            &fvs,
            self.unused,
            false,
            (ty_d, ty_n),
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

/// The row of `formerty-outside` for a class of `Nat` (stated as outside the block) at the levels
/// `us`, whose source view type is the raw `vtype` (level parameters `0 … |us|-1`); the class's
/// former type is `vtype` at `us` (the knob `linst`: `NpLInst` stated at no levels; the knob
/// `arity`: a view one universe parameter wider than `us`).
fn formerty_outside_row(rows: &mut Rows, nat: u64, vtype: &Cl, us: &[ClLevel]) {
    let blk = Blk::new(rows, &[nat], 0);
    let ks: Vec<Name> = (0..us.len() as u64).collect();
    let former = ce::instantiate_level_params(&ks, us, vtype);
    let (ty, fty) = (store(rows, vtype), store(rows, &former));
    let (lnil, enil) = (rows.levels(&[]), rows.exprs(&[]));
    let lvls = levels(rows, us);
    blk.assume(rows, Bus::NpCls, &[0, nat, lvls, enil, 0, 0, 0, 2, fty]);
    let arity = us.len() as u64 + skew("arity");
    let view = [0, nat, arity, ty, 0, 0, enil, enil];
    blk.assume(rows, Bus::NpViewInd, &view);
    let (pi, _) = pi_all(rows, vtype);
    let at = if knob("linst") { lnil } else { lvls };
    rows.assume(Bus::NpLInst, &[ty, at, fty]);
    let mut fields = blk.with(&[
        ("c", 0),
        ("ind", nat),
        ("lvls", lvls),
        ("ds", enil),
        ("n_pc", 0),
        ("n_idx", 0),
        ("n_ctors", 2),
        ("former_ty", fty),
        ("arity", arity),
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

/// `∀ (α : Sort (u+1)), Sort (u+1)` with `u = param 0`: a level-polymorphic former type.
fn poly_former() -> Cl {
    let su = ce::sort(cl_level::succ(ClLevel::Param(0)));
    ce::pi(su.clone(), su)
}

#[test]
fn formerty_outside() {
    let m = Mutations::new();
    let (mut rows, s) = with_nat();
    formerty_outside_row(
        &mut rows,
        s[0],
        &ce::sort(cl_level::succ(ClLevel::Zero)),
        &[],
    );
    rows.accept(&m);
    // A level-polymorphic outside family at `Type`: the instantiation substitutes.
    let one = cl_level::succ(ClLevel::Zero);
    let (mut rows, s) = with_nat();
    formerty_outside_row(&mut rows, s[0], &poly_former(), std::slice::from_ref(&one));
    rows.accept(&m);
    // Rejected: a former whose telescope ends in a variable (`formerDefHeaded`).
    let (mut rows, s) = with_nat();
    formerty_outside_row(&mut rows, s[0], &ce::pi(ce::sort0(), ce::bvar(0)), &[]);
    rows.reject(
        &m,
        "definition-headed",
        Expect::Air(air_of(&m, "np-generator-formerty-outside")),
        "a definition-headed former",
    );
    // Rejected: the source type instantiated at other levels than the class's.
    let (mut rows, s) = with_nat();
    with_knob("linst", || {
        formerty_outside_row(&mut rows, s[0], &poly_former(), std::slice::from_ref(&one))
    });
    rows.reject(
        &m,
        &format!("{MISSING}NpLInst"),
        Expect::Bus(Bus::NpLInst),
        "other levels",
    );
    // Rejected by the rule itself: a family of two universe parameters, the second the result
    // sort, read at one level (`[Type]`), so the raw instantiation leaves `param 1`.
    let two = ce::pi(
        ce::sort(cl_level::succ(ClLevel::Param(0))),
        ce::sort(cl_level::succ(ClLevel::Param(1))),
    );
    let (mut rows, s) = with_nat();
    with_knob("arity", || {
        formerty_outside_row(&mut rows, s[0], &two, std::slice::from_ref(&one))
    });
    rows.reject(
        &m,
        "fewer levels",
        Expect::Bus(Bus::Range12),
        "formerty-outside at one level of two",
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
    // Rejected by the rule itself: the constructor's view one universe parameter wider than the
    // class's levels.
    let mut fx = nested();
    with_knob("arity", || fx.ctor(c, 0));
    fx.rows.reject(
        &m,
        "fewer levels",
        Expect::Bus(Bus::Range12),
        "ctor-outside at a short level list",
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

// The main catalog's list relations, derived by their rows.

/// Add the `concat-*` rows deriving `Concat(a, b) = a ++ b`; return the ids of `a`, `b`, `a ++ b`.
fn concat(rows: &mut Rows, a: &[u64], b: &[u64]) -> (u64, u64, u64) {
    let aid = rows.exprs(a);
    let bid = rows.exprs(b);
    let Some((&x, p)) = b.split_last() else {
        rows.row("concat-nil", &[("a", aid), ("b", bid)]);
        return (aid, bid, aid);
    };
    let (_, pid, q) = concat(rows, a, p);
    let out = rows.exprs(&[a, b].concat());
    let fields = [
        ("a", aid),
        ("b", bid),
        ("p", pid),
        ("out", out),
        ("q", q),
        ("x", x),
    ];
    rows.row("concat-snoc", &fields);
    (aid, bid, out)
}

/// Add the `apps-*` rows deriving `Apps(f, xs) = mkAppN f xs`; return it.
fn apps(rows: &mut Rows, f: u64, xs: &[u64]) -> u64 {
    let xid = rows.exprs(xs);
    let Some((&x, p)) = xs.split_last() else {
        rows.row("apps-nil", &[("f", f), ("xs", xid)]);
        return f;
    };
    let g = apps(rows, f, p);
    let pid = rows.exprs(p);
    let out = rows.app(g, x);
    let fields = [
        ("f", f),
        ("xs", xid),
        ("p", pid),
        ("x", x),
        ("g", g),
        ("out", out),
    ];
    rows.row("apps-snoc", &fields);
    out
}

/// Add the `spine-app`/`spine-head` rows deriving `Spine(e)`; return the head and arguments.
fn spine(rows: &mut Rows, e: u64) -> (u64, Vec<u64>) {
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

// K70–K73: major, motiveTy, ihParts, minorTy.

impl Fx {
    /// The header arrays' fields, `NpHdrA(K, …)` stated by hand (`elim` the generator's).
    fn hdr_a(&mut self) -> Vec<(&'static str, u64)> {
        let (params, _) = store_all(&mut self.rows, &self.g.params.clone());
        let (enil, lnil) = (self.rows.exprs(&[]), self.rows.levels(&[]));
        let elim = level(&mut self.rows, &self.g.elim.clone());
        let values = [
            params,
            enil,
            enil,
            enil,
            enil,
            lnil,
            lnil,
            lnil,
            elim,
            self.blk.block,
            enil,
            enil,
        ];
        self.blk.assume(&mut self.rows, Bus::NpHdrA, &values);
        [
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
        ]
        .into_iter()
        .zip(values)
        .collect()
    }

    /// The fields `enil`, `lnil` passed to `NpMap`'s unused arrays.
    fn map_arrays(&mut self) -> [(&'static str, u64); 2] {
        [
            ("enil", self.rows.exprs(&[])),
            ("lnil", self.rows.levels(&[])),
        ]
    }

    /// State `NpMap(fvtype, xs) = xs.map fvarTypeD` (family `shift`); return the image's id.
    fn fvtype(&mut self, xs: &[Cl]) -> u64 {
        let ys: Vec<Cl> = xs.iter().map(cg::class_binder).collect();
        let (xid, _) = store_all(&mut self.rows, xs);
        let (yid, _) = store_all(&mut self.rows, &ys);
        let [(_, enil), (_, lnil)] = self.map_arrays();
        let op = 9 - skew("map-op");
        self.rows
            .assume(Bus::NpMap, &[op, 0, 0, 0, enil, lnil, xid, yid]);
        yid
    }

    /// State `NpCloseT(ds, 0, i, body) = closeTelescope ds i body` (family `shift`); return it.
    fn close_t(&mut self, ds: &[Cl], i: u64, body: &Cl) -> (u64, Cl) {
        let out = ce::close_telescope(ds, i, body);
        let (did, _) = store_all(&mut self.rows, ds);
        let (bid, oid) = (store(&mut self.rows, body), store(&mut self.rows, &out));
        let bus = if knob("close-swap") {
            Bus::NpCloseL
        } else {
            Bus::NpCloseT
        };
        self.rows.assume(bus, &[did, 0, i, bid, oid]);
        (oid, out)
    }

    /// State `NpOpen(e, n, i) = (fvs, body)` (family `tele`); return them.
    fn open(&mut self, e: &Cl, n: u64, i: u64) -> (Vec<Cl>, Cl, [u64; 2]) {
        let i = i + skew("open-depth");
        let (fvs, body) = ce::open_pis_at_fvars(n, e, i).expect("the telescope opens");
        let eid = store(&mut self.rows, e);
        let (fid, _) = store_all(&mut self.rows, &fvs);
        let bid = store(&mut self.rows, &body);
        self.rows.assume(Bus::NpOpen, &[eid, n, i, fid, bid]);
        (fvs, body, [fid, bid])
    }

    /// State `NpMotPos(K, s, mp)` (family `classes`): the motive positions `< s` as `bvar` codes;
    /// return `mp` and its entries.
    fn mot_pos(&mut self, s: usize) -> (u64, Vec<u64>) {
        let slots = self.slots();
        let ids: Vec<u64> = (0..s)
            .filter(|&p| matches!(slots[p], Slot::Motive(_)))
            .map(|p| self.rows.bvar(p as u64))
            .collect();
        let mp = self.rows.exprs(&ids);
        self.blk
            .assume(&mut self.rows, Bus::NpMotPos, &[s as u64, mp]);
        (mp, ids)
    }

    /// The motive variable of class `c` (`g.motVar c`): `NpMotPos(K, nSlots, mp)` stated by hand,
    /// `Get(mp, c)` by its rows, the fields with prefix `m`. With the knob `motvar-other`, the
    /// variable of the next class's motive.
    fn mot_var(&mut self, c: u64) -> (u64, Vec<(&'static str, u64)>) {
        let (mp, ids) = self.mot_pos(self.slots().len());
        let at = ((c + skew("motvar-other")) % ids.len() as u64) as usize;
        get(&mut self.rows, &ids, at);
        let me = ids[at];
        let ExprNode::Bvar { index: s } = self.rows.expr(me).node else {
            unreachable!()
        };
        let z = self.rows.zero();
        let sz = self.rows.sort(z);
        let mv = self.rows.fvar(self.g.n_p + s, sz);
        let fields = vec![
            ("ms", s),
            ("mmp", mp),
            ("mme", me),
            ("mmv", mv),
            ("msz", sz),
            ("mz", z),
        ];
        (mv, fields)
    }

    /// The term of [`Fx::mot_var`]'s variable (the mirror's `g.motVar c` unless `motvar-other`).
    fn mot_var_cl(&self, c: u64) -> Cl {
        let ms: Vec<u64> = (0..self.g.slots.len() as u64)
            .filter(|&p| matches!(self.g.slots[p as usize], ClassSlot::Motive(_)))
            .collect();
        let s = ms[((c + skew("motvar-other")) % ms.len() as u64) as usize];
        let v = ce::fvar(self.g.n_p + s, ce::sort0());
        honest_eq!(v, self.g.mot_var(c));
        v
    }

    /// The class entry's fields with `member` coded.
    fn cls_member(&mut self, c: usize) -> Vec<(&'static str, u64)> {
        let mut fields = self.cls(c);
        fields.push(("member", self.g.cls[c].member.map_or(0, |t| t + 1)));
        fields
    }

    /// Add the rows deriving `NpMajorAt(K, c, d)`; return `(ifs, maj)`, checked against the
    /// mirror's `ClassGen.major`.
    fn major(&mut self, c: usize, d: u64) -> (Vec<Cl>, Cl) {
        let m = self.g.cls[c].clone();
        let mut fields = self.blk.with(&[("c", c as u64), ("d", d)]);
        fields.extend(self.cls_member(c));
        let former = self.g.former_tys[c].clone();
        let ty = ce::inst_pis_with(&m.ds, &former).expect("the parameters instantiate");
        let (ds, ds_ids) = store_all(&mut self.rows, &m.ds);
        let (fid, tid) = (store(&mut self.rows, &former), store(&mut self.rows, &ty));
        let ids = match knob("instpis") {
            false => ds,
            true => self.rows.exprs(&[fid]),
        };
        self.rows.assume(Bus::NpInstPis, &[ids, fid, tid]);
        let (ifs, _, [ifs_id, body]) = self.open(&ty, m.n_idx - skew("nidx"), d);
        let if_ids: Vec<u64> = ifs.iter().map(|e| store(&mut self.rows, e)).collect();
        let (_, _, args) = concat(&mut self.rows, &ds_ids, &if_ids);
        let lvls = levels(&mut self.rows, &m.lvls);
        let head = self.rows.cnst(m.ind, lvls);
        let all = match knob("maj-args") {
            false => [ds_ids, if_ids].concat(),
            true => [if_ids, ds_ids].concat(),
        };
        let maj = apps(&mut self.rows, head, &all);
        fields.extend([
            ("ty", tid),
            ("ifs", ifs_id),
            ("body", body),
            ("args", args),
            ("head", head),
            ("maj", maj),
        ]);
        self.rows.row("np-generator-major", &fields);
        let expected = self.g.major(c as u64, d).expect("the class's major");
        honest_eq!(
            store(&mut self.rows, &expected.1),
            maj,
            "major of class {c}"
        );
        expected
    }

    /// Add the rows deriving `NpMotiveTy(K, c, d)`; return it, checked against the mirror.
    fn motive_ty(&mut self, c: usize, d: u64) -> Cl {
        let (ifs, maj) = self.major(c, d);
        let mut fields = self.blk.with(&[("c", c as u64), ("d", d)]);
        fields.extend(self.hdr_a());
        fields.extend(self.map_arrays());
        let (ifs_id, _) = store_all(&mut self.rows, &ifs);
        let doms = self.fvtype(&ifs);
        let body = ce::pi(maj.clone(), ce::sort(self.g.elim.clone()));
        let doms_cl: Vec<Cl> = ifs.iter().map(cg::class_binder).collect();
        let (out, out_cl) = self.close_t(&doms_cl, d, &body);
        let maj_id = store(&mut self.rows, &maj);
        let body_id = store(&mut self.rows, &body);
        let ExprNode::Pi { body: srt, .. } = self.rows.expr(body_id).node else {
            unreachable!()
        };
        fields.extend([
            ("ifs", ifs_id),
            ("maj", maj_id),
            ("doms", doms),
            ("body", body_id),
            ("srt", srt),
            ("out", out),
        ]);
        self.rows.row("np-generator-motivety", &fields);
        let expected = self.g.motive_ty(c as u64, d).expect("the motive type");
        honest_eq!(out_cl, expected, "motive type of class {c}");
        out_cl
    }

    /// Add the rows deriving `NpIhParts(K, t, tele, w, d)`; return `(xs, idx)`, checked against
    /// the mirror.
    fn ih_parts(&mut self, t: usize, tele: u64, w: &Cl, d: u64) -> (Vec<Cl>, Vec<Cl>) {
        let (xs, leaf, [xs_id, leaf_id]) = self.open(w, tele, d);
        let (head, args) = spine(&mut self.rows, leaf_id);
        let n_pc = self.g.cls[t].n_pc;
        let args_id = self.rows.exprs(&args);
        let idx_ids: Vec<u64> = args.iter().skip(n_pc as usize).copied().collect();
        let idx_id = self.rows.exprs(&idx_ids);
        self.rows.assume(Bus::NpDropL, &[args_id, n_pc, idx_id]);
        let w_id = store(&mut self.rows, w);
        let mut fields = self.blk.with(&[
            ("t", t as u64),
            ("tele", tele),
            ("w", w_id),
            ("d", d),
            ("xs", xs_id),
            ("leaf", leaf_id),
            ("head", head),
            ("args", args_id),
            ("idx", idx_id),
        ]);
        let mut cls = self.cls_member(t);
        cls.retain(|(name, _)| *name != "c");
        fields.extend(cls);
        self.rows.row("np-generator-ihparts", &fields);
        let idx: Vec<Cl> = ce::get_app_args(&leaf)
            .into_iter()
            .skip(n_pc as usize)
            .collect();
        let expected = self
            .g
            .ih_parts(t as u64, tele, w, d)
            .expect("the IH's parts");
        honest_eq!((xs.clone(), idx.clone()), expected, "IH parts at class {t}");
        (xs, idx)
    }

    /// The generator entry's fields of constructor `j` of class `c`, stated by hand.
    fn gen_ctor(&mut self, c: usize, j: usize) -> Vec<(&'static str, u64)> {
        let x = self.g.ctors[c][j].clone();
        let s = self
            .slots()
            .iter()
            .position(
                |sl| matches!(sl, Slot::Minor(c2, n, _) if *c2 == c as u64 && *n == x.cv.name),
            )
            .unwrap() as u64;
        let ty_d = store(&mut self.rows, &x.ty_d);
        let ty_n = store(&mut self.rows, &x.ty_n);
        let values = [c as u64, j as u64, x.cv.name, x.n_f, ty_d, ty_n, s];
        self.blk.assume(&mut self.rows, Bus::NpGenCtor, &values);
        vec![
            ("slot", x.cv.name),
            ("n_f", x.n_f),
            ("ty_d", ty_d),
            ("ty_n", ty_n),
            ("s", s),
        ]
    }

    /// Add the rows deriving `NpMinorIhs(K, c, j, d, fvs, ws, i)` for every field `i ≤ nF`;
    /// return the IH list.
    fn minor_ihs(&mut self, c: usize, j: usize, d: u64, fvs: &[Cl], ws: &[Cl]) -> Vec<Cl> {
        let x = self.g.ctors[c][j].clone();
        let (fvs_id, fv_ids) = store_all(&mut self.rows, fvs);
        let (ws_id, w_ids) = store_all(&mut self.rows, ws);
        let key = self.blk.with(&[
            ("c", c as u64),
            ("j", j as u64),
            ("d", d),
            ("fvs", fvs_id),
            ("ws", ws_id),
        ]);
        let nil = self.rows.exprs(&[]);
        let fields = [&key[..], &[("acc", nil)]].concat();
        self.rows.row("np-generator-minorihs-nil", &fields);
        let (mut acc, mut acc_ids) = (Vec::new(), Vec::new());
        for i in 0..x.n_f as usize {
            let (code, t, tele) = kind_code(&x.kinds[i]);
            let kind = [c as u64, j as u64, i as u64, code, t, tele];
            self.blk.assume(&mut self.rows, Bus::NpKind, &kind);
            let acc_id = self.rows.exprs(&acc_ids);
            let mut fields = [&key[..], &[("i", i as u64), ("acc", acc_id)]].concat();
            if code == 0 {
                fields.extend([("kt", t), ("ktele", tele)]);
                self.rows.row("np-generator-minorihs-ord", &fields);
                continue;
            }
            fields.extend([("t", t), ("tele", tele)]);
            fields.extend(self.gen_ctor(c, j));
            let e = d + x.n_f + acc.len() as u64;
            get(&mut self.rows, &w_ids, i);
            get(&mut self.rows, &fv_ids, i);
            let (xs, idx) = self.ih_parts(t as usize, tele, &ws[i], e + skew("ih-depth"));
            let (xs_id, xs_ids) = store_all(&mut self.rows, &xs);
            let (_, idx_ids) = store_all(&mut self.rows, &idx);
            let xdoms = self.fvtype(&xs);
            let fx = apps(&mut self.rows, fv_ids[i], &xs_ids);
            let margs = self.rows.exprs(&[idx_ids.clone(), vec![fx]].concat());
            let (mv, mot) = self.mot_var(t);
            let body = apps(&mut self.rows, mv, &[idx_ids.clone(), vec![fx]].concat());
            let mut args = idx.clone();
            args.push(ce::mk_app_n(fvs[i].clone(), &xs));
            let body_cl = ce::mk_app_n(self.mot_var_cl(t), &args);
            assert_eq!(store(&mut self.rows, &body_cl), body);
            let doms: Vec<Cl> = xs.iter().map(cg::class_binder).collect();
            let (ih, ih_cl) = self.close_t(&doms, e, &body_cl);
            acc.push(ih_cl);
            acc_ids.push(ih);
            let acc2 = self.rows.exprs(&acc_ids);
            fields.extend([
                ("w", w_ids[i]),
                ("f", fv_ids[i]),
                ("xs", xs_id),
                ("idx", self.rows.exprs(&idx_ids)),
                ("xdoms", xdoms),
                ("fx", fx),
                ("margs", margs),
                ("body", body),
                ("ih", ih),
                ("acc2", acc2),
            ]);
            fields.extend(self.map_arrays());
            fields.extend(self.blk.hdr_fields(&mut self.rows));
            fields.extend(mot);
            self.rows.row("np-generator-minorihs-rec", &fields);
        }
        acc
    }

    /// Add the rows deriving `NpMinorTy(K, c, j, d)`; return it, checked against the mirror's
    /// `ClassGen.minorTy`.
    fn minor_ty(&mut self, c: usize, j: usize, d: u64) -> Cl {
        let (m, x) = (self.g.cls[c].clone(), self.g.ctors[c][j].clone());
        let mut fields = self.blk.with(&[("c", c as u64), ("j", j as u64), ("d", d)]);
        fields.extend(self.cls_member(c));
        fields.extend(self.gen_ctor(c, j));
        let (fvs, res, [fvs_id, res_id]) = self.open(&x.ty_d, x.n_f, d);
        let ws = ce::target_pi_doms_with(&fvs, &x.ty_n).expect("the datum's domains");
        let rest = ce::inst_pis_with(&fvs, &x.ty_n).expect("the datum instantiates");
        let (ws_id, _) = store_all(&mut self.rows, &ws);
        let (ty_n, rest_id) = (store(&mut self.rows, &x.ty_n), store(&mut self.rows, &rest));
        self.rows
            .assume(Bus::NpPiDomsWith, &[fvs_id, ty_n, ws_id, rest_id]);
        let ihs = self.minor_ihs(c, j, d, &fvs, &ws);
        let (acc_id, acc_ids) = store_all(&mut self.rows, &ihs);
        let (rh, rargs) = spine(&mut self.rows, res_id);
        let rargs_id = self.rows.exprs(&rargs);
        let n_pc = m.n_pc + skew("drop-npc");
        let ridx: Vec<u64> = rargs.iter().skip(n_pc as usize).copied().collect();
        let ridx_id = self.rows.exprs(&ridx);
        self.rows.assume(Bus::NpDropL, &[rargs_id, n_pc, ridx_id]);
        let (_, ds_ids) = store_all(&mut self.rows, &m.ds);
        let fv_ids: Vec<u64> = fvs.iter().map(|e| store(&mut self.rows, e)).collect();
        let (cargs, capp_args) = match knob("cargs-swap") {
            false => (
                concat(&mut self.rows, &ds_ids, &fv_ids).2,
                [ds_ids, fv_ids].concat(),
            ),
            true => (
                concat(&mut self.rows, &fv_ids, &ds_ids).2,
                [fv_ids, ds_ids].concat(),
            ),
        };
        let lvls = match knob("chead-lvls") {
            false => levels(&mut self.rows, &m.lvls),
            true => {
                let z = self.rows.zero();
                self.rows.levels(&[z, z])
            }
        };
        let chead = self.rows.cnst(x.cv.name, lvls);
        let capp = apps(&mut self.rows, chead, &capp_args);
        let margs_ids = [ridx, vec![capp]].concat();
        let margs = self.rows.exprs(&margs_ids);
        let (mv, mot) = self.mot_var(c as u64);
        let concl = apps(&mut self.rows, mv, &margs_ids);
        let fdoms = self.fvtype(&fvs);
        let fdom_ids: Vec<u64> = fvs
            .iter()
            .map(|v| store(&mut self.rows, &cg::class_binder(v)))
            .collect();
        let (_, _, doms) = concat(&mut self.rows, &fdom_ids, &acc_ids);
        let mut all: Vec<Cl> = fvs.iter().map(cg::class_binder).collect();
        all.extend(ihs);
        let mut margs_cl: Vec<Cl> = ce::get_app_args(&res)
            .into_iter()
            .skip(n_pc as usize)
            .collect();
        let ctor_args = match knob("cargs-swap") {
            false => [m.ds.clone(), fvs.clone()].concat(),
            true => [fvs.clone(), m.ds.clone()].concat(),
        };
        let clvls = match knob("chead-lvls") {
            false => m.lvls.clone(),
            true => vec![ClLevel::Zero, ClLevel::Zero],
        };
        margs_cl.push(ce::mk_app_n(ce::cnst(x.cv.name, clvls), &ctor_args));
        let concl_cl = ce::mk_app_n(self.mot_var_cl(c as u64), &margs_cl);
        assert_eq!(store(&mut self.rows, &concl_cl), concl);
        let (out, out_cl) = self.close_t(&all, d, &concl_cl);
        fields.extend([
            ("fvs", fvs_id),
            ("res", res_id),
            ("ws", ws_id),
            ("rest", rest_id),
            ("acc", acc_id),
            ("rh", rh),
            ("rargs", rargs_id),
            ("ridx", ridx_id),
            ("cargs", cargs),
            ("chead", chead),
            ("capp", capp),
            ("margs", margs),
            ("concl", concl),
            ("fdoms", fdoms),
            ("doms", doms),
            ("out", out),
        ]);
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        fields.extend(mot);
        fields.extend(self.map_arrays());
        self.rows.row("np-generator-minorty", &fields);
        let expected = self
            .g
            .minor_ty(c as u64, &x, d)
            .expect("the minor premise's type");
        honest_eq!(
            out_cl,
            expected,
            "minor premise of class {c} constructor {j}"
        );
        out_cl
    }
}

#[test]
fn major() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.major(0, 1);
    fx.rows.accept(&m);
    // Rejected: the major of an outside class (the class is a member).
    fx.rows.set("np-generator-major", 0, "member", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpCls"),
        Expect::Bus(Bus::NpCls),
        "another class",
    );
}

#[test]
fn motivety() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.motive_ty(0, 0);
    fx.rows.accept(&m);
    // Rejected: another closed telescope.
    let other = fx.rows.sort_zero();
    fx.rows.set("np-generator-motivety", 0, "out", other);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpCloseT"),
        Expect::Bus(Bus::NpCloseT),
        "another motive type",
    );
}

/// A corpus block with an indexed recursive field (`V`, `Ev`/`Od`, …): its first constructor
/// with a recursive field whose class has indices.
fn indexed_rec() -> (Fx, usize, usize) {
    let fx = corpus_block(|g| {
        g.ctors.iter().flatten().any(|x| {
            x.kinds
                .iter()
                .any(|k| matches!(k, ClassField::Recursive(t, _) if g.cls[*t as usize].n_idx > 0))
        })
    });
    let (c, j) = (0..fx.g.cls.len())
        .flat_map(|c| (0..fx.g.ctors[c].len()).map(move |j| (c, j)))
        .find(|&(c, j)| {
            fx.g.ctors[c][j]
                .kinds
                .iter()
                .any(|k| *k != ClassField::Ordinary)
        })
        .unwrap();
    (fx, c, j)
}

#[test]
fn ihparts() {
    let m = Mutations::new();
    let (mut fx, c, j) = indexed_rec();
    let x = fx.g.ctors[c][j].clone();
    let i = x
        .kinds
        .iter()
        .position(|k| *k != ClassField::Ordinary)
        .unwrap();
    let ClassField::Recursive(t, tele) = x.kinds[i] else {
        unreachable!()
    };
    let d = fx.g.n_p + fx.members.len() as u64;
    let (fvs, _) = ce::open_pis_at_fvars(x.n_f, &x.ty_d, d).unwrap();
    let ws = ce::target_pi_doms_with(&fvs, &x.ty_n).unwrap();
    fx.ih_parts(t as usize, tele, &ws[i], d + x.n_f);
    fx.rows.accept(&m);
    // Rejected: the leaf's arguments not dropped at the class's parameter count.
    let other = fx.rows.exprs(&[]);
    fx.rows.set("np-generator-ihparts", 0, "idx", other);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpDropL"),
        Expect::Bus(Bus::NpDropL),
        "other indices",
    );
}

#[test]
fn minorty() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.minor_ty(0, 1, 2);
    fx.rows.accept(&m);
    // Rejected: the datum's domains with another remainder.
    let other = fx.rows.sort_zero();
    fx.rows.set("np-generator-minorty", 0, "rest", other);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpPiDomsWith"),
        Expect::Bus(Bus::NpPiDomsWith),
        "another remainder",
    );
}

#[test]
fn minorihs_nil() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.minor_ty(0, 0, 1);
    fx.rows.accept(&m);
    // Rejected: the IH list starts non-empty.
    let mut fx = nat_like();
    let one = fx.rows.sort_zero();
    let acc = fx.rows.exprs(&[one]);
    let enil = fx.rows.exprs(&[]);
    let fields = fx.blk.with(&[
        ("c", 0),
        ("j", 0),
        ("d", 0),
        ("fvs", enil),
        ("ws", enil),
        ("acc", acc),
    ]);
    fx.rows.row("np-generator-minorihs-nil", &fields);
    fx.rows.reject(
        &m,
        "the IH list is not empty",
        Expect::Air(air_of(&m, "np-generator-minorihs-nil")),
        "a non-empty start",
    );
}

#[test]
fn minorihs_ord() {
    let m = Mutations::new();
    let mut fx = corpus_block(|g| g.n_p == 1 && g.cls.len() == 1 && g.cls[0].n_idx == 0);
    let j = (0..fx.g.ctors[0].len())
        .find(|&j| fx.g.ctors[0][j].kinds.contains(&ClassField::Ordinary))
        .unwrap();
    fx.minor_ty(0, j, 3);
    fx.rows.accept(&m);
    // Rejected: an ordinary row at `succ`'s recursive field.
    let mut fx = nat_like();
    fx.minor_ty(0, 1, 2);
    fx.rows.remove("np-generator-minorty", 0);
    let rec = fx.rows.remove("np-generator-minorihs-rec", 0);
    let mut fields: Vec<(&str, u64)> = ["block", "first", "c", "j", "d", "fvs", "ws", "i", "acc"]
        .iter()
        .map(|&name| match rec.fields[name] {
            vlean_cert::Field::Integer(v) => (name, v),
            _ => unreachable!(),
        })
        .collect();
    fields.extend([("kt", 0), ("ktele", 0)]);
    fx.rows.row("np-generator-minorihs-ord", &fields);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpKind"),
        Expect::Bus(Bus::NpKind),
        "an ordinary row at a recursive field",
    );
}

#[test]
fn minorihs_rec() {
    let m = Mutations::new();
    let mut fx = nat_like();
    let x = fx.g.ctors[0][1].clone();
    let (fvs, _) = ce::open_pis_at_fvars(x.n_f, &x.ty_d, 2).unwrap();
    let ws = ce::target_pi_doms_with(&fvs, &x.ty_n).unwrap();
    fx.minor_ihs(0, 1, 2, &fvs, &ws);
    fx.rows.accept(&m);
    // Rejected: the IH list extended by another IH.
    let other = fx.rows.exprs(&[]);
    fx.rows.set("np-generator-minorihs-rec", 0, "acc2", other);
    fx.rows.reject(
        &m,
        "the IH list is not the extended list",
        Expect::Air(air_of(&m, "np-generator-minorihs-rec")),
        "another IH list",
    );
}

/// On every corpus block, every class's motive type and every constructor's minor premise type
/// at its prefix depth (`nP + s`) are con-leche's `ClassGen.motiveTy` and `ClassGen.minorTy`
/// (through `major`, `ihParts` and the IH list), and both checkers accept the derivations.
#[test]
fn prefix_types_agree_with_conleche() {
    let m = Mutations::new();
    for g in corpus_gens() {
        let mut fx = fixture(&g);
        for (s, slot) in fx.slots().into_iter().enumerate() {
            let d = fx.g.n_p + s as u64;
            match slot {
                Slot::Motive(c) => {
                    fx.motive_ty(c as usize, d);
                }
                Slot::Minor(c, name, _) => {
                    let j = fx.g.ctors[c as usize]
                        .iter()
                        .position(|x| x.cv.name == name)
                        .unwrap();
                    fx.minor_ty(c as usize, j, d);
                }
            }
        }
        fx.rows.accept(&m);
    }
}

// K74: prefixBinders.

impl Fx {
    /// The fields `pre`, `pvars` of `NpGenHdr(K, pre, pvars)`, stated by hand with `pre` the
    /// generator's prefix (`g.pre`); returns them and `pre`'s entries.
    fn gen_hdr(&mut self) -> (Vec<(&'static str, u64)>, Vec<u64>) {
        let (n_p, pre) = (self.g.n_p, self.g.pre.clone());
        let (pre_id, pre_ids) = store_all(&mut self.rows, &pre);
        let pvars: Vec<Cl> = (0..pre.len() as u64)
            .map(|i| match i < n_p {
                true => self.g.params[i as usize].clone(),
                false => self.g.slot_var(i - n_p),
            })
            .collect();
        let (pvars_id, _) = store_all(&mut self.rows, &pvars);
        self.blk
            .assume(&mut self.rows, Bus::NpGenHdr, &[pre_id, pvars_id]);
        (vec![("pre", pre_id), ("pvars", pvars_id)], pre_ids)
    }

    /// Add the `prefind` row at generator entry `j` of class `c` for the name `ctor`, its result
    /// `x` (`hit` when `j = x`).
    fn prefind_row(&mut self, c: usize, j: usize, ctor: u64, x: usize) {
        let mut entry = self.gen_ctor(c, j);
        let slot = entry.remove(0).1;
        let mut fields = self
            .blk
            .with(&[("c", c as u64), ("ctor", ctor), ("j", j as u64)]);
        fields.extend(entry);
        if j == x {
            self.rows.row("np-generator-prefind-hit", &fields);
        } else {
            fields.extend([("slot", slot), ("x", x as u64)]);
            self.rows.row("np-generator-prefind-miss", &fields);
        }
    }

    /// Add the rows deriving `NpPreFind(K, c, ctor, 0)`; return the constructor found.
    fn prefind(&mut self, c: usize, ctor: u64) -> usize {
        let x = self.g.ctors[c]
            .iter()
            .position(|x| x.cv.name == ctor)
            .expect("a constructor of that name");
        for j in (0..=x).rev() {
            self.prefind_row(c, j, ctor, x);
        }
        x
    }

    /// State `NpDropL(pre, nP, sb)` (family `tele`); return `sb` and its entries.
    fn slot_binders(&mut self, pre_ids: &[u64]) -> (u64, Vec<u64>) {
        let pre = self.rows.exprs(pre_ids);
        let sb_ids = pre_ids[self.g.n_p as usize..].to_vec();
        let sb = self.rows.exprs(&sb_ids);
        self.rows.assume(Bus::NpDropL, &[pre, self.g.n_p, sb]);
        (sb, sb_ids)
    }

    /// Add the row deriving `NpPreOk(K, s)` (slot binder `s`) and the rows it reads. The knobs:
    /// `pre-depth` derives the binder at depth `nP + s + 1`; `pre-x` takes the minor premise's
    /// type at the class's other constructor.
    fn pre_entry(&mut self, s: usize) {
        let (gen_hdr, pre_ids) = self.gen_hdr();
        let (sb, sb_ids) = self.slot_binders(&pre_ids);
        let mut fields = self.blk.key();
        fields.extend(gen_hdr);
        let slot = self.slots()[s].clone();
        slot.assume(&mut self.rows, &self.blk, s as u64, self.unused);
        fields.extend([("s", s as u64), ("sb", sb)]);
        fields.extend(slot.fields(&mut self.rows, self.unused));
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        let d = self.g.n_p + s as u64 + skew("pre-depth");
        let (rule, out) = match slot {
            Slot::Motive(_) => {
                let (mp, ids) = self.mot_pos(s);
                fields.push(("mp", mp));
                ("np-generator-pre-motive", self.motive_ty(ids.len(), d))
            }
            Slot::Minor(c, ctor, _) => {
                let x = self.prefind(c as usize, ctor);
                let n = self.g.ctors[c as usize].len();
                let y = (x + skew("pre-x") as usize) % n;
                fields.push(("x", y as u64));
                ("np-generator-pre-minor", self.minor_ty(c as usize, y, d))
            }
        };
        let out = store(&mut self.rows, &out);
        honest_eq!(out, sb_ids[s], "slot binder {s}");
        get(&mut self.rows, &sb_ids, s);
        fields.push(("out", out));
        self.rows.row(rule, &fields);
    }

    /// Add the rows deriving `NpPreAll(K, nSlots)`.
    fn pre_all(&mut self) {
        let key = self.blk.key();
        self.rows.row("np-generator-preall-nil", &key);
        for s in 0..self.g.slots.len() {
            self.pre_entry(s);
            let fields = [&key[..], &[("i", s as u64)]].concat();
            self.rows.row("np-generator-preall-step", &fields);
        }
    }
}

#[test]
fn pre_motive() {
    let m = Mutations::new();
    let mut fx = mutual_recs();
    fx.pre_entry(1);
    fx.rows.accept(&m);
    // Rejected: another slot entry (a minor premise's).
    let mut fx = nat_like();
    fx.pre_entry(0);
    fx.rows.set("np-generator-pre-motive", 0, "n_ihs", 1);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpSlot"),
        Expect::Bus(Bus::NpSlot),
        "another slot entry",
    );
    // Rejected: the motive type at another depth than `nP + s`.
    let mut fx = mutual_recs();
    with_knob("pre-depth", || fx.pre_entry(1));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMotiveTy"),
        Expect::Bus(Bus::NpMotiveTy),
        "another depth",
    );
    // Rejected: the earlier motives read as another list (of the same length).
    let mut fx = mutual_recs();
    assert!(matches!(fx.slots()[1], Slot::Motive(1)));
    fx.pre_entry(1);
    let other = fx.rows.bvar(5);
    let mp = fx.rows.exprs(&[other]);
    fx.rows.set("np-generator-pre-motive", 0, "mp", mp);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMotPos"),
        Expect::Bus(Bus::NpMotPos),
        "another motive count",
    );
    // Rejected: the binder is not the slot binders' entry `s`.
    let mut fx = mutual_recs();
    fx.g.pre[fx.g.n_p as usize + 1] = ce::sort0();
    with_knob("unchecked-pre", || fx.pre_entry(1));
    fx.rows.reject(
        &m,
        "missing structural premise Get",
        Expect::Bus(Bus::Get),
        "another entry",
    );
}

#[test]
fn pre_minor() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.pre_entry(2);
    fx.rows.accept(&m);
    // Rejected: the minor premise read at another slot entry.
    let mut fx = nat_like();
    fx.pre_entry(2);
    fx.rows.set("np-generator-pre-minor", 0, "n_ihs", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpSlot"),
        Expect::Bus(Bus::NpSlot),
        "another slot entry",
    );
    // Rejected: the minor premise type at another depth than `nP + s`.
    let mut fx = nat_like();
    with_knob("pre-depth", || fx.pre_entry(2));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMinorTy"),
        Expect::Bus(Bus::NpMinorTy),
        "another depth",
    );
    // Rejected: the type of another constructor than the one `find?` gives (the slot binder
    // stated as that type).
    let mut fx = nat_like();
    let zero = fx.g.ctors[0][0].clone();
    fx.g.pre[2] = fx.g.minor_ty(0, &zero, 2).unwrap();
    with_knob("pre-x", || fx.pre_entry(2));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpPreFind"),
        Expect::Bus(Bus::NpPreFind),
        "another constructor",
    );
    // Rejected: the binder is not the slot binders' entry `s`.
    let mut fx = nat_like();
    fx.g.pre[2] = ce::sort0();
    with_knob("unchecked-pre", || fx.pre_entry(2));
    fx.rows.reject(
        &m,
        "missing structural premise Get",
        Expect::Bus(Bus::Get),
        "another entry",
    );
}

#[test]
fn prefind_hit() {
    let m = Mutations::new();
    let mut fx = nat_like();
    let succ = fx.g.ctors[0][1].cv.name;
    assert_eq!(fx.prefind(0, succ), 1);
    fx.rows.accept(&m);
    // Rejected: a hit at `zero` for `succ`.
    let mut fx = nat_like();
    fx.prefind_row(0, 0, succ, 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpGenCtor"),
        Expect::Bus(Bus::NpGenCtor),
        "a hit at another constructor",
    );
}

#[test]
fn prefind_miss() {
    let m = Mutations::new();
    let mut fx = nat_like();
    let succ = fx.g.ctors[0][1].cv.name;
    fx.prefind(0, succ);
    fx.rows.accept(&m);
    // Rejected: with both entries named `zero`, a miss at the first one.
    let mut fx = nat_like();
    let zero = fx.g.ctors[0][0].cv.name;
    fx.g.ctors[0][1].cv.name = zero;
    fx.prefind_row(0, 1, zero, 1);
    fx.prefind_row(0, 0, zero, 1);
    fx.rows.reject(
        &m,
        "prefind-miss at the constructor",
        Expect::Air(air_of(&m, "np-generator-prefind-miss")),
        "a miss at the hit",
    );
}

#[test]
fn preall_nil() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.pre_all();
    fx.rows.accept(&m);
    // Rejected: the chain started at entry 1.
    let mut fx = nat_like();
    fx.pre_entry(1);
    let fields = [&fx.blk.key()[..], &[("i", 1)]].concat();
    fx.rows.row("np-generator-preall-step", &fields);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpPreAll"),
        Expect::Bus(Bus::NpPreAll),
        "a chain without its start",
    );
}

#[test]
fn preall_step() {
    let m = Mutations::new();
    let mut fx = nat_like();
    fx.pre_all();
    fx.rows.accept(&m);
    // Rejected: the motive's entry unchecked.
    fx.rows.remove("np-generator-pre-motive", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpPreOk"),
        Expect::Bus(Bus::NpPreOk),
        "an unchecked entry",
    );
}

/// On every corpus block, `NpPreAll(K, nSlots)` holds of the slot binders of the prefix con-leche's
/// `ClassGen.prefixBinders` computes; with one slot binder replaced, the entry's row is refused.
#[test]
fn prefix_agrees_with_conleche() {
    let m = Mutations::new();
    for (b, g) in corpus_gens().iter().enumerate() {
        let mut fx = fixture(g);
        assert_eq!(fx.g.pre.len() as u64, fx.g.n_p + fx.g.slots.len() as u64);
        fx.pre_all();
        fx.rows.accept(&m);
        if b % 4 == 0 {
            let mut fx = fixture(g);
            fx.g.pre[fx.g.n_p as usize] = ce::sort0();
            with_knob("unchecked-pre", || fx.pre_entry(0));
            fx.rows.reject(
                &m,
                "missing structural premise Get",
                Expect::Bus(Bus::Get),
                &format!("block {b}"),
            );
        }
    }
}

// K75–K79: the generated recursor type, the callee recursor and the generated rule; the
// generator input's closure (`pubGenWithData`).

/// The corpus blocks with their recursor reading: con-leche's generator input (`pre` as the real
/// con-leche computed it), and per recursor `r` its class `recCls[r]` and generated constant
/// `cvGs[r]` (the `classRecOf` cases' arguments).
fn corpus_recs() -> Vec<(ClassGen, Vec<(u64, ConstantVal)>)> {
    let text = include_str!("../../../../../vlean-conleche/tests/fixtures/corpus.sexp");
    let mut defs = HashMap::new();
    let mut cases = Vec::new();
    for line in text.lines() {
        if line.starts_with("(def ") {
            let Sx::F(v) = parse(line) else { panic!() };
            let Sx::A(id) = &v[1] else { panic!() };
            defs.insert(id.clone(), v[2].clone());
        } else if line.starts_with("(case K79 classRecOf ") {
            cases.push(parse(line));
        }
    }
    let dec = Dec { defs: &defs };
    let mut seen = Vec::new();
    let mut out = Vec::new();
    for case in cases {
        let Sx::F(v) = case else { panic!() };
        let Sx::F(args) = &v[3] else { panic!() };
        let Sx::F(cvgs) = &args[2] else { panic!() };
        let Sx::A(id) = &cvgs[1] else { panic!() };
        if seen.contains(id) {
            continue;
        }
        seen.push(id.clone());
        let block = id
            .strip_suffix("_cvgs")
            .expect("a generated constants list");
        let g = dec.gen(&defs[&format!("gen_{block}")]);
        assert_eq!(g.prefix_binders(), Some(g.pre.clone()), "block {block}");
        let rec_cls = dec.list(&args[1], |d, x| d.nat(x));
        let cvgs = dec.list(&args[2], |d, x| d.cv(x));
        assert_eq!(rec_cls.len(), cvgs.len());
        out.push((g, rec_cls.into_iter().zip(cvgs).collect()));
    }
    assert_eq!(out.len(), 14);
    out
}

/// `l` with every maximal sub-level equal to `us[i]` replaced by `param i` (first match).
fn generalize_level(l: &ClLevel, us: &[ClLevel]) -> ClLevel {
    if let Some(i) = us.iter().position(|u| u == l) {
        return ClLevel::Param(i as u64);
    }
    match l {
        ClLevel::Succ(a) => cl_level::succ(generalize_level(a, us)),
        ClLevel::Max(a, b) => cl_level::max(generalize_level(a, us), generalize_level(b, us)),
        ClLevel::IMax(a, b) => cl_level::imax(generalize_level(a, us), generalize_level(b, us)),
        _ => l.clone(),
    }
}

/// Every level of `e` mapped by `f`.
fn map_levels(e: &Cl, f: &dyn Fn(&ClLevel) -> ClLevel) -> Cl {
    match e {
        Cl::FVar(i, ty) => ce::fvar(*i, map_levels(ty, f)),
        Cl::Sort(l) => ce::sort(f(l)),
        Cl::Const(n, us) => ce::cnst(*n, us.iter().map(f).collect()),
        Cl::App(a, b) => ce::app(map_levels(a, f), map_levels(b, f)),
        Cl::Lam(t, b) => ce::lam(map_levels(t, f), map_levels(b, f)),
        Cl::ForallE(t, b) => ce::pi(map_levels(t, f), map_levels(b, f)),
        Cl::LetE(t, x, b) => ce::let_e(map_levels(t, f), map_levels(x, f), map_levels(b, f)),
        Cl::Proj(s, i, t) => ce::proj(*s, *i, map_levels(t, f)),
        _ => e.clone(),
    }
}

/// `e` with every level equal to `us[i]` replaced by `param i`: a raw type that
/// `instantiateLevelParams` at `us` maps back to `e`.
fn generalize(e: &Cl, us: &[ClLevel]) -> Cl {
    map_levels(e, &|l| generalize_level(l, us))
}

/// The level `l` with `zero` replaced by `param u`.
fn lift_zero(l: &ClLevel, u: u64) -> ClLevel {
    match l {
        ClLevel::Zero => ClLevel::Param(u),
        ClLevel::Succ(a) => cl_level::succ(lift_zero(a, u)),
        ClLevel::Max(a, b) => cl_level::max(lift_zero(a, u), lift_zero(b, u)),
        ClLevel::IMax(a, b) => cl_level::imax(lift_zero(a, u), lift_zero(b, u)),
        _ => l.clone(),
    }
}

/// A level-polymorphic variant of a corpus block with outside classes: the block's universe
/// `zero` becomes a new block level parameter `u` everywhere in the generator input (so an outside
/// family is used at `param u` and its constructors' and former's level instantiation substitutes
/// a parameter), the outside constructors' raw types kept, the prefix recomputed by the mirror,
/// and `u` appended to each recursor's level parameters.
fn poly(g: &ClassGen, recs: &[(u64, ConstantVal)]) -> (ClassGen, Vec<(u64, ConstantVal)>) {
    let u = 1 + recs
        .iter()
        .flat_map(|(_, cv)| cv.level_params.iter().copied())
        .max()
        .unwrap_or(0);
    let f = |l: &ClLevel| lift_zero(l, u);
    let ex = |e: &Cl| map_levels(e, &f);
    let exs = |es: &[Cl]| es.iter().map(ex).collect::<Vec<_>>();
    let mut q = g.clone();
    q.params = exs(&g.params);
    for m in &mut q.cls {
        m.lvls = m.lvls.iter().map(f).collect();
        m.ds = exs(&m.ds);
        m.pfvs = exs(&m.pfvs);
        if m.member.is_some() {
            for (cv, _) in &mut m.ctors {
                cv.ty = ex(&cv.ty);
            }
        }
    }
    q.former_tys = exs(&g.former_tys);
    for sl in &mut q.slots {
        if let ClassSlot::Motive(k) = sl {
            k.lvls = k.lvls.iter().map(f).collect();
            k.ds = exs(&k.ds);
        }
    }
    for xs in &mut q.ctors {
        for x in xs {
            x.ty_d = ex(&x.ty_d);
            x.ty_n = ex(&x.ty_n);
        }
    }
    q.pre = q
        .prefix_binders()
        .expect("the variant's prefix is generated");
    let recs = recs
        .iter()
        .map(|(c, cv)| {
            let mut cv = cv.clone();
            cv.ty = ex(&cv.ty);
            cv.level_params.push(u);
            (*c, cv)
        })
        .collect();
    (q, recs)
}

/// The corpus block whose generator input satisfies `pred`, with its recursors.
fn rec_block(pred: impl Fn(&ClassGen) -> bool) -> Fx {
    let blocks = corpus_recs();
    let (g, recs) = blocks
        .iter()
        .find(|(g, _)| pred(g))
        .expect("a corpus block");
    fixture_recs(g, recs)
}

/// The Nat-like block with its recursor.
fn nat_recs() -> Fx {
    rec_block(|g| g.n_p == 0 && g.cls.len() == 1 && g.ctors[0].len() == 2)
}

/// The block `L` (one parameter) with its recursor.
fn with_param_recs() -> Fx {
    rec_block(|g| g.n_p == 1 && g.cls.len() == 1 && g.cls[0].n_idx == 0)
}

/// A mutual block (two member classes, a recursor each).
fn mutual_recs() -> Fx {
    rec_block(|g| g.cls.len() == 2 && g.cls.iter().all(|m| m.member.is_some()))
}

impl Fx {
    /// The level arguments `cvR.levelParams.map .param` of recursor `r`.
    fn rlvls(&self, r: usize) -> Vec<ClLevel> {
        let ps = &self.recs[r].1.level_params;
        ps.iter().map(|&p| ClLevel::Param(p)).collect()
    }

    /// The prefix variables `pvars` of `NpGenHdr` (parameters, then the slot variables).
    fn pvars(&self) -> Vec<Cl> {
        let n_p = self.g.n_p;
        (0..self.g.pre.len() as u64)
            .map(|i| match i < n_p {
                true => self.g.params[i as usize].clone(),
                false => self.g.slot_var(i - n_p),
            })
            .collect()
    }

    /// State `NpCloseL(ds, 0, i, body) = closeLams ds i body` (family `shift`); return it.
    fn close_l(&mut self, ds: &[Cl], i: u64, body: &Cl) -> (u64, Cl) {
        let out = ce::close_lams(ds, i, body);
        let (did, _) = store_all(&mut self.rows, ds);
        let (bid, oid) = (store(&mut self.rows, body), store(&mut self.rows, &out));
        let bus = if knob("close-swap") {
            Bus::NpCloseT
        } else {
            Bus::NpCloseL
        };
        self.rows.assume(bus, &[did, 0, i, bid, oid]);
        (oid, out)
    }

    /// Add the row deriving `NpGenRecTy(K, c)` and the rows it reads; return the type, checked
    /// against the mirror's `classGenRecTy`.
    fn rec_type(&mut self, c: usize) -> Cl {
        let (gen_hdr, pre_ids) = self.gen_hdr();
        let r_p = pre_ids.len() as u64;
        let (ifs, maj) = self.major(c, r_p);
        let t = ce::fvar(r_p + ifs.len() as u64, maj.clone());
        let (ifs_id, if_ids) = store_all(&mut self.rows, &ifs);
        let (maj_id, t_id) = (store(&mut self.rows, &maj), store(&mut self.rows, &t));
        let idoms = self.fvtype(&ifs);
        let idom_ids: Vec<u64> = ifs
            .iter()
            .map(|v| store(&mut self.rows, &cg::class_binder(v)))
            .collect();
        let (_, _, pdoms) = concat(&mut self.rows, &pre_ids, &idom_ids);
        let doms = self
            .rows
            .exprs(&[pre_ids.clone(), idom_ids, vec![maj_id]].concat());
        let marg_ids = [if_ids, vec![t_id]].concat();
        let margs = self.rows.exprs(&marg_ids);
        let (mv, mot) = self.mot_var(c as u64);
        let body = apps(&mut self.rows, mv, &marg_ids);
        let mut doms_cl = self.g.pre.clone();
        doms_cl.extend(ifs.iter().map(cg::class_binder));
        doms_cl.push(maj);
        let mut args = ifs;
        args.push(t);
        let body_cl = ce::mk_app_n(self.mot_var_cl(c as u64), &args);
        assert_eq!(store(&mut self.rows, &body_cl), body);
        let (out, out_cl) = self.close_t(&doms_cl, 0, &body_cl);
        let mut fields = self.blk.with(&[("c", c as u64)]);
        fields.extend(gen_hdr);
        fields.extend([
            ("ifs", ifs_id),
            ("maj", maj_id),
            ("t", t_id),
            ("idoms", idoms),
            ("pdoms", pdoms),
            ("doms", doms),
            ("margs", margs),
            ("body", body),
            ("out", out),
        ]);
        fields.extend(self.map_arrays());
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        fields.extend(mot);
        self.rows.row("np-generator-rectype", &fields);
        let expected = cg::class_gen_rec_ty(&self.g, c as u64);
        honest_eq!(Some(out_cl.clone()), expected, "recursor type of class {c}");
        out_cl
    }

    /// State the recursor entry `NpRecE(K, r, …)` (family `header`) of recursor `r`, its type and
    /// generated type the generated constant's; return its fields.
    fn rec_e(&mut self, r: usize) -> Vec<(&'static str, u64)> {
        let (cls, cv) = self.recs[r].clone();
        let m = &self.g.cls[cls as usize];
        let tgt = m.member.unwrap_or(self.members.len() as u64);
        let (n_idx, n_rules) = (m.n_idx, m.ctors.len() as u64);
        let ty = store(&mut self.rows, &cv.ty);
        let entry = [r as u64, cv.name, n_idx, tgt, n_rules, ty, cls, ty];
        self.blk.assume(&mut self.rows, Bus::NpRecE, &entry);
        vec![
            ("slot", cv.name),
            ("n_idx", n_idx),
            ("tgt", tgt),
            ("n_rules", n_rules),
            ("rty", ty),
            ("gty", ty),
        ]
    }

    /// Add the rows of `classRecOf`'s walk for class `t`; return the recursor's name (`NpRecOf`),
    /// or `None` when no recursor is at class `t` (no `recof` row), checked against the mirror.
    fn rec_of(&mut self, t: u64) -> Option<u64> {
        let rec_cls: Vec<u64> = self.recs.iter().map(|r| r.0).collect();
        let cvgs: Vec<ConstantVal> = self.recs.iter().map(|r| r.1.clone()).collect();
        let expected = cg::class_rec_of(&rec_cls, &cvgs, t);
        let key = self.blk.with(&[("t", t)]);
        self.rows.row("np-generator-recofscan-nil", &key);
        for (r, &cls) in rec_cls.iter().enumerate() {
            let mut fields = [&key[..], &[("r", r as u64)]].concat();
            fields.extend(self.rec_e(r));
            if cls == t {
                self.rows.row("np-generator-recof", &fields);
                assert_eq!(expected, Some(cvgs[r].name), "the recursor of class {t}");
                return expected;
            }
            fields.push(("cls", cls));
            self.rows.row("np-generator-recofscan-miss", &fields);
        }
        assert_eq!(expected, None, "no recursor at class {t}");
        None
    }

    /// Add the rows deriving `NpRuleIhs(K, c, j, rlvls, fvs, ws, pvars, i)` for every field
    /// `i ≤ nF`; return the IH list and whether every callee has a recursor, or `None` when one
    /// has none (`recOf t = none`). With `forge`, such a callee is named by its class's inductive
    /// and the rows are added anyway.
    fn rule_ihs(
        &mut self,
        (c, j): (usize, usize),
        rlvls: &[ClLevel],
        (fvs, ws): (&[Cl], &[Cl]),
        forge: bool,
    ) -> Option<(Vec<Cl>, bool)> {
        let x = self.g.ctors[c][j].clone();
        let (gen_hdr, pre_ids) = self.gen_hdr();
        let mut pvars_cl = self.pvars();
        if knob("pvars") {
            pvars_cl.reverse();
        }
        let (pvars, pvar_ids) = store_all(&mut self.rows, &pvars_cl);
        honest_eq!(gen_hdr[1], ("pvars", pvars));
        let rl = levels(&mut self.rows, rlvls);
        let (fvs_id, fv_ids) = store_all(&mut self.rows, fvs);
        let (ws_id, w_ids) = store_all(&mut self.rows, ws);
        let key = self.blk.with(&[
            ("c", c as u64),
            ("j", j as u64),
            ("rlvls", rl),
            ("fvs", fvs_id),
            ("ws", ws_id),
            ("pvars", pvars),
        ]);
        let nil = self.rows.exprs(&[]);
        let fields = [&key[..], &[("acc", nil)]].concat();
        self.rows.row("np-generator-ruleihs-nil", &fields);
        let e = pre_ids.len() as u64 + x.n_f;
        let (mut acc, mut acc_ids, mut found) = (Vec::new(), Vec::new(), true);
        for i in 0..x.n_f as usize {
            let (code, t, tele) = kind_code(&x.kinds[i]);
            let kind = [c as u64, j as u64, i as u64, code, t, tele];
            self.blk.assume(&mut self.rows, Bus::NpKind, &kind);
            let acc_id = self.rows.exprs(&acc_ids);
            let mut fields = [&key[..], &[("i", i as u64), ("acc", acc_id)]].concat();
            if code == 0 {
                fields.extend([("kt", t), ("ktele", tele)]);
                self.rows.row("np-generator-ruleihs-ord", &fields);
                continue;
            }
            fields.extend([("t", t), ("tele", tele)]);
            fields.extend(self.gen_ctor(c, j));
            fields.extend([("pre", gen_hdr[0].1), ("hpvars", gen_hdr[1].1)]);
            get(&mut self.rows, &w_ids, i);
            get(&mut self.rows, &fv_ids, i);
            let (xs, idx) = self.ih_parts(t as usize, tele, &ws[i], e + skew("ih-depth"));
            let rslot = match self.rec_of(t) {
                Some(rslot) => rslot,
                None if forge => {
                    found = false;
                    self.g.cls[t as usize].ind
                }
                None => return None,
            };
            let (xs_id, xs_ids) = store_all(&mut self.rows, &xs);
            let (idx_id, idx_ids) = store_all(&mut self.rows, &idx);
            let xdoms = self.fvtype(&xs);
            let fx = apps(&mut self.rows, fv_ids[i], &xs_ids);
            let (_, _, pargs) = concat(&mut self.rows, &pvar_ids, &idx_ids);
            let carg_ids = [pvar_ids.clone(), idx_ids, vec![fx]].concat();
            let cargs = self.rows.exprs(&carg_ids);
            let head = self.rows.cnst(rslot, rl);
            let body = apps(&mut self.rows, head, &carg_ids);
            let mut args = [pvars_cl.clone(), idx].concat();
            args.push(ce::mk_app_n(fvs[i].clone(), &xs));
            let body_cl = ce::mk_app_n(ce::cnst(rslot, rlvls.to_vec()), &args);
            assert_eq!(store(&mut self.rows, &body_cl), body);
            let doms: Vec<Cl> = xs.iter().map(cg::class_binder).collect();
            let (ih, ih_cl) = self.close_l(&doms, e, &body_cl);
            acc.push(ih_cl);
            acc_ids.push(ih);
            let acc2 = self.rows.exprs(&acc_ids);
            fields.extend([
                ("w", w_ids[i]),
                ("f", fv_ids[i]),
                ("xs", xs_id),
                ("idx", idx_id),
                ("rslot", rslot),
                ("xdoms", xdoms),
                ("fx", fx),
                ("pargs", pargs),
                ("cargs", cargs),
                ("head", head),
                ("body", body),
                ("ih", ih),
                ("acc2", acc2),
            ]);
            fields.extend(self.map_arrays());
            self.rows.row("np-generator-ruleihs-rec", &fields);
        }
        Some((acc, found))
    }

    /// Add the row deriving `NpGenRule(K, c, j, rlvls)` and the rows it reads; return the rule,
    /// checked against the mirror's `classGenRule` (`None` with it when a callee has no
    /// recursor; with `forge` the rows are added anyway, see [`Fx::rule_ihs`]).
    fn gen_rule(&mut self, c: usize, j: usize, rlvls: &[ClLevel], forge: bool) -> Option<Cl> {
        self.gen_rule_at(c, j, rlvls, forge, None)
    }

    /// [`Fx::gen_rule`], with the minor premise's slot `at` in place of the first hit (then not
    /// checked against the mirror).
    fn gen_rule_at(
        &mut self,
        c: usize,
        j: usize,
        rlvls: &[ClLevel],
        forge: bool,
        at: Option<usize>,
    ) -> Option<Cl> {
        let x = self.g.ctors[c][j].clone();
        let rec_cls: Vec<u64> = self.recs.iter().map(|r| r.0).collect();
        let cvgs: Vec<ConstantVal> = self.recs.iter().map(|r| r.1.clone()).collect();
        let rec_of = |t| cg::class_rec_of(&rec_cls, &cvgs, t);
        let expected = cg::class_gen_rule(&self.g, &rec_of, rlvls, c as u64, &x);
        let (gen_hdr, pre_ids) = self.gen_hdr();
        let r_p = pre_ids.len() as u64;
        let slots = self.slots();
        let rs = slots
            .iter()
            .position(
                |sl| matches!(sl, Slot::Minor(c2, n, _) if *c2 == c as u64 && *n == x.cv.name),
            )
            .unwrap();
        let rs = at.unwrap_or(rs);
        scan(
            &mut self.rows,
            &self.blk,
            &slots,
            c as u64,
            x.cv.name,
            self.unused,
        );
        let mut entry = slots[rs].fields(&mut self.rows, self.unused);
        entry.truncate(4);
        let (fvs, _, [fvs_id, obody]) = self.open(&x.ty_d, x.n_f, r_p);
        let ws = ce::target_pi_doms_with(&fvs, &x.ty_n).expect("the datum's domains");
        let rest = ce::inst_pis_with(&fvs, &x.ty_n).expect("the datum instantiates");
        let (ws_id, _) = store_all(&mut self.rows, &ws);
        let (ty_n, rest_id) = (store(&mut self.rows, &x.ty_n), store(&mut self.rows, &rest));
        self.rows
            .assume(Bus::NpPiDomsWith, &[fvs_id, ty_n, ws_id, rest_id]);
        let Some((ihs, found)) = self.rule_ihs((c, j), rlvls, (&fvs, &ws), forge) else {
            honest_eq!(expected, None, "rule of class {c} constructor {j}");
            return None;
        };
        let (acc_id, acc_ids) = store_all(&mut self.rows, &ihs);
        let fv_ids: Vec<u64> = fvs.iter().map(|e| store(&mut self.rows, e)).collect();
        let fdoms = self.fvtype(&fvs);
        let fdom_ids: Vec<u64> = fvs
            .iter()
            .map(|v| store(&mut self.rows, &cg::class_binder(v)))
            .collect();
        let (_, _, doms) = concat(&mut self.rows, &pre_ids, &fdom_ids);
        let z = self.rows.zero();
        let sz = self.rows.sort(z);
        let sv = self.rows.fvar(self.g.n_p + rs as u64 + skew("slotvar"), sz);
        let (_, _, args) = concat(&mut self.rows, &fv_ids, &acc_ids);
        let body = apps(&mut self.rows, sv, &[fv_ids, acc_ids].concat());
        let mut doms_cl = self.g.pre.clone();
        doms_cl.extend(fvs.iter().map(cg::class_binder));
        let sv_cl = ce::fvar(self.g.n_p + rs as u64 + skew("slotvar"), ce::sort0());
        let body_cl = ce::mk_app_n(sv_cl, &[fvs, ihs].concat());
        assert_eq!(store(&mut self.rows, &body_cl), body);
        let (out, out_cl) = self.close_l(&doms_cl, 0, &body_cl);
        let rl = levels(&mut self.rows, rlvls);
        let mut fields = self
            .blk
            .with(&[("c", c as u64), ("j", j as u64), ("rlvls", rl)]);
        fields.extend(self.gen_ctor(c, j));
        fields.extend(gen_hdr);
        fields.push(("rs", rs as u64));
        fields.extend(entry);
        fields.extend([
            ("fvs", fvs_id),
            ("obody", obody),
            ("ws", ws_id),
            ("rest", rest_id),
            ("acc", acc_id),
            ("fdoms", fdoms),
            ("doms", doms),
            ("sv", sv),
            ("sz", sz),
            ("z", z),
            ("args", args),
            ("body", body),
            ("out", out),
        ]);
        fields.extend(self.map_arrays());
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        self.rows.row("np-generator-rule", &fields);
        let got = found.then_some(out_cl);
        if at.is_none() {
            honest_eq!(got, expected, "rule of class {c} constructor {j}");
        }
        got
    }
}

impl Fx {
    /// Add the row deriving `NpFormerTy(K, c)` (`pubFormerTy`): a member's shape type, or an
    /// outside class's source view type at the class's levels. The view entry's raw type is the
    /// former type with each of the class's levels `lvls[i]` replaced by `param i` (arity
    /// `|lvls|`), so `NpLInst(raw, lvls)` substitutes them back (the knob `linst`: at no levels).
    fn former_ty_row(&mut self, c: usize) {
        let m = self.g.cls[c].clone();
        let ft = self.g.former_tys[c].clone();
        let ft_id = store(&mut self.rows, &ft);
        let n_ctors = m.ctors.len() as u64;
        let mut fields = self.blk.with(&[("c", c as u64)]);
        fields.extend(self.cls(c));
        if let Some(t) = m.member {
            let mem = [t, m.ind, m.n_idx, n_ctors, ft_id, ft_id];
            self.blk.assume(&mut self.rows, Bus::NpMem, &mem);
            fields.extend([
                ("t", t),
                ("mslot", m.ind),
                ("m_n_idx", m.n_idx),
                ("m_n_ctors", n_ctors),
                ("mtype", ft_id),
            ]);
            self.rows.row("np-generator-formerty-member", &fields);
            return;
        }
        let arity = m.lvls.len() as u64;
        let ks: Vec<Name> = (0..arity).collect();
        let raw = generalize(&ft, &m.lvls);
        assert_eq!(ce::instantiate_level_params(&ks, &m.lvls, &raw), ft);
        let raw_id = store(&mut self.rows, &raw);
        let enil = self.rows.exprs(&[]);
        let view = [0, m.ind, arity, raw_id, m.n_pc, m.n_idx, enil, enil];
        self.blk.assume(&mut self.rows, Bus::NpViewInd, &view);
        let (pi, pn) = pi_all(&mut self.rows, &raw);
        let lvls = match knob("linst") {
            false => levels(&mut self.rows, &m.lvls),
            true => self.rows.levels(&[]),
        };
        self.rows.assume(Bus::NpLInst, &[raw_id, lvls, ft_id]);
        fields.extend([
            ("arity", arity),
            ("vtype", raw_id),
            ("nparams", m.n_pc),
            ("v_n_idx", m.n_idx),
            ("all", enil),
            ("ctors", enil),
            ("pn", pn),
        ]);
        fields.extend(pi);
        self.rows.row("np-generator-formerty-outside", &fields);
    }

    /// Add the rows deriving `NpGen(K)`: the classes as a suffix, each with its former type and
    /// constructors (`genstep`), the slot binders (`NpPreAll`), the prefix's `++`, and
    /// `NpClasses` stated by hand (family `classes`).
    fn gen(&mut self) {
        let key = self.blk.key();
        let nil = [&key[..], &self.blk.hdr_fields(&mut self.rows)].concat();
        self.rows.row("np-generator-genstep-nil", &nil);
        for c in (0..self.g.cls.len()).rev() {
            self.former_ty_row(c);
            self.ctorgenall(c);
            let fields = [&key[..], &[("c", c as u64)]].concat();
            self.rows.row("np-generator-genstep-step", &fields);
        }
        self.pre_all();
        if !knob("no-classes") {
            self.blk.assume(&mut self.rows, Bus::NpClasses, &[]);
        }
        let (gen_hdr, pre_ids) = self.gen_hdr();
        let (mut sb, mut sb_ids) = self.slot_binders(&pre_ids);
        let params = self.g.params.clone();
        let mut pmap = self.fvtype(&params);
        let mut pmap_ids: Vec<u64> = params
            .iter()
            .map(|v| store(&mut self.rows, &cg::class_binder(v)))
            .collect();
        if knob("pmap-pre") {
            // The parameter binders read off the stated prefix, not `params.map binder`.
            pmap_ids = pre_ids[..self.g.n_p as usize].to_vec();
            pmap = self.rows.exprs(&pmap_ids);
        }
        if knob("sb-other") {
            // Other slot binders (one per slot) named by `pre.drop nP`.
            *sb_ids.last_mut().unwrap() = self.rows.sort_zero();
            sb = self.rows.exprs(&sb_ids);
            let pre = gen_hdr[0].1;
            self.rows.assume(Bus::NpDropL, &[pre, self.g.n_p, sb]);
        }
        let (_, _, pre) = concat(&mut self.rows, &pmap_ids, &sb_ids);
        honest_eq!(
            pre,
            gen_hdr[0].1,
            "the prefix is `params.map binder ++ slotBs`"
        );
        let mut fields = key;
        fields.extend(gen_hdr);
        fields.extend([("pmap", pmap), ("sb", sb)]);
        fields.extend(self.map_arrays());
        fields.extend(self.hdr_a());
        fields.extend(self.blk.hdr_fields(&mut self.rows));
        self.rows.row("np-generator-gen", &fields);
    }
}

#[test]
fn rectype() {
    let m = Mutations::new();
    let mut fx = nat_recs();
    let ty = fx.rec_type(0);
    assert_eq!(ty, fx.recs[0].1.ty, "the generated type is the stored one");
    fx.rows.accept(&m);
    // Rejected: the major variable at another depth.
    let mut fx = nat_recs();
    fx.rec_type(0);
    let other = fx.rows.sort_zero();
    let t = fx.rows.fvar(0, other);
    fx.rows.set("np-generator-rectype", 0, "t", t);
    fx.rows.reject(
        &m,
        "the major variable is not",
        Expect::Air(air_of(&m, "np-generator-rectype")),
        "another major variable",
    );
}

#[test]
fn recofscan_nil() {
    let m = Mutations::new();
    let mut fx = mutual_recs();
    assert!(fx.rec_of(1).is_some());
    fx.rows.accept(&m);
    // Rejected: the walk without its start.
    fx.rows.remove("np-generator-recofscan-nil", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpRecOfScan"),
        Expect::Bus(Bus::NpRecOfScan),
        "a walk without its start",
    );
}

#[test]
fn recofscan_miss() {
    let m = Mutations::new();
    let mut fx = mutual_recs();
    fx.rec_of(1);
    fx.rows.accept(&m);
    // Rejected: a miss at the recursor of the class.
    let mut fx = mutual_recs();
    let key = fx.blk.with(&[("t", 0)]);
    fx.rows.row("np-generator-recofscan-nil", &key);
    let mut fields = [&key[..], &[("r", 0), ("cls", 0)]].concat();
    fields.extend(fx.rec_e(0));
    fx.rows.row("np-generator-recofscan-miss", &fields);
    fx.rows.reject(
        &m,
        "recofscan-miss at a recursor of the class",
        Expect::Air(air_of(&m, "np-generator-recofscan-miss")),
        "a miss at a hit",
    );
}

#[test]
fn recof() {
    let m = Mutations::new();
    let mut fx = mutual_recs();
    let name = fx.rec_of(0);
    assert_eq!(name, Some(fx.recs[0].1.name));
    fx.rows.accept(&m);
    // Rejected: the first recursor named as class 1's.
    let mut fx = mutual_recs();
    let key = fx.blk.with(&[("t", 1)]);
    fx.rows.row("np-generator-recofscan-nil", &key);
    let mut fields = [&key[..], &[("r", 0)]].concat();
    fields.extend(fx.rec_e(0));
    fx.rows.row("np-generator-recof", &fields);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpRecE"),
        Expect::Bus(Bus::NpRecE),
        "a recursor of another class",
    );
}

#[test]
fn rule() {
    let m = Mutations::new();
    let mut fx = nat_recs();
    let rlvls = fx.rlvls(0);
    fx.gen_rule(0, 1, &rlvls, false).expect("succ's rule");
    fx.rows.accept(&m);
    // Rejected: with `succ`'s minor premise read twice, the rule at the second one (`find?`
    // takes the first).
    let mut fx = nat_recs();
    let dup = fx.g.slots[2].clone();
    fx.g.slots.push(dup);
    fx.blk.hdr[N_SLOTS] += 1;
    fx.gen_rule_at(0, 1, &rlvls, false, Some(3));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMinorScan"),
        Expect::Bus(Bus::NpMinorScan),
        "a minor premise after the first",
    );
}

#[test]
fn ruleihs_nil() {
    let m = Mutations::new();
    let mut fx = nat_recs();
    let rlvls = fx.rlvls(0);
    fx.gen_rule(0, 0, &rlvls, false).expect("zero's rule");
    fx.rows.accept(&m);
    // Rejected: the IH list starts non-empty.
    let mut fx = nat_recs();
    let one = fx.rows.sort_zero();
    let acc = fx.rows.exprs(&[one]);
    let (enil, lnil) = (fx.rows.exprs(&[]), fx.rows.levels(&[]));
    let fields = fx.blk.with(&[
        ("c", 0),
        ("j", 0),
        ("rlvls", lnil),
        ("fvs", enil),
        ("ws", enil),
        ("pvars", enil),
        ("acc", acc),
    ]);
    fx.rows.row("np-generator-ruleihs-nil", &fields);
    fx.rows.reject(
        &m,
        "the IH list is not empty",
        Expect::Air(air_of(&m, "np-generator-ruleihs-nil")),
        "a non-empty start",
    );
}

#[test]
fn ruleihs_ord() {
    let m = Mutations::new();
    let mut fx = rec_block(|g| g.n_p == 1 && g.cls.len() == 1 && g.cls[0].n_idx == 0);
    let j = (0..fx.g.ctors[0].len())
        .find(|&j| fx.g.ctors[0][j].kinds.contains(&ClassField::Ordinary))
        .unwrap();
    let rlvls = fx.rlvls(0);
    fx.gen_rule(0, j, &rlvls, false).expect("the rule");
    fx.rows.accept(&m);
    // Rejected: an ordinary row at `succ`'s recursive field.
    let mut fx = nat_recs();
    let rlvls = fx.rlvls(0);
    fx.gen_rule(0, 1, &rlvls, false);
    fx.rows.remove("np-generator-rule", 0);
    let rec = fx.rows.remove("np-generator-ruleihs-rec", 0);
    let names = [
        "block", "first", "c", "j", "rlvls", "fvs", "ws", "pvars", "i", "acc",
    ];
    let mut fields: Vec<(&str, u64)> = names
        .iter()
        .map(|&name| match rec.fields[name] {
            vlean_cert::Field::Integer(v) => (name, v),
            _ => unreachable!(),
        })
        .collect();
    fields.extend([("kt", 0), ("ktele", 0)]);
    fx.rows.row("np-generator-ruleihs-ord", &fields);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpKind"),
        Expect::Bus(Bus::NpKind),
        "an ordinary row at a recursive field",
    );
}

#[test]
fn ruleihs_rec() {
    let m = Mutations::new();
    let mut fx = nat_recs();
    let rlvls = fx.rlvls(0);
    fx.gen_rule(0, 1, &rlvls, false).expect("succ's rule");
    fx.rows.accept(&m);
    // Rejected: with no recursor at the callee's class (`recOf t = none`), the IH named by
    // another constant.
    let mut fx = nat_recs();
    fx.recs.clear();
    assert_eq!(fx.gen_rule(0, 1, &rlvls, true), None);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpRecOf"),
        Expect::Bus(Bus::NpRecOf),
        "a callee without recursor",
    );
}

#[test]
fn genstep_nil() {
    let m = Mutations::new();
    let mut fx = nat_recs();
    fx.gen();
    fx.rows.accept(&m);
    // Rejected: the walk without its start.
    fx.rows.remove("np-generator-genstep-nil", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpGenStep"),
        Expect::Bus(Bus::NpGenStep),
        "a walk without its start",
    );
}

#[test]
fn genstep_step() {
    let m = Mutations::new();
    let mut fx = mutual_recs();
    fx.gen();
    fx.rows.accept(&m);
    // Rejected: the second class's former type underived.
    fx.rows.remove("np-generator-formerty-member", 1);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpFormerTy"),
        Expect::Bus(Bus::NpFormerTy),
        "an underived former type",
    );
}

#[test]
fn gen() {
    let m = Mutations::new();
    let mut fx = nat_recs();
    fx.gen();
    fx.rows.accept(&m);
    // Rejected: the header read with another class count.
    fx.rows.set("np-generator-gen", 0, "hdr_n_cls", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpHdr"),
        Expect::Bus(Bus::NpHdr),
        "another class count",
    );
}

/// On every corpus block (Nat-like, with parameters, indexed, Prop-valued, structures, mutual,
/// reflexive, nested with its auxiliary recursors), every recursor's type and every rule of
/// every recursor are con-leche's `classGenRecTy` and `classGenRule` (through `classRecOf`), and
/// `NpGen(K)` is derived; both checkers accept. Failing variants: with no recursor recorded
/// (`recOf` always `none`, as the corpus's `classGenRule` cases with an empty `recof` table), a
/// rule with a recursive field is refused; a recursor type claimed at another class's type is
/// refused; and the closure without one class's constructors is refused. The nested blocks are
/// also run as level-polymorphic variants ([`poly`]): their outside families at a block level
/// parameter, so the former-type and constructor paths substitute levels.
#[test]
fn recursors_agree_with_conleche() {
    let m = Mutations::new();
    let (mut rules, mut aux, mut subst) = (0, 0, 0);
    let mut blocks = corpus_recs();
    let variants: Vec<_> = blocks
        .iter()
        .filter(|(g, _)| g.cls.iter().any(|m| m.member.is_none()))
        .map(|(g, recs)| poly(g, recs))
        .collect();
    blocks.extend(variants);
    for (b, (g, recs)) in blocks.iter().enumerate() {
        subst += g
            .cls
            .iter()
            .filter(|m| m.member.is_none())
            .filter(|m| m.lvls.iter().any(|l| matches!(l, ClLevel::Param(_))))
            .count();
        let mut fx = fixture_recs(g, recs);
        for r in 0..fx.recs.len() {
            let c = fx.recs[r].0 as usize;
            aux += usize::from(fx.g.cls[c].member.is_none());
            let ty = fx.rec_type(c);
            assert_eq!(ty, fx.recs[r].1.ty, "block {b} recursor {r}");
            let rlvls = fx.rlvls(r);
            for j in 0..fx.g.ctors[c].len() {
                fx.gen_rule(c, j, &rlvls, false)
                    .unwrap_or_else(|| panic!("block {b} recursor {r} rule {j}"));
                rules += 1;
            }
        }
        fx.gen();
        fx.rows.accept(&m);
        if b % 3 != 0 {
            continue;
        }
        // No recursor recorded: the first rule with a recursive field.
        if let Some((c, j)) = (0..g.cls.len())
            .flat_map(|c| (0..g.ctors[c].len()).map(move |j| (c, j)))
            .find(|&(c, j)| {
                g.ctors[c][j]
                    .kinds
                    .iter()
                    .any(|k| *k != ClassField::Ordinary)
            })
        {
            let mut fx = fixture_recs(g, recs);
            let rlvls = fx.rlvls(0);
            fx.recs.clear();
            assert_eq!(fx.gen_rule(c, j, &rlvls, true), None, "block {b}");
            fx.rows.reject(
                &m,
                &format!("{MISSING}NpRecOf"),
                Expect::Bus(Bus::NpRecOf),
                &format!("block {b}: no recursor"),
            );
        }
        // A recursor type claimed at another type.
        let mut fx = fixture_recs(g, recs);
        fx.rec_type(0);
        let other = fx.rows.sort_zero();
        fx.rows.set("np-generator-rectype", 0, "out", other);
        fx.rows.reject(
            &m,
            &format!("{MISSING}NpCloseT"),
            Expect::Bus(Bus::NpCloseT),
            &format!("block {b}: another type"),
        );
        // The closure without one class's constructors.
        let mut fx = fixture_recs(g, recs);
        fx.gen();
        let last = fx.g.cls.len() - 1;
        fx.rows.remove("np-generator-ctorgenall-nil", last);
        fx.rows.reject(
            &m,
            &format!("{MISSING}NpCtorGenAll"),
            Expect::Bus(Bus::NpCtorGenAll),
            &format!("block {b}: missing constructors"),
        );
    }
    assert!(
        rules >= 30 && aux >= 6 && subst >= 3,
        "{rules} rules, {aux} auxiliary recursors, {subst} outside classes at a level parameter"
    );
}

// Aimed rejected controls: one premise that decides the output each (see the knobs above).

#[test]
fn fields_aimed() {
    let m = Mutations::new();
    // An ordinary field and a recursive field of `succ`-like minor premises.
    let ord = |rows: &mut Rows, s: &[u64; 4]| {
        let blk = Blk::new(rows, &[s[0]], 0);
        let slot = Slot::Minor(0, s[2], vec![]);
        fields_of(
            rows,
            &blk,
            &[s[0]],
            (0, 1, 2),
            &slot,
            &[fv(0, ce::sort0())],
            s[0],
            false,
        )
    };
    let rec = |rows: &mut Rows, s: &[u64; 4]| {
        let blk = Blk::new(rows, &[s[0]], 0);
        let slot = Slot::Minor(0, s[2], vec![(0, 0)]);
        let fvs = [fv(3, ce::pi(ce::sort0(), ce::cnst(s[0], vec![])))];
        fields_of(rows, &blk, &[s[0]], (0, 1, 2), &slot, &fvs, s[0], false)
    };
    type Build = fn(&mut Rows, &[u64; 4]) -> Option<Vec<ClassField>>;
    let cases: [(&str, Build, Bus, &str); 5] = [
        (
            "occ",
            ord,
            Bus::NpOcc,
            "an ordinary field whose type mentions the block",
        ),
        (
            "occ",
            rec,
            Bus::NpOcc,
            "a recursive field whose type does not mention the block",
        ),
        ("kind", ord, Bus::NpKind, "another ordinary kind entry"),
        (
            "kind",
            rec,
            Bus::NpKind,
            "another telescope length in the kind",
        ),
        (
            "piall",
            rec,
            Bus::NpPiAll,
            "another telescope length than `piBinders`",
        ),
    ];
    for (k, build, bus, label) in cases {
        let (mut rows, s) = with_nat();
        assert!(with_knob(k, || build(&mut rows, &s)).is_some());
        rows.reject(&m, &format!("{MISSING}{bus:?}"), Expect::Bus(bus), label);
    }
    // A field that is not an opened variable.
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let slot = Slot::Minor(0, s[2], vec![]);
    let sz = rows.sort_zero();
    let arr = rows.exprs(&[sz]);
    blk.assume(&mut rows, Bus::NpGenCtor, &[0, 1, s[2], 1, sz, sz, 2]);
    let key = blk.with(&[("c", 0), ("j", 1), ("s", 2), ("fvs", arr)]);
    let entry = [
        ("gslot", s[2]),
        ("n_f", 1),
        ("gty_d", sz),
        ("gty_n", sz),
        ("gs", 2),
    ];
    rows.row(
        "np-generator-fields-nil",
        &[&key[..], &[("i", 1)], &entry].concat(),
    );
    ihscan(&mut rows, &blk, 2, &slot, 0, s[0]);
    get(&mut rows, &[sz], 0);
    rows.assume(Bus::NpOcc, &[sz, blk.block, 0, 0, 0]);
    blk.assume(&mut rows, Bus::NpKind, &[0, 1, 0, 0, 0, 0]);
    let fields = [
        ("i", 0),
        ("f", sz),
        ("fidx", 0),
        ("w", sz),
        ("kt", 0),
        ("ktele", 0),
    ];
    rows.row("np-generator-fields-ord", &[&key[..], &fields].concat());
    rows.reject(
        &m,
        "the field is not an opened variable",
        Expect::Air(air_of(&m, "np-generator-fields-ord")),
        "a field that is no variable",
    );
    // The end of the fields claimed before the constructor's last field (`|fvs| ≤ i` alone).
    let (mut rows, s) = with_nat();
    let blk = Blk::new(&mut rows, &[s[0]], 0);
    let enil = rows.exprs(&[]);
    let sz = rows.sort_zero();
    let entry = [
        ("gslot", s[2]),
        ("n_f", 1),
        ("gty_d", sz),
        ("gty_n", sz),
        ("gs", 2),
    ];
    blk.assume(&mut rows, Bus::NpGenCtor, &[0, 1, s[2], 1, sz, sz, 2]);
    let key = blk.with(&[("c", 0), ("j", 1), ("s", 2), ("fvs", enil), ("i", 0)]);
    rows.row("np-generator-fields-nil", &[&key[..], &entry].concat());
    rows.reject(
        &m,
        "before the constructor's last field",
        Expect::Bus(Bus::Range12),
        "nil before the last field",
    );
}

/// A corpus block with parameters and an indexed class; that class.
fn params_and_indices() -> (Fx, usize) {
    let fx = corpus_block(|g| g.n_p > 0 && g.cls.iter().any(|m| m.n_idx > 0 && m.n_pc > 0));
    let c =
        fx.g.cls
            .iter()
            .position(|m| m.n_idx > 0 && m.n_pc > 0)
            .unwrap();
    (fx, c)
}

#[test]
fn major_aimed() {
    let m = Mutations::new();
    let (mut fx, c) = params_and_indices();
    fx.major(c, 3);
    fx.rows.accept(&m);
    let cases = [
        (
            "open-depth",
            Bus::NpOpen,
            "the indices opened at another depth",
        ),
        ("nidx", Bus::NpOpen, "another number of indices"),
        ("instpis", Bus::NpInstPis, "the former at other parameters"),
        ("maj-args", Bus::Apps, "the indices before the parameters"),
    ];
    for (k, bus, label) in cases {
        let (mut fx, c) = params_and_indices();
        with_knob(k, || fx.major(c, 3));
        let reason = match bus {
            Bus::Apps => "missing structural premise Apps".to_string(),
            _ => format!("{MISSING}{bus:?}"),
        };
        fx.rows.reject(&m, &reason, Expect::Bus(bus), label);
    }
}

#[test]
fn minorty_aimed() {
    let m = Mutations::new();
    let knobs = [
        (
            "drop-npc",
            Expect::Bus(Bus::NpDropL),
            format!("{MISSING}NpDropL"),
        ),
        (
            "cargs-swap",
            Expect::Bus(Bus::Concat),
            "missing structural premise Concat".into(),
        ),
        ("map-op", Expect::Bus(Bus::NpMap), format!("{MISSING}NpMap")),
        (
            "close-swap",
            Expect::Bus(Bus::NpCloseT),
            format!("{MISSING}NpCloseT"),
        ),
        (
            "chead-lvls",
            Expect::Air(air_of(&m, "np-generator-minorty")),
            "the conclusion's head is not the constructor".into(),
        ),
    ];
    for (k, expect, reason) in knobs {
        // A class with parameters and indices: its result's arguments are not empty.
        let (mut fx, c) = params_and_indices();
        with_knob(k, || fx.minor_ty(c, 0, 4));
        fx.rows.reject(&m, &reason, expect, k);
    }
    // The motive of another class (a mutual block).
    let mut fx = mutual_recs();
    with_knob("motvar-other", || fx.minor_ty(0, 0, 2));
    fx.rows.reject(
        &m,
        "missing structural premise Get",
        Expect::Bus(Bus::Get),
        "another class's motive",
    );
    // The IH list short of the last field.
    let mut fx = nat_like();
    fx.minor_ty(0, 1, 2);
    fx.rows.remove("np-generator-minorihs-rec", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMinorIhs"),
        Expect::Bus(Bus::NpMinorIhs),
        "an IH list short of the fields",
    );
    // The result's spine at another head.
    let mut fx = nat_like();
    fx.minor_ty(0, 1, 2);
    let other = fx.rows.sort_zero();
    fx.rows.set("np-generator-minorty", 0, "rh", other);
    fx.rows.reject(
        &m,
        "missing structural premise Spine",
        Expect::Bus(Bus::Spine),
        "another spine",
    );
}

#[test]
fn ihs_aimed() {
    let m = Mutations::new();
    // `minorTy`'s IH at another depth than `d + nF + l`, and closed by `closeLams`.
    let minor = |fx: &mut Fx| {
        let x = fx.g.ctors[0][1].clone();
        let (fvs, _) = ce::open_pis_at_fvars(x.n_f, &x.ty_d, 2).unwrap();
        let ws = ce::target_pi_doms_with(&fvs, &x.ty_n).unwrap();
        fx.minor_ihs(0, 1, 2, &fvs, &ws);
    };
    let mut fx = nat_like();
    with_knob("ih-depth", || minor(&mut fx));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpIhParts"),
        Expect::Bus(Bus::NpIhParts),
        "minorTy's IH at another depth",
    );
    let mut fx = nat_like();
    with_knob("close-swap", || minor(&mut fx));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpCloseT"),
        Expect::Bus(Bus::NpCloseT),
        "minorTy's IH closed by closeLams",
    );
    // The rule's IH at another depth than `rP + nF`.
    let mut fx = nat_recs();
    let rlvls = fx.rlvls(0);
    with_knob("ih-depth", || fx.gen_rule(0, 1, &rlvls, false));
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpIhParts"),
        Expect::Bus(Bus::NpIhParts),
        "the rule's IH at another depth",
    );
}

#[test]
fn rule_aimed() {
    let m = Mutations::new();
    let cases = [
        (
            "open-depth",
            Expect::Bus(Bus::NpOpen),
            format!("{MISSING}NpOpen"),
        ),
        (
            "close-swap",
            Expect::Bus(Bus::NpCloseL),
            format!("{MISSING}NpCloseL"),
        ),
        (
            "pvars",
            Expect::Bus(Bus::NpRuleIhs),
            format!("{MISSING}NpRuleIhs"),
        ),
        (
            "slotvar",
            Expect::Air(air_of(&m, "np-generator-rule")),
            "not the prefix variable of the slot".into(),
        ),
    ];
    for (k, expect, reason) in cases {
        let mut fx = nat_recs();
        let rlvls = fx.rlvls(0);
        with_knob(k, || fx.gen_rule(0, 1, &rlvls, false));
        fx.rows.reject(&m, &reason, expect, k);
    }
    // The IH list short of the last field.
    let mut fx = nat_recs();
    let rlvls = fx.rlvls(0);
    fx.gen_rule(0, 1, &rlvls, false);
    fx.rows.remove("np-generator-ruleihs-rec", 0);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpRuleIhs"),
        Expect::Bus(Bus::NpRuleIhs),
        "an IH list short of the fields",
    );
}

#[test]
fn ctor_outside_aimed() {
    let m = Mutations::new();
    let c = nested()
        .g
        .cls
        .iter()
        .position(|m| m.member.is_none())
        .unwrap();
    let cases = [
        ("linst", Bus::NpLInst, "the constructor at other levels"),
        ("instpis", Bus::NpInstPis, "other parameters"),
        (
            "open-depth",
            Bus::NpOpen,
            "the datum opened at another depth",
        ),
    ];
    for (k, bus, label) in cases {
        let mut fx = nested();
        assert!(!fx.g.cls[c].lvls.is_empty());
        with_knob(k, || fx.ctor(c, 1));
        fx.rows
            .reject(&m, &format!("{MISSING}{bus:?}"), Expect::Bus(bus), label);
    }
    for (rule, bus, label) in [
        (
            "np-generator-minorslot",
            Bus::NpMinorSlot,
            "no minor premise slot",
        ),
        ("np-generator-fields-nil", Bus::NpFieldsOf, "no field kinds"),
    ] {
        let mut fx = nested();
        assert!(fx.ctor(c, 1));
        fx.rows.remove(rule, 0);
        fx.rows
            .reject(&m, &format!("{MISSING}{bus:?}"), Expect::Bus(bus), label);
    }
}

#[test]
fn gen_aimed() {
    let m = Mutations::new();
    // Without the classes (`pubMajors`).
    let mut fx = nat_recs();
    with_knob("no-classes", || fx.gen());
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpClasses"),
        Expect::Bus(Bus::NpClasses),
        "no classes",
    );
    // The prefix's parameter binders not `params.map binder`.
    let mut fx = with_param_recs();
    with_knob("map-op", || fx.gen());
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMap"),
        Expect::Bus(Bus::NpMap),
        "other parameter binders",
    );
}

/// `gen`'s reading of the prefix `params.map g.binder ++ slotBs` (`GenRec.lean:172`), one read at
/// a time, on the block `L` (one parameter).
#[test]
fn gen_prefix() {
    let m = Mutations::new();
    let mut fx = with_param_recs();
    assert_eq!(fx.g.n_p, 1);
    fx.gen();
    fx.rows.accept(&m);
    // A parameter binder that is not `binder` of the parameter (the prefix stated with it).
    let mut fx = with_param_recs();
    fx.g.pre[0] = ce::sort0();
    with_knob("pmap-pre", || fx.gen());
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpMap"),
        Expect::Bus(Bus::NpMap),
        "another parameter binder",
    );
    // `pre` split at `nP` into other slot binders: `pre ≠ pmap ++ sb`.
    let mut fx = with_param_recs();
    with_knob("sb-other", || fx.gen());
    fx.rows.reject(
        &m,
        "missing structural premise Concat",
        Expect::Bus(Bus::Concat),
        "another split",
    );
    // One slot binder more than slots (the prefix stated with it).
    let mut fx = with_param_recs();
    fx.g.pre.push(ce::sort0());
    fx.gen();
    fx.rows.reject(
        &m,
        "the slot binders are not one per slot",
        Expect::Air(air_of(&m, "np-generator-gen")),
        "a slot binder past the slots",
    );
    // The slot binders checked short of `nSlots`.
    let mut fx = with_param_recs();
    fx.gen();
    let last = fx.g.slots.len() - 1;
    fx.rows.remove("np-generator-preall-step", last);
    fx.rows.reject(
        &m,
        &format!("{MISSING}NpPreAll"),
        Expect::Bus(Bus::NpPreAll),
        "an unchecked last slot binder",
    );
}
