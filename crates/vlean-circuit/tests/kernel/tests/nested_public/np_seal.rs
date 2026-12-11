//! Controls of the `seal` rules (`docs/nested-public/seal.md`): per rule, an accepted control and
//! rejected controls built with `super::harness::Rows`. The facts of the other families are
//! stated by hand.
use std::collections::{BTreeSet, HashMap};

use p3_field::PrimeField32;
use vlean_circuit::air::Bus;
use vlean_circuit::rule::nested_public::contract::DECLS;

use super::harness::{air_of, unbalanced_messages, Rows};
use super::*;

/// The rules of `docs/nested-public/seal.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-seal-member",
    "np-seal-memidx-nil",
    "np-seal-memidx-step",
    "np-seal-ctor",
    "np-seal-recflag-nil",
    "np-seal-recflag-step",
    "np-seal-recflag-next",
    "np-seal-recflag-close",
    "np-seal-memokall-nil",
    "np-seal-memokall-step",
    "np-seal-ctorokall-nil",
    "np-seal-ctorokall-step",
    "np-seal-ctorokall-next",
    "np-seal-seedall-nil",
    "np-seal-seedall-member",
    "np-seal-seedall-outside",
    "np-seal-auxall-nil",
    "np-seal-auxall-step",
    "np-seal-ok-header",
    "np-seal-ok-members",
    "np-seal-ok-ctors",
    "np-seal-ok-classes",
    "np-seal-ok-root",
    "np-seal-ok-gen",
    "np-seal-ok-recs",
    "np-seal-ok-tables",
    "np-seal-ok-iota",
    "np-seal-ok-aux",
    "np-seal-certified",
    "np-seal-spec-nil",
    "np-seal-spec-ctor-nil",
    "np-seal-spec-ctor-step",
    "np-seal-spec-member",
    "np-seal-spec-root",
    "np-seal-adm",
    "np-seal-publish-type",
    "np-seal-publish-aux",
    "np-seal-publish-ctor",
    "np-seal-publish-rule",
];

const FIRST: u64 = 5;
const Q: u64 = 9;

fn missing(bus: &str) -> String {
    format!("missing structural premise NestedPublic({bus}(")
}

/// The header scalars in `NpHdr` order after the key, by schema field name.
const HDR: [&str; 16] = [
    "q",
    "nu",
    "np",
    "large",
    "k",
    "nrecs",
    "naux",
    "nslots",
    "ncls",
    "nminors",
    "nrulestot",
    "ntbls",
    "recprefix",
    "sort",
    "isprop",
    "recursive",
];

/// A block over the slots of an emitted `Nat`: member 0 is the former `T : Sort 1` (slot `Nat`)
/// with no parameters, indices or universes; its recursor (slot `Nat.rec`) has the type
/// `T → (x : T) → T`, read with `recPrefix = 1`; its constructor `T.mk : T` (slot `Nat.zero`).
struct Fx {
    rows: Rows,
    block: u64,
    slot: u64,
    rec_slot: u64,
    ctor_slot: u64,
    nil: u64,
    lnil: u64,
    /// `Sort 1`, the former's type, and its level.
    ty: u64,
    sort: u64,
    /// `Sort 2`, the type of `ty`.
    ty2: u64,
    /// `const T []`, the constructor's type and the major binder's domain.
    dom: u64,
    major: u64,
    rec_type: u64,
    /// The header scalars (`HDR` order).
    hdr: [u64; 16],
    /// The facts stated by hand through [`Fx::assume`], with the key.
    facts: Vec<(Bus, Vec<u64>)>,
}

impl Fx {
    fn new() -> Self {
        let cert = emit(INDUCTIVES, &["Nat"]);
        let [slot, rec_slot, ctor_slot] =
            ["Nat", "Nat.rec", "Nat.zero"].map(|name| nested::slot_named(&cert, name) as u64);
        let mut rows = Rows::from_certificate(cert);
        let (nil, lnil) = (rows.exprs(&[]), rows.levels(&[]));
        let zero = rows.zero();
        let sort = rows.succ(zero);
        let two = rows.succ(sort);
        let (ty, ty2) = (rows.sort(sort), rows.sort(two));
        let dom = rows.cnst(slot, lnil);
        let major = rows.pi(dom, ty);
        let rec_type = rows.pi(ty, major);
        let block = rows.exprs(&[dom]);
        let hdr = [Q, 0, 0, 0, 1, 2, 1, 2, 2, 1, 1, 0, 1, sort, 0, 0];
        Self {
            rows,
            block,
            slot,
            rec_slot,
            ctor_slot,
            nil,
            lnil,
            ty,
            sort,
            ty2,
            dom,
            major,
            rec_type,
            hdr,
            facts: Vec::new(),
        }
    }

    fn key(&self) -> [(&'static str, u64); 2] {
        [("block", self.block), ("first", FIRST)]
    }

    fn set_hdr(&mut self, field: &str, value: u64) {
        let i = HDR.iter().position(|name| *name == field).unwrap();
        self.hdr[i] = value;
    }

    fn hdr_fields(&self) -> Vec<(&'static str, u64)> {
        HDR.iter().copied().zip(self.hdr).collect()
    }

    fn assume(&mut self, bus: Bus, values: &[u64]) {
        let values = [&[self.block, FIRST], values].concat();
        self.rows.assume(bus, &values);
        self.facts.push((bus, values));
    }

    fn assume_hdr(&mut self) {
        let hdr = self.hdr;
        self.assume(Bus::NpHdr, &hdr);
    }

    /// `NpHdrA` with every array empty, `elim = zero` and `names = block`.
    fn hdr_a_fields(&mut self) -> Vec<(&'static str, u64)> {
        let (nil, lnil, zero) = (self.nil, self.lnil, self.rows.zero());
        vec![
            ("params", nil),
            ("holes", nil),
            ("tholes", nil),
            ("phs", nil),
            ("chs", nil),
            ("idlv", lnil),
            ("shlv", lnil),
            ("reclv", lnil),
            ("elim", zero),
            ("names", self.block),
            ("recs", nil),
            ("memberapps", nil),
        ]
    }

    fn assume_hdr_a(&mut self) {
        let values: Vec<u64> = self.hdr_a_fields().iter().map(|&(_, v)| v).collect();
        self.assume(Bus::NpHdrA, &values);
    }

    /// Member `t` with `nidx` indices and `nctors` constructors, typed `Sort 1`.
    fn mem_fields(&self, t: u64, nidx: u64, nctors: u64) -> Vec<(&'static str, u64)> {
        vec![
            ("t", t),
            ("slot", self.slot),
            ("nidx", nidx),
            ("nctors", nctors),
            ("type", self.ty),
            ("type_r", self.ty),
        ]
    }

    fn assume_mem(&mut self, t: u64, nidx: u64, nctors: u64) {
        let (slot, ty) = (self.slot, self.ty);
        self.assume(Bus::NpMem, &[t, slot, nidx, nctors, ty, ty]);
    }

    /// Recursor `r` with `nrules` rules, typed `rec_type`.
    fn rec_fields(&self, nrules: u64) -> Vec<(&'static str, u64)> {
        vec![
            ("rec_slot", self.rec_slot),
            ("rec_nidx", 0),
            ("rec_tgt", 0),
            ("rec_nrules", nrules),
            ("rec_type", self.rec_type),
            ("rec_cls", 0),
            ("rec_gty", self.rec_type),
        ]
    }

    fn assume_rec(&mut self, r: u64, nrules: u64) {
        let (slot, ty) = (self.rec_slot, self.rec_type);
        self.assume(Bus::NpRecE, &[r, slot, 0, 0, nrules, ty, 0, ty]);
    }

    /// Constructor 0 of member `t`: `T.mk : const T []`, no fields.
    fn ctor_fields(&self) -> Vec<(&'static str, u64)> {
        vec![
            ("j", 0),
            ("ctor", self.ctor_slot),
            ("nf", 0),
            ("ctor_type", self.dom),
            ("ctor_type_r", self.dom),
        ]
    }

    fn assume_ctor(&mut self, t: u64) {
        let (slot, dom) = (self.ctor_slot, self.dom);
        self.assume(Bus::NpCtorE, &[t, 0, slot, 0, dom, dom]);
    }

    fn row(&mut self, rule: &str, groups: &[&[(&'static str, u64)]]) {
        let fields = [&self.key()[..], &groups.concat()].concat();
        self.rows.row(rule, &fields);
    }
}

/// The member rows and facts of `Fx`: `PiTail` and `Spine` rows for the recursor's major binder,
/// the closed (empty) index chain, and the facts of the other families by hand.
fn member_rows(fx: &mut Fx) -> Vec<(&'static str, u64)> {
    let (rec_type, major, dom, nil, ty, ty2) =
        (fx.rec_type, fx.major, fx.dom, fx.nil, fx.ty, fx.ty2);
    fx.rows.row("pi-tail-nil", &[("t", major)]);
    let step = [("t", rec_type), ("body", major), ("tail", major), ("n", 1)];
    fx.rows.row("pi-tail-step", &step);
    fx.rows.row("spine-head", &[("e", dom), ("as", nil)]);
    fx.row("np-seal-memidx-nil", &[&[("t", 0)]]);
    fx.assume_hdr();
    fx.assume_hdr_a();
    fx.assume_mem(0, 0, 1);
    fx.assume_rec(0, 1);
    fx.rows.assume(Bus::NpPiAll, &[ty, 0, nil, ty]);
    fx.rows.assume(Bus::NpTake, &[nil, 0, nil]);
    fx.rows.assume(Bus::NpBvarSeq, &[nil, 1]);
    fx.assume(Bus::NpInfer, &[0, 3, 0, ty, ty2]);
    fx.rows.assume(Bus::NpOpen, &[ty, 0, 0, nil, ty]);
    vec![
        ("tele_ds", nil),
        ("tele_res", ty),
        ("major", major),
        ("major_dom", dom),
        ("major_head", dom),
        ("major_args", nil),
        ("major_lead", nil),
        ("typed_h", 3),
        ("typed_sort", ty2),
        ("strip_ds", nil),
        ("strip_body", ty),
        ("open_body", ty),
    ]
}

fn member_row(fx: &mut Fx, extra: &[(&'static str, u64)]) {
    let (hdr, hdr_a) = (fx.hdr_fields(), fx.hdr_a_fields());
    let (mem, rec) = (fx.mem_fields(0, 0, 1), fx.rec_fields(1));
    fx.row("np-seal-member", &[&hdr, &hdr_a, &mem, &rec, extra]);
}

#[test]
fn member() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    let extra = member_rows(&mut fx);
    let (ty, nil) = (fx.ty, fx.nil);
    fx.rows.assume(Bus::NpStrip, &[ty, 0, nil, ty]);
    member_row(&mut fx, &extra);
    fx.rows.accept(&m);
    // Rejected: the former's type strips to `Sort 0`, not the block's sort `Sort 1`.
    let mut fx = Fx::new();
    let mut extra = member_rows(&mut fx);
    let (ty, nil, zero) = (fx.ty, fx.nil, fx.rows.sort_zero());
    fx.rows.assume(Bus::NpStrip, &[ty, 0, nil, zero]);
    extra.retain(|(name, _)| *name != "strip_body");
    extra.push(("strip_body", zero));
    member_row(&mut fx, &extra);
    let air = air_of(&m, "np-seal-member");
    fx.rows
        .reject(&m, "block sort", Expect::Air(air), "former ends in Sort 0");
    // Rejected: the leading arguments of the major binder are one more than the parameters.
    let mut fx = Fx::new();
    let mut extra = member_rows(&mut fx);
    let (ty, nil, bvar) = (fx.ty, fx.nil, fx.rows.bvar(0));
    let one = fx.rows.exprs(&[bvar]);
    fx.rows.assume(Bus::NpStrip, &[ty, 0, nil, ty]);
    fx.rows.assume(Bus::NpTake, &[nil, 0, one]);
    fx.rows.assume(Bus::NpBvarSeq, &[one, 1]);
    extra.retain(|(name, _)| *name != "major_lead");
    extra.push(("major_lead", one));
    member_row(&mut fx, &extra);
    let air = air_of(&m, "np-seal-member");
    fx.rows.reject(
        &m,
        "leading parameter count",
        Expect::Air(air),
        "lead too long",
    );
    // Rejected: the index chain is not closed (no `memidx-nil`).
    let mut fx = Fx::new();
    let extra = member_rows(&mut fx);
    let (ty, nil) = (fx.ty, fx.nil);
    fx.rows.assume(Bus::NpStrip, &[ty, 0, nil, ty]);
    fx.rows.remove("np-seal-memidx-nil", 0);
    member_row(&mut fx, &extra);
    fx.rows.reject(
        &m,
        &missing("NpMemIdx"),
        Expect::Bus(Bus::NpMemIdx),
        "no index chain",
    );
}

/// Member 0 with one index binder `fvar 0 : Sort 1`: the nil row and the step at index 0, whose
/// annotation is `fv_type`.
fn memidx(fx: &mut Fx, fv_type: u64) {
    let (ty, ty2) = (fx.ty, fx.ty2);
    let fv = fx.rows.fvar(0, ty);
    let (tfvs, nil) = (fx.rows.exprs(&[fv]), fx.nil);
    fx.rows
        .row("get-last", &[("a", tfvs), ("p", nil), ("e", fv), ("i", 0)]);
    fx.row("np-seal-memidx-nil", &[&[("t", 0)]]);
    fx.assume_hdr();
    fx.assume_mem(0, 1, 1);
    fx.rows.assume(Bus::NpOpen, &[ty, 1, 0, tfvs, ty]);
    fx.assume(Bus::NpInfer, &[1, 4, 0, fv_type, ty2]);
    let step = [
        ("i", 0),
        ("tfvs", tfvs),
        ("trest", ty),
        ("fv", fv),
        ("fv_type", fv_type),
        ("inf_h", 4),
        ("inf_sort", ty2),
    ];
    let (hdr, mem) = (fx.hdr_fields(), fx.mem_fields(0, 1, 1));
    fx.row("np-seal-memidx-step", &[&hdr, &mem, &step]);
}

#[test]
fn memidx_nil() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    fx.row("np-seal-memidx-nil", &[&[("t", 0)]]);
    fx.rows.accept(&m);
    // Rejected: the chain of member 1 does not start member 0's.
    let mut fx = Fx::new();
    let ty = fx.ty;
    memidx(&mut fx, ty);
    fx.rows.set("np-seal-memidx-nil", 0, "t", 1);
    fx.rows.reject(
        &m,
        &missing("NpMemIdx"),
        Expect::Bus(Bus::NpMemIdx),
        "chain of another member",
    );
}

#[test]
fn memidx_step() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    let ty = fx.ty;
    memidx(&mut fx, ty);
    fx.rows.accept(&m);
    // Rejected: the typed term is not the index binder's annotation.
    let mut fx = Fx::new();
    let ty2 = fx.ty2;
    memidx(&mut fx, ty2);
    let air = air_of(&m, "np-seal-memidx-step");
    fx.rows.reject(
        &m,
        "not an fvar of type",
        Expect::Air(air),
        "wrong annotation",
    );
    // Rejected: no `Get` row for the index binder.
    let mut fx = Fx::new();
    let ty = fx.ty;
    memidx(&mut fx, ty);
    fx.rows.remove("get-last", 0);
    fx.rows.reject(
        &m,
        "missing structural premise Get(",
        Expect::Bus(Bus::Get),
        "no index binder",
    );
}

/// The constructor rows and facts of `Fx` for constructor 0 of member 0, whose member has
/// `nidx` indices.
fn ctor_rows(fx: &mut Fx, nidx: u64, variant: &str) {
    let (dom, nil, ty, ty2) = (fx.dom, fx.nil, fx.ty, fx.ty2);
    fx.rows.row("pi-tail-nil", &[("t", dom)]);
    fx.rows.row("spine-head", &[("e", dom), ("as", nil)]);
    fx.assume_hdr();
    let mut hdr_a = fx.hdr_a_fields();
    if variant == "idlv" {
        // The header's identity universes are `[zero]`, not the constructor's empty array.
        let zero = fx.rows.zero();
        let other = fx.rows.levels(&[zero]);
        hdr_a
            .iter_mut()
            .find(|(name, _)| *name == "idlv")
            .unwrap()
            .1 = other;
    }
    let values: Vec<u64> = hdr_a.iter().map(|&(_, v)| v).collect();
    fx.assume(Bus::NpHdrA, &values);
    fx.assume_mem(0, nidx, 1);
    fx.assume_ctor(0);
    if variant != "untyped" {
        fx.assume(Bus::NpInfer, &[1, 3, 0, dom, ty2]);
    }
    fx.rows.assume(Bus::NpStrip, &[dom, 0, nil, dom]);
    fx.rows.assume(Bus::NpTake, &[nil, 0, nil]);
    if variant != "nostructps" {
        fx.rows.assume(Bus::NpBvarSeq, &[nil, 0]);
    }
    fx.rows.assume(Bus::NpOpen, &[dom, 0, 0, nil, dom]);
    // The former's opening, at other parameters for `ps`.
    let ps = if variant == "ps" {
        fx.rows.exprs(&[dom])
    } else {
        nil
    };
    fx.rows.assume(Bus::NpOpen, &[ty, 0, 0, ps, ty]);
    fx.rows.assume(Bus::NpDropL, &[nil, 0, nil]);
    if variant != "nofields" {
        let sort = fx.sort;
        fx.assume(Bus::NpFields, &[1, 0, 0, sort, 0, nil, nil, 0]);
    }
    let extra = [
        ("heads_body", dom),
        ("heads_head", dom),
        ("heads_args", nil),
        ("typed_h", 3),
        ("typed_sort", ty2),
        ("strip_pre", nil),
        ("strip_body", dom),
        ("strip_head", dom),
        ("strip_args", nil),
        ("strip_ps", nil),
        ("open_ps", nil),
        ("open_rest", dom),
        ("open_tbody", ty),
        ("open_xs", nil),
        ("open_resid", dom),
        ("open_head", dom),
        ("open_args", nil),
        ("open_idx", nil),
    ];
    let hdr = fx.hdr_fields();
    let (mem, ctor) = (fx.mem_fields(0, nidx, 1), fx.ctor_fields());
    fx.row("np-seal-ctor", &[&hdr, &hdr_a, &mem, &ctor, &extra]);
}

#[test]
fn ctor() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 0, "");
    fx.rows.accept(&m);
    // Rejected: the constructor's result has fewer arguments than parameters and indices.
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 1, "");
    let air = air_of(&m, "np-seal-ctor");
    fx.rows.reject(
        &m,
        "argument count",
        Expect::Air(air),
        "missing index argument",
    );
    // Rejected: the fields' universes are not checked (`FieldsAt` missing).
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 0, "nofields");
    fx.rows.reject(
        &m,
        &missing("NpFields"),
        Expect::Bus(Bus::NpFields),
        "no fields",
    );
    // Rejected: `ctorHeads`' head is not the former at the identity universes.
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 0, "idlv");
    let air = air_of(&m, "np-seal-ctor");
    fx.rows
        .reject(&m, "expected constant", Expect::Air(air), "heads universes");
    // Rejected: the constructor's type is not typed (`CtorCertAt.typed`).
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 0, "untyped");
    fx.rows.reject(
        &m,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "untyped",
    );
    // Rejected: the result's leading arguments are not `structPsAt nF nP`.
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 0, "nostructps");
    fx.rows.reject(
        &m,
        &missing("NpBvarSeq"),
        Expect::Bus(Bus::NpBvarSeq),
        "structPsAt",
    );
    // Rejected: the constructor's parameters are not the former's (`opened`, one `ps`).
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 0, "ps");
    fx.rows
        .reject(&m, &missing("NpOpen"), Expect::Bus(Bus::NpOpen), "other ps");
}

/// Members `0 … k-1` with `nctors[t]` constructors each, all typed `Sort 1`.
fn assume_members(fx: &mut Fx, nctors: &[u64]) {
    for (t, &n) in nctors.iter().enumerate() {
        fx.assume_mem(t as u64, 0, n);
    }
}

fn recflag_step(fx: &mut Fx, t: u64, acc: u64, bit: u64) {
    let (block, dom) = (fx.block, fx.dom);
    fx.assume_ctor(t);
    fx.rows.assume(Bus::NpPiDomMent, &[dom, block, bit]);
    let ctor = fx.ctor_fields();
    fx.row(
        "np-seal-recflag-step",
        &[&ctor, &[("t", t), ("acc", acc), ("bit", bit)]],
    );
}

fn recflag_advance(fx: &mut Fx, rule: &str, t: u64, nctors: u64, acc: u64) {
    let (hdr, mem) = (fx.hdr_fields(), fx.mem_fields(t, 0, nctors));
    fx.row(rule, &[&hdr, &mem, &[("acc", acc)]]);
}

/// One member with one recursive constructor: nil, step, close, with `recursive = 1`.
fn recflag_one(fx: &mut Fx, recursive: u64) {
    fx.set_hdr("recursive", recursive);
    fx.assume_hdr();
    assume_members(fx, &[1]);
    fx.row("np-seal-recflag-nil", &[]);
    recflag_step(fx, 0, 0, 1);
    recflag_advance(fx, "np-seal-recflag-close", 0, 1, 1);
}

#[test]
fn recflag_nil() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    fx.row("np-seal-recflag-nil", &[]);
    fx.rows.accept(&m);
    // Rejected: the flag does not start true.
    let mut fx = Fx::new();
    fx.row("np-seal-recflag-nil", &[]);
    recflag_step(&mut fx, 0, 1, 0);
    fx.rows.reject(
        &m,
        &missing("NpRecFlag"),
        Expect::Bus(Bus::NpRecFlag),
        "starts true",
    );
}

#[test]
fn recflag_step_close() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    recflag_one(&mut fx, 1);
    fx.rows.accept(&m);
    // Rejected: the header says nonrecursive while a constructor domain mentions a former.
    let mut fx = Fx::new();
    recflag_one(&mut fx, 0);
    let air = air_of(&m, "np-seal-recflag-close");
    fx.rows.reject(
        &m,
        "differs from the header",
        Expect::Air(air),
        "flag mismatch",
    );
    // Rejected: the step drops the mentioning bit (`step` gives `1`, `close` reads `0`).
    let mut fx = Fx::new();
    fx.assume_hdr();
    assume_members(&mut fx, &[1]);
    fx.row("np-seal-recflag-nil", &[]);
    recflag_step(&mut fx, 0, 0, 1);
    recflag_advance(&mut fx, "np-seal-recflag-close", 0, 1, 0);
    fx.rows.reject(
        &m,
        &missing("NpRecFlag"),
        Expect::Bus(Bus::NpRecFlag),
        "bit dropped",
    );
}

#[test]
fn recflag_next() {
    let m = Mutations::new();
    // Two members without constructors: nil, next past member 0, close after member 1.
    let mut fx = Fx::new();
    fx.set_hdr("k", 2);
    fx.assume_hdr();
    assume_members(&mut fx, &[0, 0]);
    fx.row("np-seal-recflag-nil", &[]);
    recflag_advance(&mut fx, "np-seal-recflag-next", 0, 0, 0);
    recflag_advance(&mut fx, "np-seal-recflag-close", 1, 0, 0);
    fx.rows.accept(&m);
    // Rejected: `next` past the last member skips the header check of `close`.
    let mut fx = Fx::new();
    fx.assume_hdr();
    assume_members(&mut fx, &[0]);
    fx.row("np-seal-recflag-nil", &[]);
    recflag_advance(&mut fx, "np-seal-recflag-next", 0, 0, 0);
    fx.rows.reject(
        &m,
        "past the last member",
        Expect::Bus(Bus::Range12),
        "next at the last member",
    );
}

#[test]
fn memokall() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    fx.row("np-seal-memokall-nil", &[]);
    fx.assume(Bus::NpMemOk, &[0]);
    fx.row("np-seal-memokall-step", &[&[("t", 0)]]);
    fx.rows.accept(&m);
    // Rejected: the loop starts at member 0, so a step at member 1 reads nothing.
    let mut fx = Fx::new();
    fx.row("np-seal-memokall-nil", &[]);
    fx.assume(Bus::NpMemOk, &[1]);
    fx.row("np-seal-memokall-step", &[&[("t", 1)]]);
    fx.rows.reject(
        &m,
        &missing("NpMemOkAll"),
        Expect::Bus(Bus::NpMemOkAll),
        "skips member 0",
    );
    // Rejected: member 0 is not certified.
    let mut fx = Fx::new();
    fx.row("np-seal-memokall-nil", &[]);
    fx.row("np-seal-memokall-step", &[&[("t", 0)]]);
    fx.rows.reject(
        &m,
        &missing("NpMemOk"),
        Expect::Bus(Bus::NpMemOk),
        "member 0 unchecked",
    );
}

#[test]
fn ctorokall() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    fx.row("np-seal-ctorokall-nil", &[]);
    fx.assume(Bus::NpCtorOk, &[0, 0]);
    fx.row("np-seal-ctorokall-step", &[&[("t", 0), ("j", 0)]]);
    fx.assume_mem(0, 0, 1);
    let mem = fx.mem_fields(0, 0, 1);
    fx.row("np-seal-ctorokall-next", &[&mem]);
    fx.rows.accept(&m);
    // Rejected: `next` before the last constructor of member 0 (two constructors, one checked).
    let mut fx = Fx::new();
    fx.row("np-seal-ctorokall-nil", &[]);
    fx.assume(Bus::NpCtorOk, &[0, 0]);
    fx.row("np-seal-ctorokall-step", &[&[("t", 0), ("j", 0)]]);
    fx.assume_mem(0, 0, 2);
    let mem = fx.mem_fields(0, 0, 2);
    fx.row("np-seal-ctorokall-next", &[&mem]);
    fx.rows.reject(
        &m,
        &missing("NpCtorOkAll"),
        Expect::Bus(Bus::NpCtorOkAll),
        "constructor 1 skipped",
    );
    // Rejected: constructor 0 is not certified.
    let mut fx = Fx::new();
    fx.row("np-seal-ctorokall-nil", &[]);
    fx.row("np-seal-ctorokall-step", &[&[("t", 0), ("j", 0)]]);
    fx.rows.reject(
        &m,
        &missing("NpCtorOk"),
        Expect::Bus(Bus::NpCtorOk),
        "constructor 0 unchecked",
    );
}

/// `NpCls(K, c, …)` with `member` (0 outside, else `t + 1`).
fn cls_fields(fx: &mut Fx, c: u64, member: u64) -> Vec<(&'static str, u64)> {
    let (slot, lnil, nil, ty) = (fx.slot, fx.lnil, fx.nil, fx.ty);
    fx.assume(Bus::NpCls, &[c, slot, lnil, nil, 0, 0, member, 1, ty]);
    vec![
        ("c", c),
        ("ind", slot),
        ("lvls", lnil),
        ("ds", nil),
        ("npc", 0),
        ("cls_nidx", 0),
        ("member", member),
        ("cls_nctors", 1),
        ("former_ty", ty),
    ]
}

#[test]
fn seedall() {
    let m = Mutations::new();
    // Class 0 is member 0's, class 1 is outside with its seed certified.
    let mut fx = Fx::new();
    fx.row("np-seal-seedall-nil", &[]);
    let cls = cls_fields(&mut fx, 0, 1);
    fx.row("np-seal-seedall-member", &[&cls]);
    fx.assume(Bus::NpSeedOk, &[1]);
    fx.row("np-seal-seedall-outside", &[&[("c", 1)]]);
    fx.rows.accept(&m);
    // Rejected: an outside class skipped as a member class.
    let mut fx = Fx::new();
    fx.row("np-seal-seedall-nil", &[]);
    let cls = cls_fields(&mut fx, 0, 0);
    fx.row("np-seal-seedall-member", &[&cls]);
    let air = air_of(&m, "np-seal-seedall-member");
    fx.rows.reject(
        &m,
        "skips an outside class",
        Expect::Air(air),
        "outside skipped",
    );
    // Rejected: an outside class without its seed certificate.
    let mut fx = Fx::new();
    fx.row("np-seal-seedall-nil", &[]);
    fx.row("np-seal-seedall-outside", &[&[("c", 0)]]);
    fx.rows.reject(
        &m,
        &missing("NpSeedOk"),
        Expect::Bus(Bus::NpSeedOk),
        "seed unchecked",
    );
    // Rejected: the loop starts at class 0.
    let mut fx = Fx::new();
    fx.row("np-seal-seedall-nil", &[]);
    fx.assume(Bus::NpSeedOk, &[1]);
    fx.row("np-seal-seedall-outside", &[&[("c", 1)]]);
    fx.rows.reject(
        &m,
        &missing("NpSeedAll"),
        Expect::Bus(Bus::NpSeedAll),
        "skips class 0",
    );
}

/// Auxiliary 0 (recursor `k = 1`) with two rules, its rule chain closed at `closed`.
fn auxall(fx: &mut Fx, closed: u64) {
    fx.assume_hdr();
    fx.row("np-seal-auxall-nil", &[]);
    let slot = fx.slot;
    fx.assume(Bus::NpAux, &[0, slot, 0, 2]);
    fx.assume_rec(1, 2);
    fx.assume(Bus::NpAuxRule, &[0, closed]);
    let (hdr, rec) = (fx.hdr_fields(), fx.rec_fields(2));
    let aux = [("a", 0), ("m", slot), ("gnp", 0), ("gnctors", 2)];
    fx.row("np-seal-auxall-step", &[&hdr, &rec, &aux]);
}

#[test]
fn auxall_nil() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    fx.row("np-seal-auxall-nil", &[]);
    fx.rows.accept(&m);
    // Rejected: without the start, auxiliary 0 reads nothing.
    let mut fx = Fx::new();
    auxall(&mut fx, 2);
    fx.rows.remove("np-seal-auxall-nil", 0);
    fx.rows.reject(
        &m,
        &missing("NpAuxAll"),
        Expect::Bus(Bus::NpAuxAll),
        "no start",
    );
}

#[test]
fn auxall_step() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    auxall(&mut fx, 2);
    fx.rows.accept(&m);
    // Rejected: the auxiliary's rule chain stops after one of its two rules.
    let mut fx = Fx::new();
    auxall(&mut fx, 1);
    fx.rows.reject(
        &m,
        &missing("NpAuxRule"),
        Expect::Bus(Bus::NpAuxRule),
        "rule chain open",
    );
}

/// The groups of certificate fields in `NpOk` order.
const GROUPS: [&str; 10] = [
    "header", "members", "ctors", "classes", "root", "gen", "recs", "tables", "iota", "aux",
];

/// The `ok` row of `group` with the facts it reads stated by hand: header `k = 1`, `nRecs = 2`,
/// `nAux = 1`, `nCls = 2`. `drop` leaves out the group's fact of index `drop`.
fn ok_row(fx: &mut Fx, group: &str, drop: Option<usize>) {
    let [k, nrecs, naux, ncls, recursive] = ["k", "nrecs", "naux", "ncls", "recursive"]
        .map(|name| fx.hdr[HDR.iter().position(|n| *n == name).unwrap()]);
    let facts: Vec<(Bus, Vec<u64>)> = match group {
        "header" => vec![],
        "members" => vec![(Bus::NpMemOkAll, vec![k])],
        "ctors" => vec![
            (Bus::NpCtorOkAll, vec![k, 0]),
            (Bus::NpRecFlag, vec![k, 0, recursive]),
        ],
        "classes" => vec![(Bus::NpClasses, vec![])],
        "root" => vec![(Bus::NpRootOk, vec![]), (Bus::NpSeedAll, vec![ncls])],
        "gen" => vec![(Bus::NpGen, vec![])],
        "recs" => vec![(Bus::NpRecsDone, vec![])],
        "tables" => vec![(Bus::NpTablesDone, vec![])],
        "iota" => vec![(Bus::NpIotaAll, vec![nrecs, 0])],
        "aux" => vec![(Bus::NpAuxAll, vec![naux])],
        _ => unreachable!(),
    };
    for (i, (bus, values)) in facts.into_iter().enumerate() {
        if drop != Some(i) {
            fx.assume(bus, &values);
        }
    }
    let rule = format!("np-seal-ok-{group}");
    if matches!(group, "classes" | "gen" | "recs" | "tables") {
        fx.row(&rule, &[]);
    } else {
        fx.assume_hdr();
        let hdr = fx.hdr_fields();
        fx.row(&rule, &[&hdr]);
    }
}

/// Each `ok` row gives its group's fact from the facts it reads; without one of them it is
/// refused at that fact.
#[test]
fn ok() {
    let m = Mutations::new();
    for group in GROUPS {
        let mut fx = Fx::new();
        ok_row(&mut fx, group, None);
        fx.rows.accept(&m);
    }
    let read = [
        ("members", 0, "NpMemOkAll", Bus::NpMemOkAll),
        ("ctors", 0, "NpCtorOkAll", Bus::NpCtorOkAll),
        ("ctors", 1, "NpRecFlag", Bus::NpRecFlag),
        ("classes", 0, "NpClasses", Bus::NpClasses),
        ("root", 0, "NpRootOk", Bus::NpRootOk),
        ("root", 1, "NpSeedAll", Bus::NpSeedAll),
        ("gen", 0, "NpGen", Bus::NpGen),
        ("recs", 0, "NpRecsDone", Bus::NpRecsDone),
        ("tables", 0, "NpTablesDone", Bus::NpTablesDone),
        ("iota", 0, "NpIotaAll", Bus::NpIotaAll),
        ("aux", 0, "NpAuxAll", Bus::NpAuxAll),
    ];
    for (group, i, name, bus) in read {
        let mut fx = Fx::new();
        ok_row(&mut fx, group, Some(i));
        fx.rows.reject(&m, &missing(name), Expect::Bus(bus), group);
    }
    // Rejected: the header group without a header.
    let mut fx = Fx::new();
    let hdr = fx.hdr_fields();
    fx.row("np-seal-ok-header", &[&hdr]);
    fx.rows
        .reject(&m, &missing("NpHdr"), Expect::Bus(Bus::NpHdr), "no header");
    // Rejected: the constructor group with the flag closed at the other value.
    let mut fx = Fx::new();
    fx.assume(Bus::NpRecFlag, &[1, 0, 1]);
    ok_row(&mut fx, "ctors", Some(1));
    fx.rows.reject(
        &m,
        &missing("NpRecFlag"),
        Expect::Bus(Bus::NpRecFlag),
        "flag 1",
    );
}

/// `certified` reads `NpOk(K, g)` for every group; each missing group is refused.
#[test]
fn certified() {
    let m = Mutations::new();
    for drop in std::iter::once(None).chain((0..GROUPS.len()).map(Some)) {
        let mut fx = Fx::new();
        for g in 0..GROUPS.len() {
            if drop != Some(g) {
                fx.assume(Bus::NpOk, &[g as u64]);
            }
        }
        fx.row("np-seal-certified", &[]);
        match drop {
            None => {
                fx.rows.accept(&m);
            }
            Some(g) => fx
                .rows
                .reject(&m, &missing("NpOk"), Expect::Bus(Bus::NpOk), GROUPS[g]),
        }
    }
}

// The restored specification fold, admission and publication rows. Their honest traces also
// read relations this harness cannot provide (`BlockHash`, `BlockAxioms` and `AxiomUnion` from
// hashed block expressions; the interface fold, spans and batch mode from a boundary): the
// controls name those buses as `infra` and check every other bus exactly.

fn digest(rows: &mut Rows, rule: &str, nth: usize, field: &str, d: hash::Digest) {
    let row = rows.nth(rule, nth);
    row.fields
        .insert(field.into(), Field::Digest(hash::to_u32s(&d)));
}

fn slot_name(fx: &Fx, slot: u64) -> hash::Digest {
    hash::from_u32s(fx.rows.certificate().slots.rows[slot as usize].node.name)
}

fn slot_rank(fx: &Fx, slot: u64) -> u64 {
    let role = &fx.rows.certificate().slots.rows[slot as usize].node.role;
    role.admission_rank().expect("an admitted slot")
}

/// The id of the empty axiom set, the block axioms of a type that mentions no outside constant.
fn empty_axioms(fx: &Fx) -> u64 {
    let empty = hash::to_u32s(&hash::axiom_set(&[]).unwrap());
    let sets = &fx.rows.certificate().stores.axiom_sets;
    sets.iter().find(|set| set.digest == empty).unwrap().id
}

fn slot_ax(fx: &Fx, slot: u64) -> u64 {
    fx.rows.certificate().slots.rows[slot as usize].node.ax
}

/// `vlean-refcheck` on the rows with the facts of [`Fx::assume`].
fn replay(fx: &Fx) -> Result<(), String> {
    let named: Vec<(&str, Vec<u64>)> = fx
        .facts
        .iter()
        .map(|(bus, values)| {
            let decl = DECLS.iter().find(|decl| decl.bus == *bus).unwrap();
            (decl.name, values.clone())
        })
        .collect();
    vlean_refcheck::check_assuming(fx.rows.certificate(), &named)
        .map(drop)
        .map_err(|e| e.to_string())
}

/// The failing AIRs, and the unbalanced buses besides the assumed facts' and `infra`.
fn verdict(fx: &Fx, m: &Mutations, infra: &[Bus]) -> (BTreeSet<String>, BTreeSet<u16>) {
    let traces = fx.rows.traces(m);
    let known: BTreeSet<u16> = fx
        .facts
        .iter()
        .map(|(bus, _)| bus.index())
        .chain(infra.iter().map(|bus| bus.index()))
        .collect();
    let extra = unbalanced_messages(m, &traces)
        .into_iter()
        .map(|(bus, _)| bus)
        .filter(|bus| !known.contains(bus))
        .collect();
    (m.failing_airs(&traces), extra)
}

fn accept_modulo(fx: &Fx, m: &Mutations, infra: &[Bus]) {
    replay(fx).unwrap_or_else(|e| panic!("replay: {e}"));
    assert_eq!(verdict(fx, m, infra), (BTreeSet::new(), BTreeSet::new()));
}

fn reject_modulo(fx: &Fx, m: &Mutations, reason: &str, expected: Expect, infra: &[Bus]) {
    let error = replay(fx).expect_err(reason);
    assert!(error.contains(reason), "{reason}: {error}");
    let (airs, buses) = verdict(fx, m, infra);
    match expected {
        Expect::Air(air) => assert_eq!((airs, buses), ([air.to_string()].into(), BTreeSet::new())),
        Expect::Bus(bus) => assert_eq!((airs, buses), (BTreeSet::new(), [bus.index()].into())),
    }
}

/// The axiom-set buses the spec rows read with ids only the prover can give: `BlockAxioms` of a
/// leaf type is the circuit's reserved empty set `0`, and the prover shifts every certificate
/// set id by one (`vlean_prove::kernel::normalize`), so no certificate field can name it; the
/// witness fills these columns for the family rows (`type-axioms`), not yet for the seal rows.
const HASHED: [Bus; 2] = [Bus::BlockAxioms, Bus::AxiomUnion];

/// The `bldigest` row of `slot`'s type in the block, which provides `BlockHash` and
/// `BlockAxioms` for it.
fn block_digest(fx: &mut Fx, slot: u64) {
    let ty = fx.rows.certificate().slots.rows[slot as usize].node.ty;
    let d = relative(fx, slot);
    let block = fx.block;
    fx.rows.row("bldigest", &[("e", ty), ("block", block)]);
    digest(&mut fx.rows, "bldigest", 0, "D", d);
}

#[test]
fn spec_nil() {
    let m = Mutations::new();
    for wrong in [false, true] {
        let mut fx = Fx::new();
        fx.assume_hdr();
        let hdr = fx.hdr_fields();
        fx.row("np-seal-spec-nil", &[&hdr]);
        let initial = hash::hash_tagged(hash::tag::ADDR_BLOCK, &[0, 0, 1], &[]).unwrap();
        let chain = if wrong { hash::ZERO } else { initial };
        digest(&mut fx.rows, "np-seal-spec-nil", 0, "chain", chain);
        if wrong {
            // Rejected: the fold does not start at the block header.
            let air = air_of(&m, "np-seal-spec-nil");
            fx.rows
                .reject(&m, "wrong block header", Expect::Air(air), "spec-nil");
        } else {
            fx.rows.accept(&m);
        }
    }
}

const RELATIVE: hash::Digest = [hash::F::ONE; 8];

/// The block-relative digest of `Nat`'s type `Sort 1`, or of `const Nat []` (block member 0),
/// the type of `Nat.zero`.
fn relative(fx: &Fx, slot: u64) -> hash::Digest {
    if slot == fx.slot {
        hash::expr_sort(&hash::level_succ(&hash::level_zero()))
    } else {
        hash::expr_self(0, &hash::level_list(&[]).unwrap()).unwrap()
    }
}

/// `spec-ctor-nil` for member 0 (slot `Nat`, one constructor) with its `chain` digest, or a
/// wrong one.
fn build_spec_ctor_nil(fx: &mut Fx, wrong: bool) {
    let (block, nil, dom, slot) = (fx.block, fx.nil, fx.dom, fx.slot);
    fx.rows.row(
        "get-last",
        &[("a", block), ("p", nil), ("e", dom), ("i", 0)],
    );
    fx.assume_mem(0, 0, 1);
    let mem = fx.mem_fields(0, 0, 1);
    let ax = empty_axioms(fx);
    let extra = [("entry", dom), ("parent", slot), ("type_axioms", ax)];
    fx.row("np-seal-spec-ctor-nil", &[&mem, &extra]);
    let name = slot_name(fx, slot);
    let rel = relative(fx, slot);
    let chain = hash::hash_tagged(hash::tag::IND_SPEC, &[1], &[name, rel]).unwrap();
    digest(&mut fx.rows, "np-seal-spec-ctor-nil", 0, "relative", rel);
    let chain = if wrong { RELATIVE } else { chain };
    digest(&mut fx.rows, "np-seal-spec-ctor-nil", 0, "chain", chain);
}

#[test]
fn spec_ctor_nil() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    build_spec_ctor_nil(&mut fx, false);
    let slot = fx.slot;
    block_digest(&mut fx, slot);
    accept_modulo(&fx, &m, &HASHED);
    // Rejected: the member's entry is not `IND_SPEC [nctors]; name, relative type`.
    let mut fx = Fx::new();
    build_spec_ctor_nil(&mut fx, true);
    let slot = fx.slot;
    block_digest(&mut fx, slot);
    let air = air_of(&m, "np-seal-spec-ctor-nil");
    reject_modulo(
        &fx,
        &m,
        "wrong nested specification chain",
        Expect::Air(air),
        &HASHED,
    );
}

/// `spec-ctor-step` for constructor 0 of member 0 with constructor slot `ctor`.
fn build_spec_ctor_step(fx: &mut Fx, ctor: u64) {
    let (block, nil, dom, slot) = (fx.block, fx.nil, fx.dom, fx.slot);
    fx.rows.row(
        "get-last",
        &[("a", block), ("p", nil), ("e", dom), ("i", 0)],
    );
    fx.assume(Bus::NpCtorE, &[0, 0, ctor, 0, dom, dom]);
    let previous = hash::hash_tagged(hash::tag::IND_SPEC, &[1], &[]).unwrap();
    let (own, prior) = (slot_ax(fx, ctor), slot_ax(fx, slot));
    fx.assume(
        Bus::NpCtorSpec,
        &[
            &[0, 0][..],
            &hash::to_u32s(&previous).map(u64::from),
            &[prior],
        ]
        .concat(),
    );
    let fields = [
        ("t", 0),
        ("j", 0),
        ("ctor", ctor),
        ("nf", 0),
        ("ctor_type", dom),
        ("ctor_type_r", dom),
        ("entry", dom),
        ("parent", slot),
        ("type_axioms", own),
        ("prior_axioms", prior),
        ("next_axioms", own),
    ];
    fx.row("np-seal-spec-ctor-step", &[&fields]);
    let name = slot_name(fx, ctor);
    let rel = relative(fx, ctor);
    let chain = hash::compress(&hash::compress(&previous, &name), &rel);
    for (field, d) in [("relative", rel), ("previous", previous), ("chain", chain)] {
        digest(&mut fx.rows, "np-seal-spec-ctor-step", 0, field, d);
    }
}

#[test]
fn spec_ctor_step() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    let ctor = fx.ctor_slot;
    build_spec_ctor_step(&mut fx, ctor);
    block_digest(&mut fx, ctor);
    accept_modulo(&fx, &m, &HASHED);
    // Rejected: the folded entry is the inductive, not a constructor.
    let mut fx = Fx::new();
    let slot = fx.slot;
    build_spec_ctor_step(&mut fx, slot);
    block_digest(&mut fx, slot);
    let air = air_of(&m, "np-seal-spec-ctor-step");
    reject_modulo(
        &fx,
        &m,
        "expected a public constructor",
        Expect::Air(air),
        &HASHED,
    );
}

/// `spec-member` for member `t` of the one-member block.
fn build_spec_member(fx: &mut Fx, t: u64) {
    let slot = fx.slot;
    let ax = slot_ax(fx, slot);
    let (previous, ctor_spec) = ([hash::F::ONE; 8], [hash::F::ZERO; 8]);
    let words = |d: &hash::Digest| hash::to_u32s(d).map(u64::from);
    fx.assume_mem(t, 0, 1);
    fx.assume(
        Bus::NpSpec,
        &[&[t, 0][..], &words(&previous), &[ax]].concat(),
    );
    fx.assume(
        Bus::NpCtorSpec,
        &[&[t, 1][..], &words(&ctor_spec), &[ax]].concat(),
    );
    let mem = fx.mem_fields(t, 0, 1);
    let extra = [
        ("offset", 0),
        ("prior_axioms", ax),
        ("member_axioms", ax),
        ("next_axioms", ax),
    ];
    fx.row("np-seal-spec-member", &[&mem, &extra]);
    digest(&mut fx.rows, "np-seal-spec-member", 0, "previous", previous);
    digest(
        &mut fx.rows,
        "np-seal-spec-member",
        0,
        "ctor_spec",
        ctor_spec,
    );
}

#[test]
fn spec_member() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    build_spec_member(&mut fx, 0);
    accept_modulo(&fx, &m, &HASHED);
    // Rejected: a member past the block's formers.
    let mut fx = Fx::new();
    build_spec_member(&mut fx, 1);
    reject_modulo(&fx, &m, "out of range", Expect::Bus(Bus::Range12), &HASHED);
}

// The harness maps store ids of assumed facts through the prover's repacking, but not axiom-set
// ids; facts with an `AX` field are checked by bus (`accept_modulo`, `reject_modulo`).
#[test]
fn spec_root() {
    let m = Mutations::new();
    for stated in [true, false] {
        let mut fx = Fx::new();
        let ax = slot_ax(&fx, fx.slot);
        let chain = [hash::F::ONE; 8];
        let words = hash::to_u32s(&chain).map(u64::from);
        if stated {
            fx.assume(Bus::NpSpec, &[&[1, 1][..], &words, &[ax]].concat());
        }
        fx.row("np-seal-spec-root", &[&[("offset", 1), ("ax", ax)]]);
        digest(&mut fx.rows, "np-seal-spec-root", 0, "chain", chain);
        if stated {
            accept_modulo(&fx, &m, &[]);
        } else {
            // Rejected: no fold over the members.
            reject_modulo(&fx, &m, &missing("NpSpec"), Expect::Bus(Bus::NpSpec), &[]);
        }
    }
}

/// The admission and publication buses the boundary and the header provide or consume.
const ADMISSION: [Bus; 4] = [
    Bus::InterfaceAdmission,
    Bus::AdmissionSpan,
    Bus::BatchMode,
    Bus::NpAnchor,
];

const ROOT: hash::Digest = [hash::F::ONE; 8];

/// The admission row at rank `Q` with its facts; `certified` keys the certified fact.
fn build_adm(fx: &mut Fx, certified: u64, chain: hash::Digest) {
    let ax = slot_ax(fx, fx.slot);
    let root = hash::to_u32s(&ROOT).map(u64::from);
    fx.assume_hdr();
    let block = fx.block;
    fx.rows.assume(Bus::NpCertified, &[block, certified]);
    if certified == FIRST {
        fx.facts.push((Bus::NpCertified, vec![block, certified]));
    }
    fx.assume(Bus::NpBlockRoot, &[&root[..], &[ax]].concat());
    fx.assume(
        Bus::NpOuter,
        &[&[2, 1, 1][..], &hash::to_u32s(&chain).map(u64::from)].concat(),
    );
    let hdr = fx.hdr_fields();
    let fields = [&fx.key()[..], &hdr, &[("block_axioms", ax), ("offset", 1)]].concat();
    fx.rows.ranked("np-seal-adm", Q, &fields);
    digest(&mut fx.rows, "np-seal-adm", 0, "root", ROOT);
    digest(&mut fx.rows, "np-seal-adm", 0, "chain", chain);
}

/// The sum of the counts of every `bus` message in `fx`'s traces.
fn bus_sum(fx: &Fx, m: &Mutations, bus: Bus) -> HashMap<Vec<u32>, hash::F> {
    let traces = fx.rows.traces(m);
    let mut sums = HashMap::new();
    m.each_row(&traces, |air, values| {
        for interaction in &m.vk.inner.per_air[air].symbolic_constraints.interactions {
            let count = values[interaction.count];
            if interaction.bus_index == bus.index() && count != hash::F::ZERO {
                let message = interaction
                    .message
                    .iter()
                    .map(|&i| values[i].as_canonical_u32())
                    .collect();
                *sums.entry(message).or_insert(hash::F::ZERO) += count;
            }
        }
    });
    sums
}

#[test]
fn adm() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    build_adm(&mut fx, FIRST, ROOT);
    // Accepted, the anchor waiting for its header: both checkers count it as provided once.
    let error = replay(&fx).expect_err("the anchor has no header");
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
    assert_eq!(
        verdict(&fx, &m, &ADMISSION),
        (BTreeSet::new(), BTreeSet::new())
    );
    // The anchor is provided exactly once (a fixed multiplicity, not a witness count): a
    // second header under `K` is one reader too many.
    let anchors = bus_sum(&fx, &m, Bus::NpAnchor);
    assert_eq!(
        anchors.values().copied().collect::<Vec<_>>(),
        vec![hash::F::NEG_ONE]
    );
    // Rejected: the certified fact is another key's.
    let mut fx = Fx::new();
    build_adm(&mut fx, FIRST + 1, ROOT);
    reject_modulo(
        &fx,
        &m,
        &missing("NpCertified"),
        Expect::Bus(Bus::NpCertified),
        &ADMISSION,
    );
    // Rejected: the publication chain ends off the block root.
    let mut fx = Fx::new();
    build_adm(&mut fx, FIRST, hash::ZERO);
    let air = air_of(&m, "np-seal-adm");
    reject_modulo(&fx, &m, "ends off the root", Expect::Air(air), &ADMISSION);
    // Rejected: the admission is not at the header's seal rank.
    let mut fx = Fx::new();
    fx.set_hdr("q", Q + 1);
    build_adm(&mut fx, FIRST, ROOT);
    let air = air_of(&m, "np-seal-adm");
    reject_modulo(&fx, &m, "seal rank", Expect::Air(air), &ADMISSION);
}

const CTOR_SPEC: hash::Digest = [hash::F::TWO; 8];

/// The admission and the publication of member 0 (`Nat`, its recursor `Nat.rec`, its
/// constructor `Nat.zero` with rule 0), all at rank `Q`, the publication keyed by
/// `(block, first)`. One recursor and one rule, so the outer chain closes at recursor 1.
fn publication(fx: &mut Fx, first: u64, ctor: u64) {
    // The rows publish `Nat`'s own slots at their admission rank; `Nat.rec` has one universe
    // more than `Nat` (`large = 1`).
    let q = slot_rank(fx, fx.slot);
    fx.set_hdr("q", q);
    fx.set_hdr("large", 1);
    fx.set_hdr("nrecs", 1);
    let initial = hash::hash_tagged(hash::tag::ADDR_BLOCK, &[0, 0, 1], &[]).unwrap();
    let root = hash::compress(&initial, &CTOR_SPEC);
    let ax = slot_ax(fx, fx.slot);
    let words = |d: &hash::Digest| hash::to_u32s(d).map(u64::from);
    let (block, dom, nil, slot, rec_slot) = (fx.block, fx.dom, fx.nil, fx.slot, fx.rec_slot);
    fx.assume_hdr();
    fx.assume(Bus::NpCertified, &[]);
    fx.assume(Bus::NpBlockRoot, &[&words(&root)[..], &[ax]].concat());
    let hdr = fx.hdr_fields();
    let fields = [&fx.key()[..], &hdr, &[("block_axioms", ax), ("offset", 1)]].concat();
    fx.rows.ranked("np-seal-adm", q, &fields);
    digest(&mut fx.rows, "np-seal-adm", 0, "root", root);
    digest(&mut fx.rows, "np-seal-adm", 0, "chain", root);
    // The publication rows' own key and facts.
    let key = [("block", block), ("first", first)];
    let stated = |fx: &mut Fx, bus: Bus, values: &[u64]| {
        let values = [&[block, first], values].concat();
        fx.rows.assume(bus, &values);
        fx.facts.push((bus, values));
    };
    if first != FIRST {
        let hdr = fx.hdr;
        stated(fx, Bus::NpHdr, &hdr);
        stated(fx, Bus::NpBlockRoot, &[&words(&root)[..], &[ax]].concat());
    }
    let rec_type = fx.rec_type;
    stated(
        fx,
        Bus::NpRecE,
        &[0, rec_slot, 0, 0, 1, rec_type, 0, rec_type],
    );
    stated(
        fx,
        Bus::NpCtorSpec,
        &[&[0, 1][..], &words(&CTOR_SPEC), &[ax]].concat(),
    );
    stated(fx, Bus::NpRuleE, &[0, 0, ctor, 0, dom, dom]);
    stated(fx, Bus::NpCtorE, &[0, 0, ctor, 0, dom, dom]);
    fx.rows.row(
        "get-last",
        &[("a", block), ("p", nil), ("e", dom), ("i", 0)],
    );
    let (hdr, rec) = (fx.hdr_fields(), fx.rec_fields(1));
    let common = [&key[..], &hdr, &rec, &[("i", 0), ("offset", 0), ("ax", ax)]].concat();
    let type_fields = [
        ("total", 0),
        ("c", slot),
        ("entry", dom),
        ("ctor_axioms", ax),
    ];
    fx.rows.ranked(
        "np-seal-publish-type",
        q,
        &[&common[..], &type_fields].concat(),
    );
    let ctor_fields = [
        ("j", 0),
        ("ctor", ctor),
        ("nf", 0),
        ("ctor_type", dom),
        ("ctor_type_r", dom),
        ("nfields", 0),
        ("rhs", dom),
        ("gen", dom),
    ];
    fx.rows.ranked(
        "np-seal-publish-ctor",
        q,
        &[&common[..], &ctor_fields].concat(),
    );
    for (rule, field, d) in [
        ("np-seal-publish-type", "root", root),
        ("np-seal-publish-type", "spec", initial),
        ("np-seal-publish-type", "ctor_spec", CTOR_SPEC),
        ("np-seal-publish-type", "rules", hash::ZERO),
        ("np-seal-publish-ctor", "root", root),
        ("np-seal-publish-ctor", "previous", hash::ZERO),
    ] {
        digest(&mut fx.rows, rule, 0, field, d);
    }
}

/// The unbalanced messages of `bus` in `fx`'s traces.
fn unbalanced_on(fx: &Fx, m: &Mutations, bus: Bus) -> usize {
    let traces = fx.rows.traces(m);
    unbalanced_messages(m, &traces)
        .into_iter()
        .filter(|(b, _)| *b == bus.index())
        .count()
}

/// The publication chain closes only under the admitted key: published slots under another key
/// leave the admission's outer chain open (`NpOuter`). The rows' addresses are not the nested
/// block's (the harness has no nested member slots), so the publication AIR fails in both runs;
/// this control reads only the chain.
#[test]
fn publish_key() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    let ctor = fx.ctor_slot;
    publication(&mut fx, FIRST, ctor);
    let error = replay(&fx).expect_err("the anchor has no header");
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
    assert_eq!(unbalanced_on(&fx, &m, Bus::NpOuter), 0);
    let mut fx = Fx::new();
    publication(&mut fx, FIRST + 1, ctor);
    assert_eq!(unbalanced_on(&fx, &m, Bus::NpOuter), 4);
}

/// A change to one published slot's store record.
type SlotMutation = fn(&mut vlean_cert::Slot);

/// The publication rows' own checks, as `vlean-refcheck` replays them.
#[test]
fn publish_fields() {
    let reject = |fx: &mut Fx, reason: &str| {
        let error = replay(fx).expect_err(reason);
        assert!(error.contains(reason), "{reason}: {error}");
    };
    // The publication is at the header's seal rank.
    let mut fx = Fx::new();
    let ctor = fx.ctor_slot;
    publication(&mut fx, FIRST, ctor);
    let q = fx.hdr[0];
    fx.rows.nth("np-seal-publish-type", 0).rank = Some(q + 1);
    reject(&mut fx, "seal rank");
    // Each published slot attribute of `withTypes`/`auxTypes` (`Block.lean:83–106`,
    // `NestedPublicData.lean:53–74`): kind, universe count, public at the seal rank, no value.
    let mutations: [(&str, SlotMutation, &str); 3] = [
        ("rec_slot", |s| s.kind = SlotKind::Axiom, "wrong kind"),
        ("slot", |s| s.kind = SlotKind::Constructor, "wrong kind"),
        ("ctor", |s| s.kind = SlotKind::Recursor, "wrong kind"),
    ];
    for (which, mutate, reason) in mutations {
        let mut fx = Fx::new();
        publication(&mut fx, FIRST, ctor);
        let id = match which {
            "rec_slot" => fx.rec_slot,
            "slot" => fx.slot,
            _ => fx.ctor_slot,
        };
        mutate(&mut fx.rows.certificate_mut().slots.rows[id as usize].node);
        reject(&mut fx, reason);
    }
    // The recursor's universe count is the block's plus `large`.
    let mut fx = Fx::new();
    publication(&mut fx, FIRST, ctor);
    let mut hdr = fx.hdr;
    hdr[3] = 0;
    fx.assume(Bus::NpHdr, &hdr);
    let row = fx.rows.nth("np-seal-publish-type", 0);
    row.fields.insert("large".into(), Field::Integer(0));
    reject(&mut fx, "wrong universe count");
    // At most 99 auxiliary recursors: the hundredth has no two-digit name (`rec_100`).
    let mut fx = Fx::new();
    publication(&mut fx, FIRST, ctor);
    let (rec_slot, rec_type) = (fx.rec_slot, fx.rec_type);
    fx.assume(
        Bus::NpRecE,
        &[100, rec_slot, 0, 0, 1, rec_type, 0, rec_type],
    );
    // The admission row reads the end of the outer chain this mutation breaks.
    fx.rows.remove("np-seal-adm", 0);
    let row = fx.rows.nth("np-seal-publish-type", 0);
    row.rule = "np-seal-publish-aux".into();
    for field in ["ctor_spec", "ctor_axioms"] {
        row.fields.remove(field);
    }
    for (field, value) in [
        ("i", 100),
        ("rec_two_digits", 1),
        ("rec_tens", 10),
        ("rec_ones", 0),
    ] {
        row.fields.insert(field.into(), Field::Integer(value));
    }
    reject(&mut fx, "wrong auxiliary recursor digits");
    // An auxiliary rule is not an original member's.
    let mut fx = Fx::new();
    publication(&mut fx, FIRST, ctor);
    fx.rows.nth("np-seal-publish-ctor", 0).rule = "np-seal-publish-rule".into();
    for field in ["nf", "ctor_type", "ctor_type_r"] {
        fx.rows.nth("np-seal-publish-rule", 0).fields.remove(field);
    }
    reject(&mut fx, "wrong side");
    // An auxiliary recursor comes after the original members.
    let mut fx = Fx::new();
    publication(&mut fx, FIRST, ctor);
    // The admission row reads the end of the outer chain this mutation breaks.
    fx.rows.remove("np-seal-adm", 0);
    let row = fx.rows.nth("np-seal-publish-type", 0);
    row.rule = "np-seal-publish-aux".into();
    for field in ["ctor_spec", "ctor_axioms"] {
        row.fields.remove(field);
    }
    for (field, value) in [("rec_two_digits", 0), ("rec_tens", 0), ("rec_ones", 1)] {
        row.fields.insert(field.into(), Field::Integer(value));
    }
    reject(&mut fx, "wrong side");
}

/// Member 0 with one parameter and one index (`recPrefix = 1`, so the major binder is under
/// `mi = 2` binders): the recursor type `Sort 1 → Sort 1 → (x : T (bvar 1)) → Sort 1`, whose
/// major domain's one argument is `leadingParams 1 2 = [bvar 1]`, and the index chain of the one
/// index binder `fvar 1 : Sort 1`. `variant` changes one read: `shlv` (the header's shifted
/// universes are not the head's), `rec` (the recursor entry is another index's), `untyped`
/// (`formersTyped` missing).
fn member_params(fx: &mut Fx, variant: &str) {
    fx.set_hdr("np", 1);
    let (ty, ty2, nil, slot, lnil) = (fx.ty, fx.ty2, fx.nil, fx.slot, fx.lnil);
    let head = fx.rows.cnst(slot, lnil);
    let one = fx.rows.bvar(1);
    let dom = fx.rows.app(head, one);
    let major = fx.rows.pi(dom, ty);
    let inner = fx.rows.pi(ty, major);
    let rec_type = fx.rows.pi(ty, inner);
    let args = fx.rows.exprs(&[one]);
    let p0 = fx.rows.fvar(0, ty);
    let fv = fx.rows.fvar(1, ty);
    let prefix = fx.rows.exprs(&[p0]);
    let tfvs = fx.rows.exprs(&[p0, fv]);
    let ds = fx.rows.exprs(&[ty, ty]);
    fx.rows.row("pi-tail-nil", &[("t", major)]);
    for (t, body, n) in [(inner, major, 1), (rec_type, inner, 2)] {
        let step = [("t", t), ("body", body), ("tail", major), ("n", n)];
        fx.rows.row("pi-tail-step", &step);
    }
    fx.rows.row("spine-head", &[("e", head), ("as", nil)]);
    let app = [
        ("e", dom),
        ("f", head),
        ("a", one),
        ("h", head),
        ("as", nil),
        ("as_prime", args),
    ];
    fx.rows.row("spine-app", &app);
    fx.rows.row(
        "get-last",
        &[("a", tfvs), ("p", prefix), ("e", fv), ("i", 1)],
    );
    fx.row("np-seal-memidx-nil", &[&[("t", 0)]]);
    fx.assume_hdr();
    let mut hdr_a = fx.hdr_a_fields();
    if variant == "shlv" {
        let zero = fx.rows.zero();
        let other = fx.rows.levels(&[zero]);
        hdr_a
            .iter_mut()
            .find(|(name, _)| *name == "shlv")
            .unwrap()
            .1 = other;
    }
    let values: Vec<u64> = hdr_a.iter().map(|&(_, v)| v).collect();
    fx.assume(Bus::NpHdrA, &values);
    fx.assume_mem(0, 1, 1);
    let r = if variant == "rec" { 1 } else { 0 };
    let rec_slot = fx.rec_slot;
    fx.assume(Bus::NpRecE, &[r, rec_slot, 0, 0, 1, rec_type, 0, rec_type]);
    fx.rows.assume(Bus::NpPiAll, &[ty, 2, ds, ty]);
    fx.rows.assume(Bus::NpTake, &[args, 1, args]);
    fx.rows.assume(Bus::NpBvarSeq, &[args, 2]);
    if variant != "untyped" {
        fx.assume(Bus::NpInfer, &[0, 3, 0, ty, ty2]);
    }
    fx.rows.assume(Bus::NpStrip, &[ty, 2, ds, ty]);
    fx.rows.assume(Bus::NpOpen, &[ty, 1, 0, nil, ty]);
    fx.rows.assume(Bus::NpOpen, &[ty, 2, 0, tfvs, ty]);
    fx.assume(Bus::NpInfer, &[1, 4, 1, ty, ty2]);
    let (hdr, mem) = (fx.hdr_fields(), fx.mem_fields(0, 1, 1));
    let step = [
        ("i", 0),
        ("tfvs", tfvs),
        ("trest", ty),
        ("fv", fv),
        ("fv_type", ty),
        ("inf_h", 4),
        ("inf_sort", ty2),
    ];
    fx.row("np-seal-memidx-step", &[&hdr, &mem, &step]);
    let rec = [
        ("rec_slot", rec_slot),
        ("rec_nidx", 0),
        ("rec_tgt", 0),
        ("rec_nrules", 1),
        ("rec_type", rec_type),
        ("rec_cls", 0),
        ("rec_gty", rec_type),
    ];
    let extra = [
        ("tele_ds", ds),
        ("tele_res", ty),
        ("major", major),
        ("major_dom", dom),
        ("major_head", head),
        ("major_args", args),
        ("major_lead", args),
        ("typed_h", 3),
        ("typed_sort", ty2),
        ("strip_ds", ds),
        ("strip_body", ty),
        ("open_body", ty),
    ];
    fx.row("np-seal-member", &[&hdr, &hdr_a, &mem, &rec, &extra]);
}

#[test]
fn member_with_parameters_and_indices() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    member_params(&mut fx, "");
    fx.rows.accept(&m);
    // Rejected: the major binder's head is not the former at the shifted universes.
    let mut fx = Fx::new();
    member_params(&mut fx, "shlv");
    let air = air_of(&m, "np-seal-member");
    fx.rows
        .reject(&m, "expected constant", Expect::Air(air), "head universes");
    // Rejected: the recursor read is not member 0's.
    let mut fx = Fx::new();
    member_params(&mut fx, "rec");
    fx.rows.reject(
        &m,
        &missing("NpRecE"),
        Expect::Bus(Bus::NpRecE),
        "other recursor",
    );
    // Rejected: `formersTyped` missing.
    let mut fx = Fx::new();
    member_params(&mut fx, "untyped");
    fx.rows.reject(
        &m,
        &missing("NpInfer"),
        Expect::Bus(Bus::NpInfer),
        "untyped former",
    );
}
