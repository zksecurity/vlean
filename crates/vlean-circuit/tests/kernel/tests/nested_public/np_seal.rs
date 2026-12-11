//! Controls of the `seal` rules (`docs/nested-public/seal.md`): per rule, an accepted control and
//! rejected controls built with `super::harness::Rows`. The facts of the other families are
//! stated by hand.
use std::collections::{BTreeSet, HashMap};

use p3_field::PrimeField32;
use vlean_circuit::air::Bus;
use vlean_circuit::rule::nested_public::contract::DECLS;

use super::harness::{air_of, dropping, unbalanced_messages, Rows};
use super::*;

/// The rules of `docs/nested-public/seal.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-seal-member",
    "np-seal-memidx-nil",
    "np-seal-memidx-step",
    "np-seal-ctor",
    "np-seal-recflag-nil",
    "np-seal-recflag-hit",
    "np-seal-recflag-miss",
    "np-seal-recflag-next",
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
        if super::harness::dropped(bus, &values) {
            return;
        }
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
    let probe = Fx::new();
    let (ty, nil) = (probe.ty, probe.nil);
    // Rejected: no `formerTelescopes` (`NpPiAll`).
    let fx = dropping(|bus, _| bus == Bus::NpPiAll, || member_with(|_, _| {}));
    let bus = Expect::Bus(Bus::NpPiAll);
    fx.rows.reject(&m, &missing("NpPiAll"), bus, "no telescope");
    // Rejected: the telescope ends in `const T []`, not a sort.
    let fx = dropping(
        move |bus, v| bus == Bus::NpPiAll && v[3] == ty,
        || {
            member_with(|fx, extra| {
                let (ty, nil, dom) = (fx.ty, fx.nil, fx.dom);
                fx.rows.assume(Bus::NpPiAll, &[ty, 0, nil, dom]);
                extra.retain(|(name, _)| *name != "tele_res");
                extra.push(("tele_res", dom));
            })
        },
    );
    let air = air_of(&m, "np-seal-member");
    fx.rows.reject(
        &m,
        "tele_res is not a sort",
        Expect::Air(air),
        "telescope ends in a constant",
    );
    // Rejected: the former opened at other parameters than the header's (`opened`).
    let fx = dropping(
        move |bus, v| bus == Bus::NpOpen && v[3] == nil,
        || {
            member_with(|fx, _| {
                let (ty, dom) = (fx.ty, fx.dom);
                let ps = fx.rows.exprs(&[dom]);
                fx.rows.assume(Bus::NpOpen, &[ty, 0, 0, ps, ty]);
            })
        },
    );
    let bus = Expect::Bus(Bus::NpOpen);
    fx.rows
        .reject(&m, &missing("NpOpen"), bus, "opened at other ps");
}

/// The honest `member` rows, with `change` applied to the facts and fields before the row.
fn member_with(change: impl FnOnce(&mut Fx, &mut Vec<(&'static str, u64)>)) -> Fx {
    let mut fx = Fx::new();
    let mut extra = member_rows(&mut fx);
    let (ty, nil) = (fx.ty, fx.nil);
    fx.rows.assume(Bus::NpStrip, &[ty, 0, nil, ty]);
    change(&mut fx, &mut extra);
    member_row(&mut fx, &extra);
    fx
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
    // Rejected: the index binder's annotation inferred at `const T []`, not a sort.
    let ty2 = Fx::new().ty2;
    let fx = dropping(
        move |bus, v| bus == Bus::NpInfer && v[6] == ty2,
        || {
            let mut fx = Fx::new();
            let (ty, dom) = (fx.ty, fx.dom);
            memidx(&mut fx, ty);
            fx.assume(Bus::NpInfer, &[1, 4, 0, ty, dom]);
            fx.rows.set("np-seal-memidx-step", 0, "inf_sort", dom);
            fx
        },
    );
    let air = air_of(&m, "np-seal-memidx-step");
    fx.rows.reject(
        &m,
        "inf_sort is not a sort",
        Expect::Air(air),
        "annotation typed by a constant",
    );
    // Rejected: the annotation is not typed (`NpInfer`).
    let fx = dropping(
        |bus, _| bus == Bus::NpInfer,
        || {
            let mut fx = Fx::new();
            let ty = fx.ty;
            memidx(&mut fx, ty);
            fx
        },
    );
    let bus = Expect::Bus(Bus::NpInfer);
    fx.rows
        .reject(&m, &missing("NpInfer"), bus, "untyped annotation");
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
    // `stripargs`: the stripped body `const T [] (Sort 1)` has one argument (the strip's own
    // count right for one index), while the opened residual keeps none.
    let (cbody, cargs) = if variant == "stripargs" {
        let cbody = fx.rows.app(dom, ty);
        let (one, cargs) = (fx.rows.exprs(&[]), fx.rows.exprs(&[ty]));
        let spine = [
            ("e", cbody),
            ("f", dom),
            ("a", ty),
            ("h", dom),
            ("as", one),
            ("as_prime", cargs),
        ];
        fx.rows.row("spine-app", &spine);
        fx.rows.assume(Bus::NpTake, &[cargs, 0, nil]);
        (cbody, cargs)
    } else {
        (dom, nil)
    };
    fx.rows.assume(Bus::NpStrip, &[dom, 0, nil, cbody]);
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
        ("strip_body", cbody),
        ("strip_head", dom),
        ("strip_args", cargs),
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
    // Rejected: `ctorHeads` without its `PiTail`, or without its `Spine` (the one `spine-head`
    // row of `const T []` is also the stripped body's and the residual's).
    for (rule, bus, label) in [
        ("pi-tail-nil", Bus::PiTail, "PiTail("),
        ("spine-head", Bus::Spine, "Spine("),
    ] {
        let mut fx = Fx::new();
        ctor_rows(&mut fx, 0, "");
        fx.rows.remove(rule, 0);
        let reason = format!("missing structural premise {label}");
        fx.rows
            .reject(&m, &reason, Expect::Bus(bus), &format!("no {rule}"));
    }
    // Rejected: one index, the stripped body `const T [] (Sort 1)` with its one argument, the
    // opened residual `const T []` with none (the residual's own count, alone).
    let mut fx = Fx::new();
    ctor_rows(&mut fx, 1, "stripargs");
    let air = air_of(&m, "np-seal-ctor");
    fx.rows.reject(
        &m,
        "opened argument count",
        Expect::Air(air),
        "residual without the index",
    );
}

/// `hit` or `miss` at constructor 0 of member `t` (`T.mk : const T []`), whose domains mention a
/// former when `bit = 1`.
fn recflag_ctor(fx: &mut Fx, t: u64, hit: bool, bit: u64, acc: u64) {
    let (block, dom) = (fx.block, fx.dom);
    fx.assume_ctor(t);
    fx.rows.assume(Bus::NpPiDomMent, &[dom, block, bit]);
    let ctor = fx.ctor_fields();
    if hit {
        fx.row("np-seal-recflag-hit", &[&ctor, &[("t", t)]]);
    } else {
        fx.row("np-seal-recflag-miss", &[&ctor, &[("t", t), ("acc", acc)]]);
    }
}

/// `next` after member `t`'s `nctors` constructors.
fn recflag_next_row(fx: &mut Fx, t: u64, nctors: u64, acc: u64) {
    fx.assume_mem(t, 0, nctors);
    let mem = fx.mem_fields(t, 0, nctors);
    fx.row("np-seal-recflag-next", &[&mem, &[("acc", acc)]]);
}

fn recflag_nil_row(fx: &mut Fx) {
    fx.assume_hdr();
    let hdr = fx.hdr_fields();
    fx.row("np-seal-recflag-nil", &[&hdr]);
}

#[test]
fn recflag_nil() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    recflag_nil_row(&mut fx);
    fx.rows.accept(&m);
    // Rejected: with two members, the members' `[]` arm is past member 1, not past member 0.
    let mut fx = Fx::new();
    fx.set_hdr("k", 2);
    recflag_nil_row(&mut fx);
    recflag_next_row(&mut fx, 0, 0, 0);
    fx.rows.reject(
        &m,
        &missing("NpRecFlag"),
        Expect::Bus(Bus::NpRecFlag),
        "nil after member 0",
    );
}

#[test]
fn recflag_hit() {
    let m = Mutations::new();
    let mut fx = Fx::new();
    recflag_ctor(&mut fx, 0, true, 1, 0);
    fx.rows.accept(&m);
    // Rejected: the `true` arm for a constructor whose domains mention no former.
    let mut fx = Fx::new();
    recflag_ctor(&mut fx, 0, true, 0, 0);
    fx.rows.reject(
        &m,
        &missing("NpPiDomMent"),
        Expect::Bus(Bus::NpPiDomMent),
        "hit without a mention",
    );
}

#[test]
fn recflag_miss() {
    let m = Mutations::new();
    // One member with one constructor that mentions no former: `nil`, `next`, `miss`.
    let mut fx = Fx::new();
    recflag_nil_row(&mut fx);
    recflag_next_row(&mut fx, 0, 1, 0);
    recflag_ctor(&mut fx, 0, false, 0, 0);
    fx.rows.accept(&m);
    // Rejected: the `false` arm for a constructor whose domains mention a former.
    let mut fx = Fx::new();
    recflag_nil_row(&mut fx);
    recflag_next_row(&mut fx, 0, 1, 0);
    recflag_ctor(&mut fx, 0, false, 1, 0);
    fx.rows.reject(
        &m,
        &missing("NpPiDomMent"),
        Expect::Bus(Bus::NpPiDomMent),
        "miss with a mention",
    );
    // Rejected: the `false` arm claims the rest is `true` when it is `false`.
    let mut fx = Fx::new();
    recflag_nil_row(&mut fx);
    recflag_next_row(&mut fx, 0, 1, 0);
    recflag_ctor(&mut fx, 0, false, 0, 1);
    fx.rows.reject(
        &m,
        &missing("NpRecFlag"),
        Expect::Bus(Bus::NpRecFlag),
        "miss changes the rest",
    );
}

#[test]
fn recflag_next() {
    let m = Mutations::new();
    // Two members without constructors: `nil` past member 1, `next` for members 1 and 0.
    let mut fx = Fx::new();
    fx.set_hdr("k", 2);
    recflag_nil_row(&mut fx);
    recflag_next_row(&mut fx, 1, 0, 0);
    recflag_next_row(&mut fx, 0, 0, 0);
    fx.rows.accept(&m);
    // Rejected: member 0's rest is not member 1's.
    let mut fx = Fx::new();
    fx.set_hdr("k", 2);
    recflag_nil_row(&mut fx);
    recflag_next_row(&mut fx, 1, 0, 0);
    recflag_next_row(&mut fx, 0, 0, 1);
    fx.rows.reject(
        &m,
        &missing("NpRecFlag"),
        Expect::Bus(Bus::NpRecFlag),
        "next changes the rest",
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
            (Bus::NpRecFlag, vec![0, 0, recursive]),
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
    fx.assume(Bus::NpRecFlag, &[0, 0, 1]);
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
    replay_rows(&fx.rows, &fx.facts)
}

fn replay_rows(rows: &Rows, facts: &[(Bus, Vec<u64>)]) -> Result<(), String> {
    let named: Vec<(&str, Vec<u64>)> = facts
        .iter()
        .map(|(bus, values)| {
            let decl = DECLS.iter().find(|decl| decl.bus == *bus).unwrap();
            (decl.name, values.clone())
        })
        .collect();
    vlean_refcheck::check_assuming(rows.certificate(), &named)
        .map(drop)
        .map_err(|e| e.to_string())
}

/// The failing AIRs, and the unbalanced buses besides the assumed facts' and `infra`.
fn verdict(fx: &Fx, m: &Mutations, infra: &[Bus]) -> (BTreeSet<String>, BTreeSet<u16>) {
    verdict_rows(&fx.rows, &fx.facts, m, infra)
}

fn verdict_rows(
    rows: &Rows,
    facts: &[(Bus, Vec<u64>)],
    m: &Mutations,
    infra: &[Bus],
) -> (BTreeSet<String>, BTreeSet<u16>) {
    let traces = rows.traces(m);
    let known: BTreeSet<u16> = facts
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

/// `spec-ctor-step` stands alone here, without the `spec-ctor-nil` before it: the witness fills
/// the spec rows' axiom-set columns from a gapless specification fold only (the circuit's set
/// ids, `0` the empty set, which no shifted certificate id names), so this row keeps the
/// certificate's ids, and its constructor type's `BlockAxioms` under such an id has no provider.
const GAPPED: [Bus; 1] = [Bus::BlockAxioms];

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
    accept_modulo(&fx, &m, &[]);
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
        &[],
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
    accept_modulo(&fx, &m, &GAPPED);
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
        &GAPPED,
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
    accept_modulo(&fx, &m, &[]);
    // Rejected: a member past the block's formers.
    let mut fx = Fx::new();
    build_spec_member(&mut fx, 1);
    reject_modulo(&fx, &m, "out of range", Expect::Bus(Bus::Range12), &[]);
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

/// The sum of the counts of every `bus` message in the traces of `rows`.
fn bus_sum(rows: &Rows, m: &Mutations, bus: Bus) -> HashMap<Vec<u32>, hash::F> {
    let traces = rows.traces(m);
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

// An honest nested admission: the block `T : Sort 1` with the constructor `T.mk : T`, its
// recursor `T.rec` and one auxiliary recursor `T.rec_1`, each with one rule, admitted at rank
// `QN` after the span `[FIRSTN, QN]`. The other families' facts are stated by hand; the seal's
// own buses (spec fold, outer and inner chains, block root, anchor aside) balance among its rows.

const FIRSTN: u64 = 1;
const QN: u64 = 2;

/// The block, its slots and the ids its rows use.
struct Nested {
    rows: Rows,
    block: u64,
    ind: u64,
    mk: u64,
    recs: [u64; 2],
    rec_types: [u64; 2],
    entry: u64,
    rhs: u64,
    sort: u64,
    ax: u64,
    /// The header scalars (`HDR` order).
    hdr: [u64; 16],
    facts: Vec<(Bus, Vec<u64>)>,
}

impl Nested {
    fn key(&self) -> [(&'static str, u64); 2] {
        [("block", self.block), ("first", FIRSTN)]
    }

    fn hdr_fields(&self) -> Vec<(&'static str, u64)> {
        HDR.iter().copied().zip(self.hdr).collect()
    }

    fn assume(&mut self, bus: Bus, values: &[u64]) {
        let values = [&[self.block, FIRSTN], values].concat();
        if super::harness::dropped(bus, &values) {
            return;
        }
        self.rows.assume(bus, &values);
        self.facts.push((bus, values));
    }

    fn row(&mut self, rule: &str, rank: Option<u64>, groups: &[&[(&'static str, u64)]]) {
        let fields = [&self.key()[..], &groups.concat()].concat();
        match rank {
            Some(rank) => self.rows.ranked(rule, rank, &fields),
            None => self.rows.row(rule, &fields),
        };
    }

    fn set(&mut self, rule: &str, field: &str, d: hash::Digest) {
        digest(&mut self.rows, rule, 0, field, d);
    }

    fn name(&self, slot: u64) -> hash::Digest {
        hash::from_u32s(self.rows.certificate().slots.rows[slot as usize].node.name)
    }

    fn expr(&self, e: u64) -> hash::Digest {
        hash::from_u32s(
            vlean_refcheck::test_support::expr_digest(self.rows.certificate(), e).unwrap(),
        )
    }
}

/// The honest rows; `mutate` runs before the digests that depend on the whole certificate are
/// computed (the interface claim, the constructor's address, the rule chains).
fn nested(mutate: impl FnOnce(&mut Nested)) -> Nested {
    nested_from(|_| {}, false, SetZero::Empty, mutate)
}

/// Certificate set `0` and the sets the honest admission's axiom columns name (the
/// specification fold starts from the empty set, which the circuit reserves as its set `0`,
/// whatever certificate set `0` is).
#[derive(Clone, Copy, PartialEq)]
enum SetZero {
    /// Set `0` is the empty set, which every column names.
    Empty,
    /// Set `0` is `{A}` and no row names it; the columns name the empty set `1`.
    Foreign,
    /// Set `0` is `{A}`, the fold's start, block set and every published slot's set; the
    /// members' own sets are the empty set `1`, so `A` is no member's axiom.
    ForeignStart,
}

/// The axiom address of `SetZero::Foreign*`'s set `0`, no member's.
const FOREIGN: [u32; 8] = [7; 8];

/// `nested` with the header scalars changed by `hdr` before any row reads them, and with the
/// header's real entry rows in place of the assumed `NpMem`, `NpCtorE`, `NpRecE`, `NpRuleE` when
/// `header` is set (`header_entries`), in a certificate whose set `0` is as `set_zero` says.
fn nested_from(
    hdr: impl FnOnce(&mut [u64; 16]),
    header: bool,
    set_zero: SetZero,
    mutate: impl FnOnce(&mut Nested),
) -> Nested {
    let mut rows = match set_zero {
        SetZero::Empty => Rows::new(),
        SetZero::Foreign | SetZero::ForeignStart => Rows::with_set_zero(FOREIGN),
    };
    // The members' own sets, and the fold's start and the block set.
    let own = rows.empty_axioms();
    let block_ax = if set_zero == SetZero::ForeignStart {
        0
    } else {
        own
    };
    let (zero, lnil) = (rows.zero(), rows.levels(&[]));
    let (one, p0) = (rows.succ(zero), rows.param(0));
    let (ty, rec_ty) = (rows.sort(one), rows.sort(p0));
    let rhs = rows.sort(zero);
    // Every published slot carries the block set, before a term mentions it.
    let admit = |rows: &mut Rows, kind, name, u, ty| {
        let slot = rows.admitted_slot(kind, name, u, ty, None, QN);
        rows.certificate_mut().slots.rows[slot as usize].node.ax = block_ax;
        slot
    };
    let ind = admit(&mut rows, SlotKind::Inductive, "T", 0, ty);
    let entry = rows.cnst(ind, lnil);
    let mk = admit(&mut rows, SlotKind::Constructor, "T.mk", 0, entry);
    let rec0 = admit(&mut rows, SlotKind::Recursor, "T.rec", 1, rec_ty);
    let rec1 = admit(&mut rows, SlotKind::Recursor, "T.rec_1", 1, rec_ty);
    let block = rows.exprs(&[entry]);
    let nil = rows.exprs(&[]);
    rows.row(
        "get-last",
        &[("a", block), ("p", nil), ("e", entry), ("i", 0)],
    );
    rows.admission_span(block, FIRSTN, QN);
    // q nu np large k nrecs naux nslots ncls nminors nrulestot ntbls recprefix sort isprop rec
    let mut scalars = [QN, 0, 0, 1, 1, 2, 1, 2, 2, 2, 2, 0, 4, one, 0, 0];
    hdr(&mut scalars);
    let hdr = scalars;
    let mut n = Nested {
        rows,
        block,
        ind,
        mk,
        recs: [rec0, rec1],
        rec_types: [rec_ty, rec_ty],
        entry,
        rhs,
        sort: one,
        ax: block_ax,
        hdr,
        facts: Vec::new(),
    };
    n.assume(Bus::NpHdr, &hdr);
    n.assume(Bus::NpCertified, &[]);
    if header {
        header_entries(&mut n, ty, lnil);
    } else {
        n.assume(Bus::NpMem, &[0, ind, 0, 1, ty, ty]);
        n.assume(Bus::NpCtorE, &[0, 0, mk, 0, entry, entry]);
        for (r, rec) in [rec0, rec1].into_iter().enumerate() {
            let r = r as u64;
            n.assume(Bus::NpRecE, &[r, rec, 0, r, 1, rec_ty, r, rec_ty]);
            n.assume(Bus::NpRuleE, &[r, 0, mk, 0, rhs, rhs]);
        }
    }
    let hdr = n.hdr_fields();
    let mem = [
        ("t", 0),
        ("slot", ind),
        ("nidx", 0),
        ("nctors", 1),
        ("type", ty),
        ("type_r", ty),
    ];
    let ctor = [
        ("j", 0),
        ("ctor", mk),
        ("nf", 0),
        ("ctor_type", entry),
        ("ctor_type_r", entry),
    ];
    // The specification fold.
    let rel_ind = hash::from_u32s(n.rows.bldigest(block, ty));
    let rel_mk = hash::from_u32s(n.rows.bldigest(block, entry));
    let initial = hash::hash_tagged(hash::tag::ADDR_BLOCK, &[0, 0, 1], &[]).unwrap();
    let ind_spec = hash::hash_tagged(hash::tag::IND_SPEC, &[1], &[n.name(ind), rel_ind]).unwrap();
    let ctor_spec = hash::compress(&hash::compress(&ind_spec, &n.name(mk)), &rel_mk);
    let root = hash::compress(&initial, &ctor_spec);
    assert_eq!(
        hash::to_u32s(&root),
        n.rows.nested_root(0, 0, block, &[(ind, &[mk])]),
        "the fold is the block address"
    );
    let ax = n.ax;
    n.row("np-seal-spec-nil", None, &[&hdr]);
    n.set("np-seal-spec-nil", "chain", initial);
    let fold = [("entry", entry), ("parent", ind), ("type_axioms", own)];
    n.row("np-seal-spec-ctor-nil", None, &[&mem, &fold]);
    n.set("np-seal-spec-ctor-nil", "relative", rel_ind);
    n.set("np-seal-spec-ctor-nil", "chain", ind_spec);
    let axioms = [("prior_axioms", own), ("next_axioms", own)];
    n.row(
        "np-seal-spec-ctor-step",
        None,
        &[&ctor, &[("t", 0)], &fold, &axioms],
    );
    for (field, d) in [
        ("relative", rel_mk),
        ("previous", ind_spec),
        ("chain", ctor_spec),
    ] {
        n.set("np-seal-spec-ctor-step", field, d);
    }
    let member = [
        ("offset", 0),
        ("member_axioms", own),
        ("prior_axioms", ax),
        ("next_axioms", ax),
    ];
    n.row("np-seal-spec-member", None, &[&mem, &member]);
    n.set("np-seal-spec-member", "previous", initial);
    n.set("np-seal-spec-member", "ctor_spec", ctor_spec);
    n.row("np-seal-spec-root", None, &[&[("offset", 1), ("ax", ax)]]);
    n.set("np-seal-spec-root", "chain", root);
    // The admission.
    n.row(
        "np-seal-adm",
        Some(QN),
        &[&hdr, &[("block_axioms", ax), ("offset", 1)]],
    );
    n.set("np-seal-adm", "root", root);
    n.set("np-seal-adm", "chain", root);
    // The publication.
    let rec = |r: usize| {
        vec![
            ("rec_slot", [rec0, rec1][r]),
            ("rec_nidx", 0),
            ("rec_tgt", r as u64),
            ("rec_nrules", 1),
            ("rec_type", rec_ty),
            ("rec_cls", r as u64),
            ("rec_gty", rec_ty),
        ]
    };
    let at = |i: u64, offset: u64| vec![("i", i), ("offset", offset), ("ax", ax)];
    let ty_row = [
        ("total", 0),
        ("c", ind),
        ("entry", entry),
        ("ctor_axioms", own),
    ];
    n.row(
        "np-seal-publish-type",
        Some(QN),
        &[&hdr, &rec(0), &at(0, 0), &ty_row],
    );
    let aux_row = [
        ("total", 1),
        ("c", ind),
        ("entry", entry),
        ("rec_two_digits", 0),
        ("rec_tens", 0),
        ("rec_ones", 1),
    ];
    n.row(
        "np-seal-publish-aux",
        Some(QN),
        &[&hdr, &rec(1), &at(1, 1), &aux_row],
    );
    let rule = [("nfields", 0), ("rhs", rhs), ("gen", rhs)];
    n.row(
        "np-seal-publish-ctor",
        Some(QN),
        &[&hdr, &rec(0), &at(0, 0), &ctor, &rule],
    );
    let rule_aux = [&[("j", 0), ("ctor", mk)][..], &rule].concat();
    n.row(
        "np-seal-publish-rule",
        Some(QN),
        &[&hdr, &rec(1), &at(1, 1), &rule_aux],
    );
    for (rule, field, d) in [
        ("np-seal-publish-type", "spec", initial),
        ("np-seal-publish-type", "ctor_spec", ctor_spec),
        ("np-seal-publish-aux", "spec", root),
    ] {
        n.set(rule, field, d);
    }
    for rule in [
        "np-seal-publish-type",
        "np-seal-publish-aux",
        "np-seal-publish-ctor",
        "np-seal-publish-rule",
    ] {
        n.set(rule, "root", root);
    }
    mutate(&mut n);
    // The interface claim of rank `q`, then the rule chains, which hash the constructor's
    // address under the block root bound to that claim.
    let claim = hash::from_u32s(n.rows.interface_claim(QN));
    let address = hash::member_address(
        &hash::inductive::bind_block(root, claim),
        hash::role::CONSTRUCTOR,
        0,
        0,
    )
    .unwrap();
    let rhs_digest = n.expr(rhs);
    let item = hash::rec_rule(&hash::RecRule {
        ctor: address,
        nfields: 0,
        rhs: rhs_digest,
    })
    .unwrap();
    for (r, (publish, rule)) in [
        ("np-seal-publish-type", "np-seal-publish-ctor"),
        ("np-seal-publish-aux", "np-seal-publish-rule"),
    ]
    .into_iter()
    .enumerate()
    {
        // `INFO_REC [u, nP, nIdx, numMotives, numMinors, k, nRules]`, motives `nCls`.
        let fields = [1, 0, 0, n.hdr[8], n.hdr[9], 0, 1];
        let payload = [n.name(n.recs[r]), n.expr(n.rec_types[r])];
        let seed = hash::hash_tagged(hash::tag::INFO_REC, &fields, &payload).unwrap();
        let next = hash::compress(&seed, &item);
        n.set(rule, "previous", seed);
        n.set(rule, "next", next);
        n.set(publish, "seed", seed);
        n.set(publish, "rules", next);
    }
    let again = vlean_refcheck::test_support::interface_root(n.rows.certificate(), QN).unwrap();
    assert_eq!(
        hash::from_u32s(again),
        claim,
        "the claim does not read the chain digests"
    );
    if header {
        // `CtorOf(T.mk, T, 0)`, which `np-header-ctor` reads, under the bound block root.
        let bound = hash::to_u32s(&hash::inductive::bind_block(root, claim));
        let (ind, mk) = (n.ind, n.mk);
        let row = n
            .rows
            .row("ctor-parent", &[("c", ind), ("k", mk), ("i", 0), ("j", 0)]);
        row.fields.insert("root".into(), Field::Digest(bound));
    }
    let _ = (n.sort, n.mk, n.ind, n.entry, n.rhs);
    n
}

/// `Get(a, i) = entries[i]` for every `i`, by `get-last` and `get-prev` rows.
fn gets(rows: &mut Rows, entries: &[u64]) -> u64 {
    for n in 1..=entries.len() {
        let a = rows.exprs(&entries[..n]);
        let p = rows.exprs(&entries[..n - 1]);
        let last = entries[n - 1];
        rows.row(
            "get-last",
            &[("a", a), ("p", p), ("e", last), ("i", n as u64 - 1)],
        );
        for (i, &e) in entries[..n - 1].iter().enumerate() {
            let fields = [
                ("a", a),
                ("p", p),
                ("e", e),
                ("tail", last),
                ("i", i as u64),
            ];
            rows.row("get-prev", &fields);
        }
    }
    rows.exprs(entries)
}

/// The header's entries of `T` (`np-header-mem`, `-ctor`, `-rec-orig`, `-rec-aux`,
/// `-rule-orig`, `-rule-aux`), which provide the `NpMem`, `NpCtorE`, `NpRecE` and `NpRuleE` the
/// seal reads. The header row and its close stay assumed (`NpHdr`, `NpHdrA`, the member and
/// recursor tables' first and last tokens): closing the header needs the block's slot, class and
/// auxiliary entries, which other families' facts feed. `T` has no universes (`shLv = []`, so
/// every `typeR` is its type) and no parameters (each member application is its head).
fn header_entries(n: &mut Nested, ty: u64, lnil: u64) {
    const MEM: u64 = 0;
    const REC: u64 = 2;
    let (block, ind, mk, entry, rhs) = (n.block, n.ind, n.mk, n.entry, n.rhs);
    let [rec0, rec1] = n.recs;
    let rec_ty = n.rec_types[0];
    let rows = &mut n.rows;
    let nil = rows.exprs(&[]);
    let p0 = rows.param(0);
    let reclv = rows.levels(&[p0]);
    let shlv = lnil;
    let th = rows.fvar(0, ty);
    let tholes = gets(rows, &[th]);
    let head = rows.cnst(ind, shlv);
    assert_eq!(head, entry, "the member application of `T` is `T`");
    rows.row("apps-nil", &[("f", head), ("xs", nil)]);
    let xs = [rec0, rec1].map(|r| rows.cnst(r, lnil));
    let recs = gets(rows, &xs);
    let memberapps = block;
    let hdra = [
        ("params", nil),
        ("holes", nil),
        ("tholes", tholes),
        ("phs", nil),
        ("chs", nil),
        ("idlv", lnil),
        ("shlv", shlv),
        ("reclv", reclv),
        ("elim", p0),
        ("recs", recs),
        ("memberapps", memberapps),
    ];
    let values: Vec<u64> = hdra.iter().map(|(_, v)| *v).collect();
    let [params, holes, tholes, phs, chs, idlv, shlv, reclv, elim, recs, memberapps] =
        <[u64; 11]>::try_from(values).unwrap();
    n.assume(
        Bus::NpHdrA,
        &[
            params, holes, tholes, phs, chs, idlv, shlv, reclv, elim, block, recs, memberapps,
        ],
    );
    for e in [ty, entry] {
        n.rows.assume(Bus::NpLInst, &[e, shlv, e]);
        n.facts.push((Bus::NpLInst, vec![e, shlv, e]));
    }
    n.assume(Bus::NpChain, &[MEM, 0, 0, 0, 0, 0]);
    n.assume(Bus::NpChain, &[REC, 0, 0, 0, 0, 0]);
    let hdr = n.hdr_fields();
    let mem = [
        ("t", 0),
        ("slot", ind),
        ("nidx", 0),
        ("nctors", 1),
        ("type", ty),
        ("typer", ty),
        ("x", entry),
        ("lnil", lnil),
        ("th", th),
        ("app", head),
        ("head", head),
    ];
    n.row("np-header-mem", None, &[&hdr, &hdra, &mem]);
    let ctor = [
        ("t", 0),
        ("j", 0),
        ("slot", mk),
        ("nf", 0),
        ("type", entry),
        ("typer", entry),
        ("mslot", ind),
        ("mnidx", 0),
        ("mnctors", 1),
        ("mtype", ty),
        ("mtyper", ty),
    ];
    n.row("np-header-ctor", None, &[&hdr, &hdra, &ctor]);
    for (r, (rec, x)) in [rec0, rec1].into_iter().zip(xs).enumerate() {
        let r = r as u64;
        let entry_fields = [
            ("r", r),
            ("a1", r),
            ("slot", rec),
            ("nidx", 0),
            ("tgt", r),
            ("nrules", 1),
            ("type", rec_ty),
            ("cls", r),
            ("gty", rec_ty),
            ("x", x),
            ("lnil", lnil),
        ];
        let rule = [
            ("r", r),
            ("j", 0),
            ("ctor", mk),
            ("nf", 0),
            ("rhs", rhs),
            ("gen", rhs),
        ];
        if r == 0 {
            let member = [("mslot", ind), ("mtype", ty), ("mtyper", ty)];
            n.row(
                "np-header-rec-orig",
                None,
                &[&hdr, &hdra, &entry_fields, &member],
            );
            let ctype = [("ctype", entry), ("ctyper", entry)];
            n.row("np-header-rule-orig", None, &[&hdr, &rule, &ctype]);
        } else {
            n.row("np-header-rec-aux", None, &[&hdr, &hdra, &entry_fields]);
            n.row("np-header-rule-aux", None, &[&hdr, &rule]);
        }
    }
}

/// The bus an honest nested admission leaves unbalanced here: the anchor, which the header's `hdr`
/// row consumes. The spec rows' axiom-set columns are the witness's (`BlockAxioms` of a leaf type
/// and `spec-nil`'s empty set are the circuit's reserved set `0`, which no certificate id names).
const OPEN: [Bus; 1] = [Bus::NpAnchor];

/// One mutation of the honest admission and where each checker refuses it.
fn refuse(
    m: &Mutations,
    mutate: impl FnOnce(&mut Nested),
    reason: &str,
    airs: &[&str],
    buses: &[Bus],
) {
    let mut n = nested(|_| {});
    mutate(&mut n);
    refuse_built(m, &n, reason, airs, buses);
}

/// `n` and where each checker refuses it (see [`refuse`]).
fn refuse_built(m: &Mutations, n: &Nested, reason: &str, airs: &[&str], buses: &[Bus]) {
    let error = replay_rows(&n.rows, &n.facts).expect_err(reason);
    assert!(error.contains(reason), "{reason}: {error}");
    let verdict = verdict_rows(&n.rows, &n.facts, m, &OPEN);
    let expected = (
        airs.iter().map(|a| a.to_string()).collect(),
        buses.iter().map(|b| b.index()).collect(),
    );
    assert_eq!(verdict, expected, "{reason}");
}

/// Circuit-level refusals of the honest admission, each at the AIR and buses named: the seal
/// group's AIR is `group-np-seal`; the interface and address buses are those
/// `publish_inductive_member` balances for the slot.
#[test]
fn nested_admission_refused() {
    let m = Mutations::new();
    let seal = air_of(&m, "np-seal-publish-type");
    let kind = "nested block contains a slot of the wrong kind or role";
    // Published slot kinds (`Entry.kind`, `.recursorSlot`): the recursor, the former, the
    // constructor.
    refuse(
        &m,
        |n| slot_of(n, n.recs[0]).kind = SlotKind::Axiom,
        kind,
        &[seal],
        &[],
    );
    refuse(
        &m,
        |n| slot_of(n, n.ind).kind = SlotKind::Axiom,
        kind,
        &[seal],
        &[],
    );
    refuse(
        &m,
        |n| slot_of(n, n.mk).kind = SlotKind::Axiom,
        kind,
        &[seal],
        &[],
    );
    // The recursor's universe count is `nu + large` (its interface fields carry it).
    let arity = "wrong universe count";
    refuse(
        &m,
        |n| slot_of(n, n.recs[0]).u = 2,
        arity,
        &[seal],
        &[Bus::InterfaceFold],
    );
    // Privacy: the constructor is public (`slotPrivate := false`).
    let private = |n: &mut Nested| {
        slot_of(n, n.mk).role = vlean_cert::SlotRole::Private { rank: QN };
    };
    let buses = [Bus::Address, Bus::SlotPrivate, Bus::InterfaceCoordinate];
    refuse(&m, private, "not public", &[seal], &buses);
    // A publication row away from the seal rank `q`.
    let rank = |n: &mut Nested| n.rows.nth("np-seal-publish-ctor", 0).rank = Some(QN + 1);
    let buses = [
        Bus::Admitted,
        Bus::Address,
        Bus::InterfaceCoordinate,
        Bus::InterfaceFields,
        Bus::InterfaceRule,
        Bus::InterfaceRecFold,
        Bus::InterfaceFold,
        Bus::InterfaceRoot,
    ];
    refuse(&m, rank, "seal rank", &[seal], &buses);
    // Slots published under another key than the certified, admitted one: the publication
    // reads that key's block root and leaves the admitted key's rule chain open.
    let key = |n: &mut Nested| n.rows.set("np-seal-publish-ctor", 0, "first", FIRSTN + 1);
    let reason = "missing structural premise NestedPublic(NpInner(";
    refuse(&m, key, reason, &[], &[Bus::NpBlockRoot, Bus::NpInner]);
    // The 100th auxiliary has no two-digit name: the digit range checks and the name fail,
    // and its chain links are off the admitted chain.
    let aux = |n: &mut Nested| {
        let digits = [
            ("i", 100),
            ("rec_two_digits", 1),
            ("rec_tens", 10),
            ("rec_ones", 0),
        ];
        for (field, value) in digits {
            n.rows.set("np-seal-publish-aux", 0, field, value);
        }
    };
    let buses = [Bus::Range, Bus::InterfaceFold, Bus::NpOuter, Bus::NpInner];
    refuse(
        &m,
        aux,
        "missing structural premise NestedPublic(NpOuter(",
        &[seal],
        &buses,
    );
    // The block is certified under another key only (a fact for `(block, first + 1)` is no
    // fact for `K`): the admission reads its own key's.
    let other = |n: &mut Nested| n.facts.retain(|(bus, _)| *bus != Bus::NpCertified);
    let reason = "missing structural premise NestedPublic(NpCertified(";
    refuse(&m, other, reason, &[], &[Bus::NpCertified]);
    // The outer publication chain ends off the block root.
    let off = |n: &mut Nested| n.set("np-seal-adm", "chain", hash::ZERO);
    let adm = air_of(&m, "np-seal-adm");
    refuse(&m, off, "ends off the root", &[adm], &[Bus::NpOuter]);
    // A slot published twice: the replay refuses the second seed of its address, and the
    // prover builds no trace for it (`hash_witness.rs` `seed_nested`).
    let mut n = nested(|_| {});
    let row = n.rows.nth("np-seal-publish-ctor", 0).clone();
    n.rows.certificate_mut().rules.push(row);
    let error = replay_rows(&n.rows, &n.facts).expect_err("published twice");
    assert!(error.contains("duplicate nested member slot"), "{error}");
}

fn slot_of(n: &mut Nested, id: u64) -> &mut vlean_cert::Slot {
    &mut n.rows.certificate_mut().slots.rows[id as usize].node
}

/// Rename slot `id` to the dotted string name `name`.
fn rename(n: &mut Nested, id: u64, name: &str) {
    let parts: Vec<_> = name
        .split('.')
        .map(|part| hash::NamePart::Str(part.into()))
        .collect();
    let slot = slot_of(n, id);
    slot.name = hash::to_u32s(&hash::name_digest(&parts).unwrap());
    slot.name_components = name
        .split('.')
        .map(|part| vlean_cert::NameComponent::Str(part.into()))
        .collect();
}

/// Publication refusals under the honest admission's rows, each at the AIR and buses named:
/// the recursors' names and kinds, the auxiliary digits, the published slots' axiom sets and
/// values, the admission's rank and span, and the rule rows' entries and rank (with the header's
/// real entry rows, so that `NpRuleE` is not assumed).
#[test]
fn nested_publication_refused() {
    let m = Mutations::new();
    let seal = air_of(&m, "np-seal-publish-type");
    // The auxiliary recursor's kind (`.recursorSlot`).
    let kind = "nested block contains a slot of the wrong kind or role";
    refuse(
        &m,
        |n| slot_of(n, n.recs[1]).kind = SlotKind::Axiom,
        kind,
        &[seal],
        &[],
    );
    // Names other than `T.rec` and `T.rec_1`, fresh in the certificate, set before the chains
    // hash them: another suffix or prefix, a digit without `_`, another digit, a leading zero.
    for (r, name) in [
        (0, "T.recs"),
        (0, "S.rec"),
        (1, "T.rec_2"),
        (1, "T.rec1"),
        (1, "T.rec_01"),
    ] {
        let n = nested(|n| rename(n, n.recs[r], name));
        refuse_built(&m, &n, "wrong nested recursor name", &[seal], &[]);
    }
    // The digits `0, 1` spelled with two digits: the leading-zero range check fails.
    let digits = |n: &mut Nested| n.rows.set("np-seal-publish-aux", 0, "rec_two_digits", 1);
    refuse(&m, digits, "leading zero", &[seal], &[Bus::Range]);
    // A published slot whose axiom set is `{A}`, not the block's (empty) set.
    let ids = |n: &Nested| [n.ind, n.mk, n.recs[0], n.recs[1]];
    // The former's constant `T`, which the block reads, then carries `{A}` too (an expression
    // `const` carries its slot's set).
    for k in 0..4 {
        let mut n = nested_from(|_| {}, false, SetZero::Foreign, |_| {});
        let id = ids(&n)[k];
        slot_of(&mut n, id).ax = 0;
        if k == 0 {
            // The store's expression AIR refuses `T`'s set too.
            let airs = ["expression-2", seal];
            refuse_built(&m, &n, "expression axiom set mismatch", &airs, &[]);
        } else {
            let reason = "axiom set differs from the block's";
            refuse_built(&m, &n, reason, &[seal], &[]);
        }
    }
    // A published recursor or constructor with a value.
    for k in [1, 2] {
        let mut n = nested(|_| {});
        let (id, rhs) = (ids(&n)[k], n.rhs);
        slot_of(&mut n, id).value = Some(rhs);
        let reason = "slot kind has no value";
        refuse_built(&m, &n, reason, &[seal], &[Bus::Range12]);
    }
    // The admission away from the header's rank `q`, and without its admission span.
    let rank = |n: &mut Nested| n.rows.nth("np-seal-adm", 0).rank = Some(QN + 1);
    let adm = air_of(&m, "np-seal-adm");
    let buses = [Bus::AdmissionSpan, Bus::InterfaceAdmission];
    refuse(&m, rank, "not at the block's seal rank", &[adm], &buses);
    let span = |n: &mut Nested| {
        n.rows.remove("admission-span", 0);
    };
    let reason = "missing nested admission interval";
    refuse(&m, span, reason, &[], &[Bus::AdmissionSpan]);
    // A rule row away from `q`.
    let rank = |n: &mut Nested| n.rows.nth("np-seal-publish-rule", 0).rank = Some(QN + 1);
    let buses = [
        Bus::InterfaceRule,
        Bus::InterfaceRecFold,
        Bus::InterfaceFold,
    ];
    refuse(&m, rank, "not at the block's seal rank", &[seal], &buses);
    // A rule row at another index, field count, constructor or right-hand side than its entry.
    let (rhs, entry) = {
        let n = nested_from(|_| {}, true, SetZero::Empty, |_| {});
        (n.rhs, n.entry)
    };
    assert_ne!(rhs, entry);
    let mut n = nested_from(|_| {}, true, SetZero::Empty, |_| {});
    n.rows.set("np-seal-publish-rule", 0, "j", 1);
    let reason = "missing structural premise NestedPublic(NpInner(";
    let buses = [Bus::InterfaceRecFold, Bus::NpRuleE, Bus::NpInner];
    refuse_built(&m, &n, reason, &[], &buses);
    for (field, value) in [("nfields", 1), ("ctor", 0), ("rhs", entry)] {
        let mut n = nested_from(|_| {}, true, SetZero::Empty, |_| {});
        n.rows.set("np-seal-publish-rule", 0, field, value);
        let buses = [Bus::InterfaceFold, Bus::NpRuleE];
        refuse_built(&m, &n, &missing("NpRuleE"), &[seal], &buses);
    }
}

/// A nested recursor is published at `p.recPrefix` (`recData … pre = p.recPrefix`,
/// `NestedPublicData.lean:86–87`), and its record carries one motive per class and one minor per
/// class constructor (`nCls`, `nMinors`), whose sum with the parameters is that prefix. Accepted:
/// a header with more classes than recursors (`nCls = 3`, `nMinors = 1` against `nRecs = 2`,
/// `nRulesTot = 2`, all at `recPrefix = 4`), where the old `nP + nRecs + nMinors` is 3. Refused:
/// motives and minors that do not make the prefix (`nMinors = 3`).
#[test]
fn nested_recursor_is_published_at_the_prefix() {
    let m = Mutations::new();
    let n = nested_from(
        |hdr| {
            hdr[8] = 3;
            hdr[9] = 1;
        },
        false,
        SetZero::Empty,
        |_| {},
    );
    let error = replay_rows(&n.rows, &n.facts).expect_err("the anchor has no header");
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
    let verdict = verdict_rows(&n.rows, &n.facts, &m, &OPEN);
    assert_eq!(verdict, (BTreeSet::new(), BTreeSet::new()));
    // `nMinors = 3`: `nP + nCls + nMinors = 5`, not the prefix 4.
    let n = nested_from(|hdr| hdr[9] = 3, false, SetZero::Empty, |_| {});
    let error = replay_rows(&n.rows, &n.facts).expect_err("motives and minors off the prefix");
    assert!(
        error.contains("motives and minors do not make its prefix"),
        "{error}"
    );
    let verdict = verdict_rows(&n.rows, &n.facts, &m, &OPEN);
    assert_eq!(
        verdict,
        (["group-np-seal".to_string()].into(), BTreeSet::new())
    );
}

/// The honest admission with the header's entry rows in place of the assumed member,
/// constructor, recursor and rule facts, so the circuit checks every read of them by the spec,
/// admission and publication rows (`verdict_rows` drops the buses of assumed facts).
#[test]
fn nested_admission_reads_the_header_entries() {
    let m = Mutations::new();
    let n = nested_from(|_| {}, true, SetZero::Empty, |_| {});
    for bus in [Bus::NpMem, Bus::NpCtorE, Bus::NpRecE, Bus::NpRuleE] {
        assert!(n.facts.iter().all(|(b, _)| *b != bus), "{bus:?} is assumed");
    }
    let error = replay_rows(&n.rows, &n.facts).expect_err("the anchor has no header");
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
    let verdict = verdict_rows(&n.rows, &n.facts, &m, &OPEN);
    assert_eq!(verdict, (BTreeSet::new(), BTreeSet::new()));
}

/// The specification fold starts from the empty set, which the circuit
/// reserves as its set `0`, not from certificate set `0`. An honest admission in a certificate
/// whose set `0` is `{A}` is accepted by both checkers; one whose fold starts at that set, so
/// that its block set and every published slot's set hold `A`, which no member mentions, is
/// refused by both.
#[test]
fn nested_spec_fold_starts_from_the_empty_set() {
    let m = Mutations::new();
    let n = nested_from(|_| {}, false, SetZero::Foreign, |_| {});
    let error = replay_rows(&n.rows, &n.facts).expect_err("the anchor has no header");
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
    assert!(!error.contains("axiom"), "{error}");
    let verdict = verdict_rows(&n.rows, &n.facts, &m, &OPEN);
    assert_eq!(verdict, (BTreeSet::new(), BTreeSet::new()));
    let n = nested_from(|_| {}, false, SetZero::ForeignStart, |_| {});
    // The replay refuses the first member's prior set, which is not the empty set.
    let error = replay_rows(&n.rows, &n.facts).expect_err("the fold starts at set 0");
    assert!(
        error.contains("nested specification fold does not start from the empty set"),
        "{error}"
    );
    // The circuit's fold starts from its empty set `0`, so the slots' `{A}` exceeds the block set.
    let verdict = verdict_rows(&n.rows, &n.facts, &m, &OPEN);
    let airs = ["axiom-subset", "group-np-seal"].map(String::from).into();
    assert_eq!(verdict, (airs, BTreeSet::new()));
}

#[test]
fn nested_admission_honest() {
    let m = Mutations::new();
    let n = nested(|_| {});
    let error = replay_rows(&n.rows, &n.facts).expect_err("the anchor has no header");
    assert!(error.contains("provided 1 times, read 0 times"), "{error}");
    let verdict = verdict_rows(&n.rows, &n.facts, &m, &OPEN);
    assert_eq!(verdict, (BTreeSet::new(), BTreeSet::new()));
    // The anchor has a fixed multiplicity of one: a second header under `K` is one reader too
    // many.
    let anchors = bus_sum(&n.rows, &m, Bus::NpAnchor);
    let anchors: Vec<_> = anchors.values().copied().collect();
    assert_eq!(anchors, vec![hash::F::NEG_ONE]);
}

/// The spec rows' premises one at a time (review RV-gemini-seal, weakest controls 2):
/// `spec-ctor-nil` at another parent; `spec-ctor-step`
/// without the fold so far, the constructor entry, or with another chain; `spec-member` without
/// the fold or the member's constructors; `spec-root` at a fold that stops before the last
/// member.
#[test]
fn spec_premises() {
    let m = Mutations::new();
    // `spec-ctor-nil` naming another parent than the member's slot.
    let mut fx = Fx::new();
    build_spec_ctor_nil(&mut fx, false);
    let (slot, ctor) = (fx.slot, fx.ctor_slot);
    block_digest(&mut fx, slot);
    fx.rows.set("np-seal-spec-ctor-nil", 0, "parent", ctor);
    let air = air_of(&m, "np-seal-spec-ctor-nil");
    reject_modulo(
        &fx,
        &m,
        "the block entry is not the parent constant",
        Expect::Air(air),
        &[],
    );
    // `spec-ctor-step` without the fold so far or the constructor's entry.
    for bus in [Bus::NpCtorSpec, Bus::NpCtorE] {
        let fx = super::harness::dropping(
            move |b, _| b == bus,
            || {
                let mut fx = Fx::new();
                let ctor = fx.ctor_slot;
                build_spec_ctor_step(&mut fx, ctor);
                block_digest(&mut fx, ctor);
                fx
            },
        );
        reject_modulo(
            &fx,
            &m,
            &missing(&format!("{bus:?}")),
            Expect::Bus(bus),
            &GAPPED,
        );
    }
    // `spec-ctor-step` with another chain than `compress(compress(previous, name), relative)`.
    let mut fx = Fx::new();
    let ctor = fx.ctor_slot;
    build_spec_ctor_step(&mut fx, ctor);
    block_digest(&mut fx, ctor);
    digest(&mut fx.rows, "np-seal-spec-ctor-step", 0, "chain", RELATIVE);
    let air = air_of(&m, "np-seal-spec-ctor-step");
    reject_modulo(
        &fx,
        &m,
        "wrong nested specification chain",
        Expect::Air(air),
        &GAPPED,
    );
    // `spec-member` without the fold so far or the member's constructors.
    for bus in [Bus::NpSpec, Bus::NpCtorSpec] {
        let fx = super::harness::dropping(
            move |b, _| b == bus,
            || {
                let mut fx = Fx::new();
                build_spec_member(&mut fx, 0);
                fx
            },
        );
        reject_modulo(
            &fx,
            &m,
            &missing(&format!("{bus:?}")),
            Expect::Bus(bus),
            &[],
        );
    }
    // `spec-root` at a fold stated at member 0 of the one-member block.
    let mut fx = Fx::new();
    let ax = slot_ax(&fx, fx.slot);
    let chain = [hash::F::ONE; 8];
    let words = hash::to_u32s(&chain).map(u64::from);
    fx.assume(Bus::NpSpec, &[&[0, 1][..], &words, &[ax]].concat());
    fx.row("np-seal-spec-root", &[&[("offset", 1), ("ax", ax)]]);
    digest(&mut fx.rows, "np-seal-spec-root", 0, "chain", chain);
    // The stated fold's bus is not dropped from the verdict here: the honest row leaves nothing
    // unbalanced besides its stated facts, this one the fold at member 1.
    let error = replay(&fx).expect_err("the fold stops early");
    assert!(error.contains(&missing("NpSpec")), "{error}");
    assert_eq!(
        fx.rows.refusal(&m),
        (BTreeSet::new(), [Bus::NpSpec.index()].into())
    );
}
