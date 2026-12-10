//! Controls of the `header` rules (`docs/nested-public/header.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, on one header over `LeftTree`
//! (`InductiveAdmission.lean`) with every table filled and closed. A rejected control changes one
//! value of that header everywhere it appears, so only the check under test fails.

use std::collections::BTreeSet;

use vlean_circuit::air::Bus;

use super::harness::{air_of, Rows};
use super::np_view::{at_first, rank_of, slot_of, tree, Tree};
use super::*;

/// The rules of `docs/nested-public/header.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-header-hdr",
    "np-header-close",
    "np-header-mem",
    "np-header-ctor",
    "np-header-rec-orig",
    "np-header-rec-aux",
    "np-header-rule-orig",
    "np-header-rule-aux",
    "np-header-slot-motive",
    "np-header-slot-minor",
    "np-header-ih",
    "np-header-cls",
    "np-header-clsctor",
    "np-header-genctor",
    "np-header-kind",
    "np-header-tbl",
    "np-header-tblbody",
    "np-header-aux",
    "np-header-auxrule",
];

/// The values of one header, before rows are written; a fault changes one of them.
#[derive(Clone)]
pub(super) struct Spec {
    isprop: u64,
    member_typer_sort: bool,
    swap_ctors: bool,
    tgt_orig: Option<u64>,
    tgt_aux: Option<u64>,
    rhs_bvar: Option<(u64, u64)>,
    motive_cls: u64,
    minor_var_type: bool,
    cls_member: u64,
    genctor_leaf: bool,
    ntbls: u64,
    grec: u64,
    aux_ctor_leaf: bool,
    extra: Option<&'static str>,
}

impl Default for Spec {
    fn default() -> Self {
        Self {
            isprop: 0,
            member_typer_sort: false,
            swap_ctors: false,
            tgt_orig: None,
            tgt_aux: None,
            rhs_bvar: None,
            motive_cls: 0,
            minor_var_type: false,
            cls_member: 1,
            genctor_leaf: false,
            ntbls: 1,
            grec: 1,
            aux_ctor_leaf: false,
            extra: None,
        }
    }
}

fn with(parts: &[&[(&'static str, u64)]]) -> Vec<(&'static str, u64)> {
    parts.concat()
}

/// `Get(a, i) = entries[i]` for every `i`, by `get-last` and `get-prev` rows (once per array).
fn gets(rows: &mut Rows, done: &mut BTreeSet<u64>, entries: &[u64]) -> u64 {
    let a = rows.exprs(entries);
    if !done.insert(a) {
        return a;
    }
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
    a
}

/// `LevelParams(levels, start)` by `lparams` rows for every prefix.
fn level_params(rows: &mut Rows, entries: &[u64], start: u64) -> u64 {
    let lnil = rows.levels(&[]);
    rows.row("lparams-nil", &[("us", lnil), ("start", start)]);
    for n in 1..=entries.len() {
        let (us, p) = (rows.levels(&entries[..n]), rows.levels(&entries[..n - 1]));
        let fields = [
            ("us", us),
            ("start", start),
            ("p", p),
            ("u", entries[n - 1]),
        ];
        rows.row("lparams-snoc", &fields);
    }
    rows.levels(entries)
}

/// The rows of one honest header with the fault of `spec`: the block `[LeftTree]` (`nu = 0`,
/// `nP = 0`, `L = 1`, two constructors) with the auxiliary recursor `RightTree.rec` over the
/// container `RightTree` (one rule), so `recPrefix = 0 + 2 + 3 = 5` reaches `RightTree.rec`'s
/// major premise; two slots (a motive and a minor with one IH), one class with one constructor
/// and one kind, one table with one body. Returns the key's `block` and the `NpHdr` fields.
pub(super) fn header(t: &mut Tree, spec: &Spec) -> (u64, Vec<(&'static str, u64)>) {
    let first = t.first;
    let [left, right] = t.members;
    let mut ctors = [t.ctors[0][0], t.ctors[0][1]];
    if spec.swap_ctors {
        ctors.swap(0, 1);
    }
    let (leaf, branch) = (t.ctors[0][0], t.ctors[0][1]);
    let aux_ctor = if spec.aux_ctor_leaf {
        leaf
    } else {
        t.ctors[1][0]
    };
    let rows = &mut t.rows;
    let mut done = BTreeSet::new();
    let lnil = rows.levels(&[]);
    let nil = rows.exprs(&[]);
    let zero = rows.zero();
    let one = rows.succ(zero);
    let sort0 = rows.sort(zero);
    let p0 = rows.param(0);
    let name = rows.cnst(left, lnil);
    let block = gets(rows, &mut done, &[name]);
    let q = rank_of(rows, left);
    let key = [("block", block), ("first", first)];
    let idlv = level_params(rows, &[], 0);
    let shlv = level_params(rows, &[], 1);
    let reclv = level_params(rows, &[p0], 0);
    // The member: `typeR` stated as the stored type, its hole `fvar(0, typeR)`, and its
    // application `const(LeftTree, [])` to no parameters.
    let ty = slot_of(rows, left).ty;
    let typer = if spec.member_typer_sort { sort0 } else { ty };
    let th = rows.fvar(0, typer);
    let tholes = gets(rows, &mut done, &[th]);
    rows.row("apps-nil", &[("f", name), ("xs", nil)]);
    let memberapps = gets(rows, &mut done, &[name]);
    let hole = rows.fvar(0, sort0);
    let holes = rows.exprs(&[hole]);
    let rec_slots = [
        nested::slot_named(rows.certificate(), "LeftTree.rec") as u64,
        nested::slot_named(rows.certificate(), "RightTree.rec") as u64,
    ];
    let rec_names = rec_slots.map(|r| rows.cnst(r, lnil));
    let recs = gets(rows, &mut done, &rec_names);
    let pvar1 = if spec.minor_var_type {
        let ty = rows.sort(one);
        rows.fvar(1, ty)
    } else {
        rows.fvar(1, sort0)
    };
    let pvars_entries = [rows.fvar(0, sort0), pvar1];
    let pvars = gets(rows, &mut done, &pvars_entries);
    let pre = rows.exprs(&[sort0, sort0]);
    let (nrecs, nrulestot) = (2, 3);
    let hdr = [
        ("q", q),
        ("nu", 0),
        ("np", 0),
        ("large", 1),
        ("k", 1),
        ("nrecs", nrecs),
        ("naux", 1),
        ("nslots", 2),
        ("ncls", 1),
        ("nminors", 1),
        ("nrulestot", nrulestot),
        ("ntbls", spec.ntbls),
        ("recprefix", nrecs + nrulestot),
        ("sort", one),
        ("isprop", spec.isprop),
        ("recursive", 1),
    ];
    let hdra = [
        ("params", nil),
        ("holes", holes),
        ("tholes", tholes),
        ("phs", nil),
        ("chs", holes),
        ("idlv", idlv),
        ("shlv", shlv),
        ("reclv", reclv),
        ("elim", p0),
        ("recs", recs),
        ("memberapps", memberapps),
    ];
    let gen = [("pre", pre), ("pvars", pvars)];
    // Facts of other families.
    rows.assume(Bus::NpAnchor, &[block, first, q]);
    rows.assume(Bus::NpFvarSeq, &[nil, 0]);
    rows.assume(Bus::NpFvarSeq, &[holes, 0]);
    rows.assume(Bus::ClEq, &[one, zero, 1]);
    rows.assume(Bus::ClNever, &[one, 1]);
    rows.assume(Bus::NpTake, &[pvars, 0, nil]);
    let ctor_types = ctors.map(|k| slot_of(rows, k).ty);
    let mut linst = BTreeSet::new();
    for ty in [ty].iter().chain(&ctor_types) {
        if linst.insert(*ty) {
            rows.assume(Bus::NpLInst, &[*ty, lnil, *ty]);
        }
    }
    let extra = [("zero", zero), ("eqres", 1)];
    rows.row("np-header-hdr", &with(&[&key, &hdr, &hdra, &gen, &extra]));
    rows.row("np-header-close", &with(&[&key, &hdr]));
    // The member and its constructors (`leaf` without fields, `branch` with one).
    let nfs = if spec.swap_ctors { [1, 0] } else { [0, 1] };
    let entry = [
        ("t", 0),
        ("slot", left),
        ("nidx", 0),
        ("nctors", 2),
        ("type", ty),
        ("typer", typer),
        ("x", name),
        ("lnil", lnil),
        ("th", th),
        ("app", name),
        ("head", name),
    ];
    rows.row("np-header-mem", &with(&[&key, &hdr, &hdra, &entry]));
    for (j, &k) in ctors.iter().enumerate() {
        let entry = [
            ("t", 0),
            ("j", j as u64),
            ("slot", k),
            ("nf", nfs[j]),
            ("type", ctor_types[j]),
            ("typer", ctor_types[j]),
            ("mslot", left),
            ("mnidx", 0),
            ("mnctors", 2),
            ("mtype", ty),
            ("mtyper", typer),
        ];
        rows.row("np-header-ctor", &with(&[&key, &hdr, &hdra, &entry]));
    }
    // The recursors: `LeftTree.rec` (two rules) and the auxiliary `RightTree.rec` (one rule).
    let rhs_of = |rows: &mut Rows, r: u64, j: u64| {
        if spec.rhs_bvar == Some((r, j)) {
            rows.bvar(0)
        } else {
            sort0
        }
    };
    let rec_types = rec_slots.map(|r| slot_of(rows, r).ty);
    let aux_nf = if spec.aux_ctor_leaf { 0 } else { 1 };
    for r in 0..2u64 {
        let original = r == 0;
        let tgt = match (original, spec.tgt_orig, spec.tgt_aux) {
            (true, Some(tgt), _) | (false, _, Some(tgt)) => tgt,
            _ => r,
        };
        let nrules = if original { 2 } else { 1 };
        let entry = [
            ("r", r),
            ("a1", 2 * r),
            ("slot", rec_slots[r as usize]),
            ("nidx", 0),
            ("tgt", tgt),
            ("nrules", nrules),
            ("type", rec_types[r as usize]),
            ("cls", 0),
            ("gty", sort0),
            ("x", rec_names[r as usize]),
            ("lnil", lnil),
        ];
        if original {
            let member = [("mslot", left), ("mtype", ty), ("mtyper", typer)];
            rows.row(
                "np-header-rec-orig",
                &with(&[&key, &hdr, &hdra, &entry, &member]),
            );
        } else {
            rows.row("np-header-rec-aux", &with(&[&key, &hdr, &hdra, &entry]));
        }
        for j in 0..nrules {
            let rhs = rhs_of(rows, r, j);
            if original {
                let entry = [
                    ("r", r),
                    ("j", j),
                    ("ctor", ctors[j as usize]),
                    ("nf", nfs[j as usize]),
                    ("rhs", rhs),
                    ("gen", sort0),
                    ("ctype", ctor_types[j as usize]),
                    ("ctyper", ctor_types[j as usize]),
                ];
                rows.row("np-header-rule-orig", &with(&[&key, &hdr, &entry]));
            } else {
                let entry = [
                    ("r", r),
                    ("j", j),
                    ("ctor", aux_ctor),
                    ("nf", aux_nf),
                    ("rhs", rhs),
                    ("gen", sort0),
                ];
                rows.row("np-header-rule-aux", &with(&[&key, &hdr, &entry]));
            }
        }
    }
    let aux_rhs = rhs_of(rows, 1, 0);
    // C12 for `RightTree.rec`: its major premise `RightTree` after `recPrefix = 5` binders.
    let (aux_ty, mut tail) = (rec_types[1], rec_types[1]);
    let mut tails = Vec::new();
    for _ in 0..5 {
        let ExprNode::Pi { body, .. } = rows.expr(tail).node else {
            panic!("RightTree.rec has five leading binders")
        };
        tails.push((tail, body));
        tail = body;
    }
    rows.row("pi-tail-nil", &[("t", tail)]);
    for (n, &(t0, body)) in tails.iter().rev().enumerate() {
        let fields = [
            ("t", t0),
            ("body", body),
            ("tail", tail),
            ("n", n as u64 + 1),
        ];
        rows.row("pi-tail-step", &fields);
    }
    let ExprNode::Pi { domain: dom, body } = rows.expr(tail).node else {
        panic!("the major premise is a binder")
    };
    rows.row("spine-head", &[("e", dom), ("as", nil)]);
    // `RightTree ∉ [LeftTree]`.
    rows.row("ind-member-nil", &[("block", nil), ("c", right)]);
    let fields = [
        ("bit", 0),
        ("block", block),
        ("c", right),
        ("entry", name),
        ("inner", 0),
        ("p", nil),
        ("t", left),
    ];
    rows.row("ind-member-snoc", &fields);
    let entry = [
        ("a", 0),
        ("slot", rec_slots[1]),
        ("nidx", 0),
        ("tgt", spec.tgt_aux.unwrap_or(1)),
        ("nrules", 1),
        ("type", aux_ty),
        ("cls", 0),
        ("gty", sort0),
        ("tail", tail),
        ("dom", dom),
        ("body", body),
        ("head", dom),
        ("us", lnil),
        ("args", nil),
        ("m", right),
        ("gnp", 0),
        ("gnidx", 0),
        ("gnctors", 1),
        ("grec", spec.grec),
        ("premise_0_rank", rank_of(rows, right)),
    ];
    at_first(rows, "np-header-aux", first, &with(&[&hdr, &entry]))
        .fields
        .insert("block".into(), Field::Integer(block));
    let entry = [
        ("a", 0),
        ("j", 0),
        ("m", right),
        ("gnp", 0),
        ("gnctors", 1),
        ("ctor", aux_ctor),
        ("nf", aux_nf),
        ("rhs", aux_rhs),
        ("gen", sort0),
        ("premise_0_rank", rank_of(rows, aux_ctor)),
    ];
    at_first(rows, "np-header-auxrule", first, &with(&[&hdr, &entry]))
        .fields
        .insert("block".into(), Field::Integer(block));
    // Slots: a motive of class 0 and a minor with one IH.
    let motive = [
        ("s", 0),
        ("a1", 0),
        ("a2", 0),
        ("ind", left),
        ("lvls", lnil),
        ("ds", nil),
        ("cls", spec.motive_cls),
        ("ctor", left),
        ("v", pvars_entries[0]),
        ("vty", sort0),
        ("vlv", zero),
    ];
    rows.row("np-header-slot-motive", &with(&[&key, &hdr, &gen, &motive]));
    let (vty, vlv) = if spec.minor_var_type {
        (rows.sort(one), one)
    } else {
        (sort0, zero)
    };
    let minor = [
        ("s", 1),
        ("a1", 1),
        ("a2", 0),
        ("ind", left),
        ("lvls", lnil),
        ("ds", nil),
        ("cls", 0),
        ("ctor", branch),
        ("nihs", 1),
        ("v", pvars_entries[1]),
        ("vty", vty),
        ("vlv", vlv),
    ];
    rows.row("np-header-slot-minor", &with(&[&key, &hdr, &gen, &minor]));
    let ih = [("s", 1), ("l", 0), ("field", 0), ("cls", 0)];
    rows.row("np-header-ih", &with(&[&key, &ih]));
    // One class with one constructor (`branch`, one field) and one kind.
    let cls = [
        ("c", 0),
        ("a1", 0),
        ("ind", left),
        ("lvls", lnil),
        ("ds", nil),
        ("npc", 0),
        ("nidx", 0),
        ("member", spec.cls_member),
        ("nctors", 1),
        ("formerty", ty),
    ];
    rows.row("np-header-cls", &with(&[&key, &hdr, &cls]));
    let clsctor = [("c", 0), ("j", 0), ("slot", branch), ("nf", 1)];
    rows.row("np-header-clsctor", &with(&[&key, &clsctor]));
    let gen_slot = if spec.genctor_leaf { leaf } else { branch };
    let genctor = [
        ("c", 0),
        ("j", 0),
        ("slot", gen_slot),
        ("nf", 1),
        ("tyd", sort0),
        ("tyn", sort0),
        ("s", 1),
    ];
    rows.row("np-header-genctor", &with(&[&key, &genctor]));
    let kind = [
        ("c", 0),
        ("j", 0),
        ("i", 0),
        ("code", 0),
        ("t", 0),
        ("tele", 0),
    ];
    rows.row("np-header-kind", &with(&[&key, &kind]));
    // One projection table with one body.
    let tbl = [("t", 0), ("member", 0), ("ctor", leaf), ("nfields", 1)];
    rows.row("np-header-tbl", &with(&[&key, &tbl]));
    let body = [("t", 0), ("i", 0), ("body", sort0)];
    rows.row("np-header-tblbody", &with(&[&key, &body]));
    // A second entry of a table without checks of its own: its token is never provided.
    match spec.extra {
        Some("np-header-ih") => {
            let ih = [("s", 1), ("l", 1), ("field", 0), ("cls", 0)];
            rows.row("np-header-ih", &with(&[&key, &ih]));
        }
        Some("np-header-clsctor") => {
            let clsctor = [("c", 0), ("j", 1), ("slot", leaf), ("nf", 0)];
            rows.row("np-header-clsctor", &with(&[&key, &clsctor]));
        }
        Some("np-header-kind") => {
            let kind = [
                ("c", 0),
                ("j", 0),
                ("i", 1),
                ("code", 0),
                ("t", 0),
                ("tele", 0),
            ];
            rows.row("np-header-kind", &with(&[&key, &kind]));
        }
        Some("np-header-tbl") => {
            let tbl = [("t", 1), ("member", 0), ("ctor", leaf), ("nfields", 0)];
            rows.row("np-header-tbl", &with(&[&key, &tbl]));
        }
        Some("np-header-tblbody") => {
            let body = [("t", 0), ("i", 1), ("body", sort0)];
            rows.row("np-header-tblbody", &with(&[&key, &body]));
        }
        Some(other) => unreachable!("no extra entry for {other}"),
        None => (),
    }
    (block, hdr.to_vec())
}

/// The honest header is accepted; the header with `fault` is refused by both checkers.
fn control(fault: Spec, reason: &str, expected: Expect, label: &str) {
    let m = Mutations::new();
    let mut t = tree();
    header(&mut t, &Spec::default());
    t.rows.accept(&m);
    let mut t = tree();
    header(&mut t, &fault);
    t.rows.reject(&m, reason, expected, label);
}

/// As [`control`], for a fault in the provide-once tokens.
fn token_control(fault: Spec, label: &str) {
    control(fault, "NpChain", Expect::Bus(Bus::NpChain), label);
}

fn seal(m: &Mutations) -> Expect {
    Expect::Air(air_of(m, "np-header-hdr"))
}

#[test]
fn hdr() {
    let m = Mutations::new();
    let fault = Spec {
        isprop: 1,
        ..Spec::default()
    };
    control(
        fault,
        "isProp is not",
        seal(&m),
        "isProp of a sort not equivalent to zero",
    );
}

#[test]
fn close() {
    let fault = Spec {
        ntbls: 2,
        ..Spec::default()
    };
    token_control(fault, "one table short of nTbls");
}

#[test]
fn mem() {
    let fault = Spec {
        member_typer_sort: true,
        ..Spec::default()
    };
    control(
        fault,
        "missing structural premise NestedPublic(NpLInst",
        Expect::Bus(Bus::NpLInst),
        "member typeR is not NpLInst(type, shLv)",
    );
}

#[test]
fn ctor() {
    let fault = Spec {
        swap_ctors: true,
        ..Spec::default()
    };
    control(
        fault,
        "missing structural premise CtorOf",
        Expect::Bus(Bus::CtorOf),
        "constructors out of order",
    );
}

#[test]
fn rec_orig() {
    let m = Mutations::new();
    let fault = Spec {
        tgt_orig: Some(1),
        ..Spec::default()
    };
    control(
        fault,
        "original recursor target",
        seal(&m),
        "tgt of r = 0 is 1",
    );
}

#[test]
fn rec_aux() {
    let m = Mutations::new();
    let fault = Spec {
        tgt_aux: Some(0),
        ..Spec::default()
    };
    control(
        fault,
        "auxiliary recursor target",
        seal(&m),
        "auxiliary tgt below k",
    );
}

#[test]
fn rule_orig() {
    let m = Mutations::new();
    let fault = Spec {
        rhs_bvar: Some((0, 1)),
        ..Spec::default()
    };
    control(
        fault,
        "rule rhs is not Syntax",
        seal(&m),
        "open original rhs",
    );
}

#[test]
fn rule_aux() {
    let m = Mutations::new();
    let fault = Spec {
        rhs_bvar: Some((1, 0)),
        ..Spec::default()
    };
    control(
        fault,
        "rule rhs is not Syntax",
        seal(&m),
        "open auxiliary rhs",
    );
}

#[test]
fn slot_motive() {
    let m = Mutations::new();
    let fault = Spec {
        motive_cls: 1,
        ..Spec::default()
    };
    control(
        fault,
        "motive class ordinal",
        seal(&m),
        "motive of class 1 first",
    );
}

#[test]
fn slot_minor() {
    let m = Mutations::new();
    let fault = Spec {
        minor_var_type: true,
        ..Spec::default()
    };
    control(fault, "slot variable", seal(&m), "minor variable in Type");
}

#[test]
fn ih() {
    let fault = Spec {
        extra: Some("np-header-ih"),
        ..Spec::default()
    };
    token_control(fault, "IH beyond nIhs");
}

#[test]
fn cls() {
    let fault = Spec {
        cls_member: 2,
        ..Spec::default()
    };
    control(
        fault,
        "class member",
        Expect::Bus(Bus::Range12),
        "member beyond k",
    );
}

#[test]
fn clsctor() {
    let fault = Spec {
        extra: Some("np-header-clsctor"),
        ..Spec::default()
    };
    token_control(fault, "class constructor beyond nCtors");
}

#[test]
fn genctor() {
    let fault = Spec {
        genctor_leaf: true,
        ..Spec::default()
    };
    control(
        fault,
        "missing structural premise NestedPublic(NpClsCtor",
        Expect::Bus(Bus::NpClsCtor),
        "generated constructor of another slot",
    );
}

#[test]
fn kind() {
    let fault = Spec {
        extra: Some("np-header-kind"),
        ..Spec::default()
    };
    token_control(fault, "kind beyond nF");
}

#[test]
fn tbl() {
    let fault = Spec {
        extra: Some("np-header-tbl"),
        ..Spec::default()
    };
    token_control(fault, "table beyond nTbls");
}

#[test]
fn tblbody() {
    let fault = Spec {
        extra: Some("np-header-tblbody"),
        ..Spec::default()
    };
    token_control(fault, "body beyond nFields");
}

#[test]
fn aux() {
    let fault = Spec {
        grec: 0,
        ..Spec::default()
    };
    control(
        fault,
        "missing ranked premise 0",
        Expect::Bus(Bus::IndData),
        "container data with another recursive flag",
    );
}

#[test]
fn auxrule() {
    let fault = Spec {
        aux_ctor_leaf: true,
        ..Spec::default()
    };
    control(
        fault,
        "missing structural premise CtorOf",
        Expect::Bus(Bus::CtorOf),
        "auxiliary rule of another constructor",
    );
}
