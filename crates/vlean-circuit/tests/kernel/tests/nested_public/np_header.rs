//! Controls of the `header` rules (`docs/nested-public/header.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`. The chain rules run on one header of the
//! mutual block `LeftTree`/`RightTree` (`InductiveAdmission.lean`) with every table filled and
//! closed; a rejected control changes one value of that header everywhere it appears, so only the
//! check under test fails. The auxiliary rules read stated header facts.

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
struct Spec {
    recprefix_extra: u64,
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
    extra: Option<&'static str>,
}

impl Default for Spec {
    fn default() -> Self {
        Self {
            recprefix_extra: 0,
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

/// One honest header of `t` with the fault of `spec`, as rows; returns the key's `block`.
fn header(t: &mut Tree, spec: &Spec) -> u64 {
    let first = t.first;
    let [left, right] = t.members;
    let mut ctors = t.ctors.clone();
    if spec.swap_ctors {
        ctors[0].swap(0, 1);
    }
    let rows = &mut t.rows;
    let mut done = BTreeSet::new();
    let lnil = rows.levels(&[]);
    let nil = rows.exprs(&[]);
    let zero = rows.zero();
    let one = rows.succ(zero);
    let sort0 = rows.sort(zero);
    let names = [left, right].map(|m| rows.cnst(m, lnil));
    let block = gets(rows, &mut done, &names);
    let q = rank_of(rows, left);
    let key = [("block", block), ("first", first)];
    // `LevelParams` of `idLv = []` at 0, `shLv = []` at `L = 1`, `recLv = [param 0]` at 0.
    let p0 = rows.param(0);
    let reclv = rows.levels(&[p0]);
    rows.row("lparams-nil", &[("us", lnil), ("start", 0)]);
    rows.row("lparams-nil", &[("us", lnil), ("start", 1)]);
    let fields = [("us", reclv), ("start", 0), ("p", lnil), ("u", p0)];
    rows.row("lparams-snoc", &fields);
    // Members: `typeR = type` (no universe parameter), holes `fvar(t, typeR)`.
    let types = [left, right].map(|m| slot_of(rows, m).ty);
    let typers = if spec.member_typer_sort {
        [sort0, types[1]]
    } else {
        types
    };
    let tholes: Vec<u64> = (0..2).map(|i| rows.fvar(i, typers[i as usize])).collect();
    let tholes = gets(rows, &mut done, &tholes);
    for name in names {
        rows.row("apps-nil", &[("f", name), ("xs", nil)]);
    }
    let memberapps = gets(rows, &mut done, &names);
    let holes: Vec<u64> = (0..2).map(|i| rows.fvar(i, sort0)).collect();
    let holes = rows.exprs(&holes);
    let chs = holes;
    let recs_slots = [
        nested::slot_named(rows.certificate(), "LeftTree.rec") as u64,
        nested::slot_named(rows.certificate(), "RightTree.rec") as u64,
        nested::slot_named(rows.certificate(), "LeftTree.rec") as u64,
    ];
    let rec_names = recs_slots.map(|r| rows.cnst(r, lnil));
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
    let ntbls = spec.ntbls;
    let (nrecs, nrulestot) = (3, 4);
    let hdr = [
        ("q", q),
        ("nu", 0),
        ("np", 0),
        ("large", 1),
        ("k", 2),
        ("nrecs", nrecs),
        ("naux", 1),
        ("nslots", 2),
        ("ncls", 1),
        ("nminors", 1),
        ("nrulestot", nrulestot),
        ("ntbls", ntbls),
        ("recprefix", nrecs + nrulestot + spec.recprefix_extra),
        ("sort", one),
        ("isprop", 0),
        ("recursive", 1),
    ];
    let hdra = [
        ("params", nil),
        ("holes", holes),
        ("tholes", tholes),
        ("phs", nil),
        ("chs", chs),
        ("idlv", lnil),
        ("shlv", lnil),
        ("reclv", reclv),
        ("elim", p0),
        ("recs", recs),
        ("memberapps", memberapps),
    ];
    let gen = [("pre", pre), ("pvars", pvars)];
    // Facts of other families.
    rows.assume(Bus::NpAnchor, &[block, first, q]);
    rows.assume(Bus::NpFvarSeq, &[nil, 0]);
    rows.assume(Bus::NpFvarSeq, &[chs, 0]);
    rows.assume(Bus::ClEq, &[one, zero, 1]);
    rows.assume(Bus::ClNever, &[one, 1]);
    rows.assume(Bus::NpTake, &[pvars, 0, nil]);
    let mut linst = BTreeSet::new();
    let ctor_types: Vec<Vec<u64>> = ctors
        .iter()
        .map(|ks| ks.iter().map(|&k| slot_of(rows, k).ty).collect())
        .collect();
    for ty in types.iter().chain(ctor_types.iter().flatten()) {
        if linst.insert(*ty) {
            rows.assume(Bus::NpLInst, &[*ty, lnil, *ty]);
        }
    }
    let extra = [("zero", zero), ("eqres", 1)];
    rows.row("np-header-hdr", &with(&[&key, &hdr, &hdra, &gen, &extra]));
    rows.row("np-header-close", &with(&[&key, &hdr]));
    // Members and their constructors.
    let nctors = [2, 1];
    let nfs = [[0, 1], [1, 0]];
    for t in 0..2 {
        let m = [left, right][t];
        let entry = [
            ("t", t as u64),
            ("slot", m),
            ("nidx", 0),
            ("nctors", nctors[t]),
            ("type", types[t]),
            ("typer", typers[t]),
            ("x", names[t]),
            ("lnil", lnil),
            ("th", rows.fvar(t as u64, typers[t])),
            ("app", names[t]),
            ("head", names[t]),
        ];
        rows.row("np-header-mem", &with(&[&key, &hdr, &hdra, &entry]));
        for j in 0..nctors[t] as usize {
            let k = ctors[t][j];
            let nf = if spec.swap_ctors && t == 0 {
                nfs[0][1 - j]
            } else {
                nfs[t][j]
            };
            let entry = [
                ("t", t as u64),
                ("j", j as u64),
                ("slot", k),
                ("nf", nf),
                ("type", ctor_types[t][j]),
                ("typer", ctor_types[t][j]),
                ("mslot", m),
                ("mnidx", 0),
                ("mnctors", nctors[t]),
                ("mtype", types[t]),
                ("mtyper", typers[t]),
            ];
            rows.row("np-header-ctor", &with(&[&key, &hdr, &hdra, &entry]));
        }
    }
    // Recursors and their rules: two originals and one auxiliary with one rule.
    let rhs = match spec.rhs_bvar {
        Some(_) => rows.bvar(0),
        None => sort0,
    };
    let mut a1 = 0;
    for r in 0..3usize {
        let original = r < 2;
        let nrules = if original { nctors[r] } else { 1 };
        let tgt = match (original, spec.tgt_orig, spec.tgt_aux) {
            (true, Some(tgt), _) if r == 0 => tgt,
            (false, _, Some(tgt)) => tgt,
            (true, ..) => r as u64,
            (false, ..) => 2,
        };
        let entry = [
            ("r", r as u64),
            ("a1", a1),
            ("slot", recs_slots[r]),
            ("nidx", 0),
            ("tgt", tgt),
            ("nrules", nrules),
            ("type", slot_of(rows, recs_slots[r]).ty),
            ("cls", 0),
            ("gty", sort0),
            ("x", rec_names[r]),
            ("lnil", lnil),
        ];
        a1 += nrules;
        if original {
            let member = [
                ("mslot", [left, right][r]),
                ("mtype", types[r]),
                ("mtyper", typers[r]),
            ];
            rows.row(
                "np-header-rec-orig",
                &with(&[&key, &hdr, &hdra, &entry, &member]),
            );
        } else {
            rows.row("np-header-rec-aux", &with(&[&key, &hdr, &hdra, &entry]));
        }
        for j in 0..nrules as usize {
            let bad = spec.rhs_bvar == Some((r as u64, j as u64));
            let body = if bad { rhs } else { sort0 };
            if original {
                let nf = if spec.swap_ctors && r == 0 {
                    nfs[0][1 - j]
                } else {
                    nfs[r][j]
                };
                let entry = [
                    ("r", r as u64),
                    ("j", j as u64),
                    ("ctor", ctors[r][j]),
                    ("nf", nf),
                    ("rhs", body),
                    ("gen", sort0),
                    ("ctype", ctor_types[r][j]),
                    ("ctyper", ctor_types[r][j]),
                ];
                rows.row("np-header-rule-orig", &with(&[&key, &hdr, &entry]));
            } else {
                let entry = [
                    ("r", r as u64),
                    ("j", j as u64),
                    ("ctor", ctors[0][0]),
                    ("nf", 0),
                    ("rhs", body),
                    ("gen", sort0),
                ];
                rows.row("np-header-rule-aux", &with(&[&key, &hdr, &entry]));
            }
        }
    }
    // Slots: a motive of class 0 and a minor with one IH.
    let leaf = t.ctors[0][0];
    let branch = t.ctors[0][1];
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
        ("formerty", types[0]),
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
    block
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

/// As [`control`], for a fault only the circuit sees: the replay does not count provide-once
/// tokens (contract issue).
fn circuit_control(fault: Spec, expected: Expect, label: &str) {
    let m = Mutations::new();
    let mut t = tree();
    header(&mut t, &Spec::default());
    t.rows.accept(&m);
    let mut t = tree();
    header(&mut t, &fault);
    let traces = t.rows.traces(&m);
    t.rows.reject_traces(&m, &traces, expected, label);
}

fn seal(m: &Mutations) -> Expect {
    Expect::Air(air_of(m, "np-header-hdr"))
}

#[test]
fn hdr() {
    let m = Mutations::new();
    let fault = Spec {
        recprefix_extra: 1,
        ..Spec::default()
    };
    control(fault, "recPrefix is not", seal(&m), "recPrefix off by one");
}

#[test]
fn close() {
    let fault = Spec {
        ntbls: 2,
        ..Spec::default()
    };
    circuit_control(fault, Expect::Bus(Bus::NpChain), "one table short of nTbls");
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
        tgt_aux: Some(1),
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
        rhs_bvar: Some((2, 0)),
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
    circuit_control(fault, Expect::Bus(Bus::NpChain), "IH beyond nIhs");
}

#[test]
fn cls() {
    let fault = Spec {
        cls_member: 3,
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
    circuit_control(
        fault,
        Expect::Bus(Bus::NpChain),
        "class constructor beyond nCtors",
    );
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
    circuit_control(fault, Expect::Bus(Bus::NpChain), "kind beyond nF");
}

#[test]
fn tbl() {
    let fault = Spec {
        extra: Some("np-header-tbl"),
        ..Spec::default()
    };
    circuit_control(fault, Expect::Bus(Bus::NpChain), "table beyond nTbls");
}

#[test]
fn tblbody() {
    let fault = Spec {
        extra: Some("np-header-tblbody"),
        ..Spec::default()
    };
    circuit_control(fault, Expect::Bus(Bus::NpChain), "body beyond nFields");
}

/// An auxiliary recursor `2` (`a = 0`) of the header of `t`, stated by hand, whose major premise
/// is `SmallChoice` behind `recPrefix = 1` binders, with `nrules` rules; its `np-header-aux` row
/// and one `np-header-auxrule` row per constructor of `ctors`.
fn auxiliary(t: &mut Tree, nrules: u64, ctors: &[u64]) {
    let first = t.first;
    let rows = &mut t.rows;
    let lnil = rows.levels(&[]);
    let nil = rows.exprs(&[]);
    let zero = rows.zero();
    let sort0 = rows.sort(zero);
    let m = nested::slot_named(rows.certificate(), "SmallChoice") as u64;
    let names = t.members.map(|c| rows.cnst(c, lnil));
    let block = rows.exprs(&names);
    let hdr = [
        ("q", first),
        ("nu", 0),
        ("np", 0),
        ("large", 1),
        ("k", 2),
        ("nrecs", 3),
        ("naux", 1),
        ("nslots", 0),
        ("ncls", 1),
        ("nminors", 0),
        ("nrulestot", 0),
        ("ntbls", 0),
        ("recprefix", 1),
        ("sort", zero),
        ("isprop", 1),
        ("recursive", 0),
    ];
    let values: Vec<u64> = [block, first]
        .into_iter()
        .chain(hdr.iter().map(|(_, v)| *v))
        .collect();
    rows.assume(Bus::NpHdr, &values);
    // `type = Π (_ : Prop), Π (_ : SmallChoice), Prop`.
    let dom = rows.cnst(m, lnil);
    let tail = rows.pi(dom, sort0);
    let ty = rows.pi(sort0, tail);
    rows.row("pi-tail-nil", &[("t", tail)]);
    let fields = [("t", ty), ("body", tail), ("tail", tail), ("n", 1)];
    rows.row("pi-tail-step", &fields);
    rows.row("spine-head", &[("e", dom), ("as", nil)]);
    // `SmallChoice ∉ [LeftTree, RightTree]`.
    rows.row("ind-member-nil", &[("block", nil), ("c", m)]);
    for n in 1..=2 {
        let (b, p) = (rows.exprs(&names[..n]), rows.exprs(&names[..n - 1]));
        let fields = [
            ("bit", 0),
            ("block", b),
            ("c", m),
            ("entry", names[n - 1]),
            ("inner", 0),
            ("p", p),
            ("t", t.members[n - 1]),
        ];
        rows.row("ind-member-snoc", &fields);
    }
    let rec = [block, first, 2, 0, 0, 2, nrules, ty, 0, sort0];
    rows.assume(Bus::NpRecE, &rec);
    let entry = [
        ("a", 0),
        ("slot", 0),
        ("nidx", 0),
        ("tgt", 2),
        ("nrules", nrules),
        ("type", ty),
        ("cls", 0),
        ("gty", sort0),
        ("tail", tail),
        ("dom", dom),
        ("body", sort0),
        ("head", dom),
        ("us", lnil),
        ("args", nil),
        ("m", m),
        ("gnp", 0),
        ("gnidx", 0),
        ("gnctors", 2),
        ("grec", 0),
        ("premise_0_rank", rank_of(rows, m)),
    ];
    let fields = with(&[&hdr, &entry]);
    at_first(rows, "np-header-aux", first, &fields)
        .fields
        .insert("block".into(), Field::Integer(block));
    for (j, &ctor) in ctors.iter().enumerate() {
        rows.assume(
            Bus::NpRuleE,
            &[block, first, 2, j as u64, ctor, 0, sort0, sort0],
        );
        let entry = [
            ("a", 0),
            ("j", j as u64),
            ("m", m),
            ("gnp", 0),
            ("gnctors", 2),
            ("ctor", ctor),
            ("nf", 0),
            ("rhs", sort0),
            ("gen", sort0),
            ("premise_0_rank", rank_of(rows, ctor)),
        ];
        let fields = with(&[&hdr, &entry]);
        at_first(rows, "np-header-auxrule", first, &fields)
            .fields
            .insert("block".into(), Field::Integer(block));
    }
}

fn choice_ctors(t: &Tree) -> [u64; 2] {
    ["SmallChoice.left", "SmallChoice.right"]
        .map(|name| nested::slot_named(t.rows.certificate(), name) as u64)
}

#[test]
fn aux() {
    let m = Mutations::new();
    let mut t = tree();
    let ctors = choice_ctors(&t);
    auxiliary(&mut t, 2, &ctors);
    t.rows.accept(&m);
    // Rejected: three rules for a container with two constructors.
    let mut t = tree();
    auxiliary(&mut t, 3, &[]);
    t.rows.reject(
        &m,
        "rule count is not |m.ctors|",
        Expect::Air(air_of(&m, "np-header-aux")),
        "rule count beyond the container's",
    );
}

#[test]
fn auxrule() {
    let m = Mutations::new();
    let mut t = tree();
    let ctors = choice_ctors(&t);
    auxiliary(&mut t, 2, &ctors);
    t.rows.accept(&m);
    // Rejected: the container's constructors in the wrong order.
    let mut t = tree();
    let [left, right] = choice_ctors(&t);
    auxiliary(&mut t, 2, &[right, left]);
    t.rows.reject(
        &m,
        "missing structural premise CtorOf",
        Expect::Bus(Bus::CtorOf),
        "auxiliary rules out of order",
    );
}
