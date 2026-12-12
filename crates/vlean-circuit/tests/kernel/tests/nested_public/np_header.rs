//! Controls of the `header` rules (`docs/nested-public/header.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, on one header with every table filled
//! and closed. The block is `[AnnotatedField]` (`InductiveAdmission.lean`), anchored at its own
//! admission rank (`first = q`); its auxiliary recursor is `RightIndex.rec` over the container
//! `RightIndex`, admitted earlier. A rejected control changes one value of that header everywhere
//! it appears, so only the check under test fails. The facts of other families are stated by
//! hand, each computed (`NpLInst` by substitution, `ClEq`/`ClNever` by `vlean_conleche`).

use std::collections::BTreeSet;

use vlean_circuit::air::Bus;

use super::harness::{air_of, Rows};
use vlean_cert::{ArrayNode, LevelNode};
use vlean_conleche::level::{self as cl, Level as ClLevel};
use vlean_hash as hash;

use super::np_view::{at_first, field, rank_of, slot_of};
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

/// The block's slots in an emitted certificate: the member `AnnotatedField` and its constructor
/// and recursor, the container `RightIndex` (member 1 of the earlier block `LeftIndex`/`RightIndex`)
/// with its constructor and recursor, and `LeftIndex.start`.
pub(super) struct Block {
    pub rows: Rows,
    /// The member's admission rank, also the key's `first`.
    pub q: u64,
    pub member: u64,
    pub mk: u64,
    pub rec: u64,
    pub container: u64,
    pub step: u64,
    pub aux_rec: u64,
    pub start: u64,
}

pub(super) fn block() -> Block {
    let (cert, importer) =
        emit_with_importer(INDUCTIVES, &["LeftIndex", "RightIndex", "AnnotatedField"]);
    let slot = |name: &str| nested::slot_named(&cert, name) as u64;
    let member = slot("AnnotatedField");
    let rank = |c: u64| {
        cert.slots.rows[c as usize]
            .node
            .role
            .admission_rank()
            .unwrap()
    };
    let (q, left) = (rank(member), slot("LeftIndex"));
    let [mk, rec, container, step, aux_rec, start] = [
        "AnnotatedField.mk",
        "AnnotatedField.rec",
        "RightIndex",
        "RightIndex.step",
        "RightIndex.rec",
        "LeftIndex.start",
    ]
    .map(slot);
    assert!(
        rank(container) < q,
        "the container is admitted before the block"
    );
    let mut b = Block {
        q,
        member,
        mk,
        rec,
        container,
        step,
        aux_rec,
        start,
        rows: Rows::from_certificate(cert),
    };
    // `CtorOf(k, c, j)` from the certificate, or added under the block's bound root.
    let parents = [
        ("AnnotatedField", b.member, 0, b.mk),
        ("RightIndex", b.container, 1, b.step),
        ("RightIndex", left, 0, b.start),
    ];
    for (name, c, i, k) in parents {
        let decl = importer
            .decls
            .iter()
            .find(|d| importer.name_string(d.name) == name)
            .unwrap();
        let block = &importer.blocks[decl.block.unwrap() as usize];
        let bound = hash::to_u32s(&hash::inductive::bind_block(
            block.address,
            block.interfaces,
        ));
        let has = b.rows.certificate().rules.iter().any(|r| {
            r.rule == "ctor-parent"
                && field(r, "k") == k
                && field(r, "c") == c
                && field(r, "j") == 0
        });
        if !has {
            let row = b
                .rows
                .row("ctor-parent", &[("c", c), ("k", k), ("i", i), ("j", 0)]);
            row.fields.insert("root".into(), Field::Digest(bound));
        }
    }
    b
}

fn level_node(rows: &Rows, id: u64) -> LevelNode {
    let store = &rows.certificate().stores.levels;
    let row = store
        .rows
        .iter()
        .find(|r| r.id(store.providers) == Some(id));
    row.unwrap().node.node.clone()
}

fn level_array(rows: &Rows, id: u64) -> Vec<u64> {
    let store = &rows.certificate().stores.level_arrays;
    let row = store
        .rows
        .iter()
        .find(|r| r.id(store.providers) == Some(id));
    match row.unwrap().node.node {
        ArrayNode::Nil => Vec::new(),
        ArrayNode::Snoc { prefix, entry } => {
            let mut entries = level_array(rows, prefix);
            entries.push(entry);
            entries
        }
    }
}

/// `instantiateLevelParams (formals 1) [param 1]` on a level: `param 0 ↦ param 1`
/// (`docs/nested-public/contract.md` §0, A2).
fn shift_level(rows: &mut Rows, l: u64) -> u64 {
    match level_node(rows, l) {
        LevelNode::Zero => l,
        LevelNode::Param { index } => rows.param(index + 1),
        LevelNode::Succ { level } => {
            let level = shift_level(rows, level);
            rows.succ(level)
        }
        LevelNode::Max { left, right } => {
            let (left, right) = (shift_level(rows, left), shift_level(rows, right));
            rows.max(left, right)
        }
        LevelNode::Imax { left, right } => {
            let (left, right) = (shift_level(rows, left), shift_level(rows, right));
            rows.imax(left, right)
        }
    }
}

/// `NpLInst(e, [param 1]) = e'` of a stored term with one universe parameter (K22).
pub(super) fn shift(rows: &mut Rows, e: u64) -> u64 {
    match rows.expr(e).node.clone() {
        ExprNode::Bvar { .. } | ExprNode::Nat { .. } | ExprNode::Str { .. } => e,
        ExprNode::Fvar { level, ty } => {
            let ty = shift(rows, ty);
            rows.fvar(level, ty)
        }
        ExprNode::Sort { level } => {
            let level = shift_level(rows, level);
            rows.sort(level)
        }
        ExprNode::Const { slot, levels } => {
            let entries: Vec<u64> = level_array(rows, levels)
                .into_iter()
                .map(|l| shift_level(rows, l))
                .collect();
            let levels = rows.levels(&entries);
            rows.cnst(slot, levels)
        }
        ExprNode::App { function, argument } => {
            let (f, a) = (shift(rows, function), shift(rows, argument));
            rows.app(f, a)
        }
        ExprNode::Lam { domain, body } => {
            let (d, b) = (shift(rows, domain), shift(rows, body));
            rows.lam(d, b)
        }
        ExprNode::Pi { domain, body } => {
            let (d, b) = (shift(rows, domain), shift(rows, body));
            rows.pi(d, b)
        }
        ExprNode::Let { ty, value, body } => {
            let (t, v, b) = (shift(rows, ty), shift(rows, value), shift(rows, body));
            rows.let_(t, v, b)
        }
        ExprNode::Proj {
            structure,
            index,
            target,
        } => {
            let target = shift(rows, target);
            rows.proj(structure, index, target)
        }
    }
}

/// The values of one header, before rows are written; a fault changes one of them.
#[derive(Clone, Default)]
pub(super) struct Spec {
    isprop: Option<u64>,
    idlv_shifted: bool,
    elim_zero: bool,
    block_twice: bool,
    first_at_container: bool,
    no_ind_member: bool,
    aux_nidx: Option<u64>,
    aux_no_rules: bool,
    grec: Option<u64>,
    aux_ctor_start: bool,
    member_typer_sort: bool,
    ctor_typer_sort: bool,
    tholes_wrong: bool,
    memberapps_wrong: bool,
    tgt_orig: Option<u64>,
    tgt_aux: Option<u64>,
    rec_nidx: Option<u64>,
    rhs_bvar: Option<u64>,
    rule_nf: Option<u64>,
    motive_cls: Option<u64>,
    motive_ctor_mk: bool,
    minor_ind_member: bool,
    minor_lvls: bool,
    minor_var_type: bool,
    cls_member: Option<u64>,
    genctor_step: bool,
    ntbls: Option<u64>,
    extra: Option<&'static str>,
    duplicate: Option<&'static str>,
    /// `"no-member"` (`k = 0`), `"no-aux"` (`nAux = 0`), `"three-recs"` (a recursor beyond
    /// `k + nAux`), `"recprefix"` (`recPrefix` one too large); the rest of the header follows.
    shape: Option<&'static str>,
    /// A fact of another family not stated.
    skip: Option<Bus>,
    ctor_type_sort: bool,
    q_plus: bool,
    /// `"mem"` or `"ctor"`: that row reads a header whose `shLv` is empty, one short of `nu = 1`.
    short_shlv: Option<&'static str>,
    minor_ds: bool,
    aux_rule_nf_one: bool,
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

/// `Option Bool` code (`docs/nested-public/contract.md` §0).
fn code(b: Option<bool>) -> u64 {
    match b {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}

/// The rows of one honest header with the fault of `spec`: `nu = 1`, `nP = 1`, `L = 1`, the
/// member `AnnotatedField` (one constructor, two fields), the auxiliary `RightIndex.rec` (one
/// rule) with `nIdx = 1`, so `recPrefix + nIdx = 5 + 1` reaches its major premise; two classes
/// (the member and the container), four slots (two motives, two minors, one IH), two kinds per
/// class constructor, and one table with two bodies. Returns the key's `block` and the `NpHdr`
/// fields.
pub(super) fn header(b: &mut Block, spec: &Spec) -> (u64, Vec<(&'static str, u64)>) {
    let first = if spec.first_at_container {
        rank_of(&b.rows, b.container)
    } else {
        b.q
    };
    let (member, mk, container, step) = (b.member, b.mk, b.container, b.step);
    let rows = &mut b.rows;
    let mut done = BTreeSet::new();
    let lnil = rows.levels(&[]);
    let nil = rows.exprs(&[]);
    let zero = rows.zero();
    let sort0 = rows.sort(zero);
    let (p0, p1) = (rows.param(0), rows.param(1));
    let sort = rows.succ(p0);
    let name = rows.cnst(member, lnil);
    let k: u64 = u64::from(spec.shape != Some("no-member"));
    let naux: u64 = u64::from(spec.shape != Some("no-aux"));
    let extra_rec = spec.shape == Some("three-recs");
    let names: &[u64] = if k == 0 {
        &[]
    } else if spec.block_twice {
        &[name, name]
    } else {
        &[name]
    };
    let block = gets(rows, &mut done, names);
    let key = [("block", block), ("first", first)];
    let idlv = if spec.idlv_shifted {
        level_params(rows, &[p1], 1)
    } else {
        level_params(rows, &[p0], 0)
    };
    let shlv = level_params(rows, &[p1], 1);
    let reclv = level_params(rows, &[p0, p1], 0);
    // The member's types, shifted (`typeR = NpLInst(type, shLv)`), its hole and application.
    let ty = slot_of(rows, member).ty;
    let typer = if spec.member_typer_sort {
        sort0
    } else {
        shift(rows, ty)
    };
    let ctor_ty = slot_of(rows, mk).ty;
    let ctor_typer = if spec.ctor_typer_sort {
        sort0
    } else {
        shift(rows, ctor_ty)
    };
    let type_u = rows.sort(sort);
    let param = rows.fvar(0, type_u);
    let params = gets(rows, &mut done, &[param]);
    let th = if spec.tholes_wrong {
        rows.fvar(1, sort0)
    } else {
        rows.fvar(1, typer)
    };
    let tholes = if k == 0 {
        nil
    } else {
        gets(rows, &mut done, &[th])
    };
    let head = rows.cnst(member, shlv);
    let honest_app = rows.app(head, param);
    rows.row("apps-nil", &[("f", head), ("xs", nil)]);
    let fields = [
        ("f", head),
        ("xs", params),
        ("p", nil),
        ("x", param),
        ("g", head),
        ("out", honest_app),
    ];
    rows.row("apps-snoc", &fields);
    let app = if spec.memberapps_wrong {
        rows.app(head, sort0)
    } else {
        honest_app
    };
    let memberapps = if k == 0 {
        nil
    } else {
        gets(rows, &mut done, &[app])
    };
    let phs = {
        let x = rows.fvar(0, sort0);
        rows.exprs(&[x])
    };
    let chs = if k == 0 {
        nil
    } else {
        let x = rows.fvar(1, sort0);
        rows.exprs(&[x])
    };
    let recs_slots = [b.rec, b.aux_rec];
    let rec_names = recs_slots.map(|r| rows.cnst(r, lnil));
    let mut rec_list = Vec::new();
    if k == 1 {
        rec_list.push(rec_names[0]);
    }
    if naux == 1 {
        rec_list.push(rec_names[1]);
    }
    if extra_rec {
        rec_list.push(rec_names[1]);
    }
    let recs = gets(rows, &mut done, &rec_list);
    let mut pvars_entries = vec![param];
    for s in 0..4 {
        let ty = if spec.minor_var_type && s == 2 {
            rows.sort(sort)
        } else {
            sort0
        };
        pvars_entries.push(rows.fvar(1 + s, ty));
    }
    let pvars = gets(rows, &mut done, &pvars_entries);
    let pre = rows.exprs(&[sort0; 5]);
    let aux_rules: u64 = if spec.aux_no_rules || naux == 0 { 0 } else { 1 };
    let nrecs = k + naux + u64::from(extra_rec);
    let nrulestot = k + aux_rules;
    let recprefix = 1 + nrecs + nrulestot + u64::from(spec.shape == Some("recprefix"));
    let aux_nidx = spec.aux_nidx.unwrap_or(6 - recprefix);
    let q = b.q + u64::from(spec.q_plus);
    let eqres = code(cl::is_equiv(&cl::succ(ClLevel::Param(0)), &ClLevel::Zero));
    let hdr = [
        ("q", q),
        ("nu", 1),
        ("np", 1),
        ("large", 1),
        ("k", k),
        ("nrecs", nrecs),
        ("naux", naux),
        ("nslots", 4),
        ("ncls", 2),
        ("nminors", 2),
        ("nrulestot", nrulestot),
        ("ntbls", spec.ntbls.unwrap_or(1)),
        ("recprefix", recprefix),
        ("sort", sort),
        ("isprop", spec.isprop.unwrap_or(u64::from(eqres == 2))),
        ("recursive", 0),
    ];
    let hdra = [
        ("params", params),
        ("holes", chs),
        ("tholes", tholes),
        ("phs", phs),
        ("chs", chs),
        ("idlv", idlv),
        ("shlv", shlv),
        ("reclv", reclv),
        ("elim", if spec.elim_zero { zero } else { p0 }),
        ("recs", recs),
        ("memberapps", memberapps),
    ];
    let gen = [("pre", pre), ("pvars", pvars)];
    // Facts of other families, each true of its arguments.
    let assume = |rows: &mut Rows, bus: Bus, values: &[u64]| {
        if spec.skip != Some(bus) {
            rows.assume(bus, values);
        }
    };
    assume(rows, Bus::NpAnchor, &[block, first, q]);
    assume(rows, Bus::NpFvarSeq, &[phs, 0]);
    assume(rows, Bus::NpFvarSeq, &[chs, 1]);
    assume(rows, Bus::ClEq, &[sort, zero, eqres]);
    let never = u64::from(cl::is_never_zero(&cl::succ(ClLevel::Param(0))));
    assert_eq!(never, 1);
    assume(rows, Bus::ClNever, &[sort, never]);
    assume(rows, Bus::NpTake, &[pvars, 1, params]);
    let honest_typer = shift(rows, ty);
    assume(rows, Bus::NpLInst, &[ty, shlv, honest_typer]);
    let honest_ctor_typer = shift(rows, ctor_ty);
    assume(rows, Bus::NpLInst, &[ctor_ty, shlv, honest_ctor_typer]);
    // A constructor entry stated at type `Sort 0`, whose shift is itself.
    let (ctor_ty, ctor_typer) = if spec.ctor_type_sort {
        assume(rows, Bus::NpLInst, &[sort0, shlv, sort0]);
        (sort0, sort0)
    } else {
        (ctor_ty, ctor_typer)
    };
    let extra = [("zero", zero), ("eqres", eqres)];
    rows.row("np-header-hdr", &with(&[&key, &hdr, &hdra, &gen, &extra]));
    rows.row("np-header-close", &with(&[&key, &hdr]));
    // `short_shlv`: the `mem` or `ctor` row reads a header stated by hand whose `shLv` is empty
    // (the `hdr` row's own stays honest), with every field the row reads derived from it: the
    // raw type as `typeR` (`NpLInst` at no levels) and, for `mem`, the hole and the member
    // application at that `typeR` and `shLv`. The rows that read the row's entry read it too.
    let (mut hdra_mem, mut hdra_ctor) = (hdra, hdra);
    let forged = |rows: &mut Rows, hdra: &[(&'static str, u64)]| {
        let get = |name: &str| hdra.iter().find(|(n, _)| *n == name).unwrap().1;
        let values = [
            "params",
            "holes",
            "tholes",
            "phs",
            "chs",
            "idlv",
            "shlv",
            "reclv",
            "elim",
            "names",
            "recs",
            "memberapps",
        ]
        .map(|name| if name == "names" { block } else { get(name) });
        rows.assume(Bus::NpHdrA, &[&[block, first][..], &values].concat());
    };
    let set = |hdra: &mut [(&'static str, u64)], name: &str, value: u64| {
        hdra.iter_mut().find(|(n, _)| *n == name).unwrap().1 = value;
    };
    let (typer, th, head, app) = if spec.short_shlv == Some("mem") {
        rows.assume(Bus::NpLInst, &[ty, lnil, ty]);
        let th = rows.fvar(1, ty);
        let tholes = gets(rows, &mut done, &[th]);
        let head = rows.cnst(member, lnil);
        let app = rows.app(head, param);
        rows.row("apps-nil", &[("f", head), ("xs", nil)]);
        let fields = [
            ("f", head),
            ("xs", params),
            ("p", nil),
            ("x", param),
            ("g", head),
            ("out", app),
        ];
        rows.row("apps-snoc", &fields);
        let memberapps = gets(rows, &mut done, &[app]);
        for (name, value) in [
            ("shlv", lnil),
            ("tholes", tholes),
            ("memberapps", memberapps),
        ] {
            set(&mut hdra_mem, name, value);
        }
        forged(rows, &hdra_mem);
        (ty, th, head, app)
    } else {
        (typer, th, head, app)
    };
    let ctor_typer = if spec.short_shlv == Some("ctor") {
        rows.assume(Bus::NpLInst, &[ctor_ty, lnil, ctor_ty]);
        set(&mut hdra_ctor, "shlv", lnil);
        forged(rows, &hdra_ctor);
        ctor_ty
    } else {
        ctor_typer
    };
    // The member and its constructor.
    let mem = [
        ("t", 0),
        ("slot", member),
        ("nidx", 0),
        ("nctors", 1),
        ("type", ty),
        ("typer", typer),
        ("x", name),
        ("lnil", lnil),
        ("th", th),
        ("app", app),
        ("head", head),
    ];
    if k == 1 {
        rows.row("np-header-mem", &with(&[&key, &hdr, &hdra_mem, &mem]));
    }
    let ctor = [
        ("t", 0),
        ("j", 0),
        ("slot", mk),
        ("nf", 2),
        ("type", ctor_ty),
        ("typer", ctor_typer),
        ("mslot", member),
        ("mnidx", 0),
        ("mnctors", 1),
        ("mtype", ty),
        ("mtyper", typer),
    ];
    if k == 1 {
        rows.row("np-header-ctor", &with(&[&key, &hdr, &hdra_ctor, &ctor]));
    }
    // The recursors: `AnnotatedField.rec` and the auxiliary `RightIndex.rec`.
    let rec_types = recs_slots.map(|r| slot_of(rows, r).ty);
    let rhs = if spec.rhs_bvar.is_some() {
        rows.bvar(0)
    } else {
        sort0
    };
    let rhs_of = |r: u64| if spec.rhs_bvar == Some(r) { rhs } else { sort0 };
    let aux_ctor = if spec.aux_ctor_start { b.start } else { step };
    let aux_nf = if spec.aux_ctor_start || spec.aux_rule_nf_one {
        1
    } else {
        2
    };
    let rec0 = [
        ("r", 0),
        ("a1", 0),
        ("slot", recs_slots[0]),
        ("nidx", spec.rec_nidx.unwrap_or(0)),
        ("tgt", spec.tgt_orig.unwrap_or(0)),
        ("nrules", 1),
        ("type", rec_types[0]),
        ("cls", 0),
        ("gty", sort0),
        ("x", rec_names[0]),
        ("lnil", lnil),
        ("mslot", member),
        ("mtype", ty),
        ("mtyper", typer),
    ];
    if k == 1 {
        rows.row("np-header-rec-orig", &with(&[&key, &hdr, &hdra, &rec0]));
    }
    let rule0 = [
        ("r", 0),
        ("j", 0),
        ("ctor", mk),
        ("nf", spec.rule_nf.unwrap_or(2)),
        ("rhs", rhs_of(0)),
        ("gen", sort0),
        ("ctype", ctor_ty),
        ("ctyper", ctor_typer),
    ];
    if k == 1 {
        rows.row("np-header-rule-orig", &with(&[&key, &hdr, &rule0]));
    }
    let aux_tgt = spec.tgt_aux.unwrap_or(k);
    let rec1 = [
        ("r", k),
        ("a1", k),
        ("slot", recs_slots[1]),
        ("nidx", aux_nidx),
        ("tgt", aux_tgt),
        ("nrules", aux_rules),
        ("type", rec_types[1]),
        ("cls", 1),
        ("gty", sort0),
        ("x", rec_names[1]),
        ("lnil", lnil),
    ];
    if naux == 1 {
        rows.row("np-header-rec-aux", &with(&[&key, &hdr, &hdra, &rec1]));
    }
    if extra_rec {
        let rec2 = [
            ("r", k + 1),
            ("a1", k + aux_rules),
            ("slot", recs_slots[1]),
            ("nidx", 0),
            ("tgt", k),
            ("nrules", 0),
            ("type", rec_types[1]),
            ("cls", 1),
            ("gty", sort0),
            ("x", rec_names[1]),
            ("lnil", lnil),
        ];
        rows.row("np-header-rec-aux", &with(&[&key, &hdr, &hdra, &rec2]));
    }
    if aux_rules == 1 {
        let rule1 = [
            ("r", k),
            ("j", 0),
            ("ctor", aux_ctor),
            ("nf", aux_nf),
            ("rhs", rhs_of(1)),
            ("gen", sort0),
        ];
        rows.row("np-header-rule-aux", &with(&[&key, &hdr, &rule1]));
    }
    // C12 for `RightIndex.rec`: its major premise `RightIndex A` after 6 binders.
    let mut tail = rec_types[1];
    let mut tails = Vec::new();
    for _ in 0..6 {
        let ExprNode::Pi { body, .. } = rows.expr(tail).node else {
            panic!("RightIndex.rec has six leading binders")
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
    let ExprNode::App {
        function: dom_head,
        argument,
    } = rows.expr(dom).node
    else {
        panic!("the major's type is `RightIndex A`")
    };
    let ExprNode::Const { levels: us, .. } = rows.expr(dom_head).node else {
        panic!("the major's head is `RightIndex`")
    };
    let args = rows.exprs(&[argument]);
    rows.row("spine-head", &[("e", dom_head), ("as", nil)]);
    let fields = [
        ("e", dom),
        ("f", dom_head),
        ("a", argument),
        ("h", dom_head),
        ("as", nil),
        ("as_prime", args),
    ];
    rows.row("spine-app", &fields);
    // `RightIndex ∉ block`.
    if !spec.no_ind_member {
        rows.row("ind-member-nil", &[("block", nil), ("c", container)]);
        for n in 1..=names.len() {
            let (block_n, p) = (rows.exprs(&names[..n]), rows.exprs(&names[..n - 1]));
            let fields = [
                ("bit", 0),
                ("block", block_n),
                ("c", container),
                ("entry", name),
                ("inner", 0),
                ("p", p),
                ("t", member),
            ];
            rows.row("ind-member-snoc", &fields);
        }
    }
    let aux = [
        ("a", 0),
        ("slot", recs_slots[1]),
        ("nidx", aux_nidx),
        ("tgt", aux_tgt),
        ("nrules", aux_rules),
        ("type", rec_types[1]),
        ("cls", 1),
        ("gty", sort0),
        ("tail", tail),
        ("dom", dom),
        ("body", body),
        ("head", dom_head),
        ("us", us),
        ("args", args),
        ("m", container),
        ("gnp", 1),
        ("gnidx", 0),
        ("gnctors", 1),
        ("grec", spec.grec.unwrap_or(1)),
        ("premise_0_rank", rank_of(rows, container)),
    ];
    if naux == 1 {
        at_first(rows, "np-header-aux", first, &with(&[&hdr, &aux]))
            .fields
            .insert("block".into(), Field::Integer(block));
    }
    if aux_rules == 1 {
        let auxrule = [
            ("a", 0),
            ("j", 0),
            ("m", container),
            ("gnp", 1),
            ("gnctors", 1),
            ("ctor", aux_ctor),
            ("nf", aux_nf),
            ("rhs", rhs_of(1)),
            ("gen", sort0),
            ("premise_0_rank", rank_of(rows, aux_ctor)),
        ];
        at_first(rows, "np-header-auxrule", first, &with(&[&hdr, &auxrule]))
            .fields
            .insert("block".into(), Field::Integer(block));
    }
    // Slots: the motives of classes 0 and 1, the minors of `mk` and `step` (one IH).
    let slots: [(&str, u64, u64, u64, u64, u64); 4] = [
        // (rule, ind, ctor, cls, nihs, lvls)
        (
            "np-header-slot-motive",
            member,
            if spec.motive_ctor_mk { mk } else { member },
            spec.motive_cls.unwrap_or(0),
            0,
            lnil,
        ),
        ("np-header-slot-motive", container, container, 1, 0, lnil),
        (
            "np-header-slot-minor",
            if spec.minor_ind_member { member } else { mk },
            mk,
            0,
            0,
            if spec.minor_lvls { shlv } else { lnil },
        ),
        ("np-header-slot-minor", step, step, 1, 1, lnil),
    ];
    let one_ds = rows.exprs(&[sort0]);
    let mut sums = [0, 0];
    for (s, &(rule, ind, ctor, cls, nihs, lvls)) in slots.iter().enumerate() {
        let ds = if spec.minor_ds && s == 2 { one_ds } else { nil };
        let var = pvars_entries[1 + s];
        let ExprNode::Fvar { ty: vty, .. } = rows.expr(var).node else {
            unreachable!()
        };
        let ExprNode::Sort { level: vlv } = rows.expr(vty).node else {
            unreachable!()
        };
        let mut entry = vec![
            ("s", s as u64),
            ("a1", sums[0]),
            ("a2", sums[1]),
            ("ind", ind),
            ("lvls", lvls),
            ("ds", ds),
            ("cls", cls),
            ("ctor", ctor),
            ("v", var),
            ("vty", vty),
            ("vlv", vlv),
        ];
        if rule == "np-header-slot-minor" {
            entry.push(("nihs", nihs));
            sums[1] += 1;
        } else {
            sums[0] += 1;
        }
        rows.row(rule, &with(&[&key, &hdr, &gen, &entry]));
    }
    let ih = [("s", 3), ("l", 0), ("field", 1), ("cls", 1)];
    rows.row("np-header-ih", &with(&[&key, &ih]));
    // The classes: the member (`member = 1`) and the container (`member = 0`).
    let classes = [
        (member, spec.cls_member.unwrap_or(k), mk, ty),
        (container, 0, step, slot_of(rows, container).ty),
    ];
    for (c, &(ind, cls_member, ctor, formerty)) in classes.iter().enumerate() {
        let c = c as u64;
        let cls = [
            ("c", c),
            ("a1", c),
            ("ind", ind),
            ("lvls", lnil),
            ("ds", nil),
            ("npc", 1),
            ("nidx", 0),
            ("member", cls_member),
            ("nctors", 1),
            ("formerty", formerty),
        ];
        rows.row("np-header-cls", &with(&[&key, &hdr, &cls]));
        let clsctor = [("c", c), ("j", 0), ("slot", ctor), ("nf", 2)];
        rows.row("np-header-clsctor", &with(&[&key, &clsctor]));
        let gen_slot = if spec.genctor_step && c == 0 {
            step
        } else {
            ctor
        };
        let genctor = [
            ("c", c),
            ("j", 0),
            ("slot", gen_slot),
            ("nf", 2),
            ("tyd", sort0),
            ("tyn", sort0),
            ("s", 2 + c),
        ];
        rows.row("np-header-genctor", &with(&[&key, &genctor]));
        for i in 0..2 {
            let kind = [
                ("c", c),
                ("j", 0),
                ("i", i),
                ("code", 0),
                ("t", 0),
                ("tele", 0),
            ];
            rows.row("np-header-kind", &with(&[&key, &kind]));
        }
    }
    // The projection table of the member (structure-like: one constructor, no index).
    let tbl = [("t", 0), ("member", 0), ("ctor", mk), ("nfields", 2)];
    rows.row("np-header-tbl", &with(&[&key, &tbl]));
    for i in 0..2 {
        let body = [("t", 0), ("i", i), ("body", sort0)];
        rows.row("np-header-tblbody", &with(&[&key, &body]));
    }
    // An entry one past its table's count: its token is never provided.
    match spec.extra {
        Some("np-header-ih") => {
            let ih = [("s", 3), ("l", 1), ("field", 0), ("cls", 1)];
            rows.row("np-header-ih", &with(&[&key, &ih]));
        }
        Some("np-header-clsctor") => {
            let clsctor = [("c", 0), ("j", 1), ("slot", mk), ("nf", 0)];
            rows.row("np-header-clsctor", &with(&[&key, &clsctor]));
        }
        Some("np-header-kind") => {
            let kind = [
                ("c", 0),
                ("j", 0),
                ("i", 2),
                ("code", 0),
                ("t", 0),
                ("tele", 0),
            ];
            rows.row("np-header-kind", &with(&[&key, &kind]));
        }
        Some("np-header-tbl") => {
            let tbl = [("t", 1), ("member", 0), ("ctor", mk), ("nfields", 0)];
            rows.row("np-header-tbl", &with(&[&key, &tbl]));
        }
        Some("np-header-tblbody") => {
            let body = [("t", 0), ("i", 2), ("body", sort0)];
            rows.row("np-header-tblbody", &with(&[&key, &body]));
        }
        Some(other) => unreachable!("no extra entry for {other}"),
        None => (),
    }
    // A second entry at an index that already has one: a copy of the table's first row.
    if let Some(rule) = spec.duplicate {
        let copy = rows
            .certificate()
            .rules
            .iter()
            .find(|r| r.rule == rule)
            .unwrap()
            .clone();
        rows.certificate_mut().rules.push(copy);
    }
    (block, hdr.to_vec())
}

/// The honest header is accepted; the header with `fault` is refused by both checkers.
fn control(fault: Spec, reason: &str, expected: Expect, label: &str) {
    let m = Mutations::new();
    let mut b = block();
    header(&mut b, &Spec::default());
    b.rows.accept(&m);
    let mut b = block();
    header(&mut b, &fault);
    b.rows.reject(&m, reason, expected, label);
}

/// As [`control`], for a fault in the provide-once tokens.
fn token_control(fault: Spec, label: &str) {
    control(fault, "NpChain", Expect::Bus(Bus::NpChain), label);
}

/// A second entry at an existing index of `rule`'s table does not balance.
fn duplicate(rule: &'static str) {
    let fault = Spec {
        duplicate: Some(rule),
        ..Spec::default()
    };
    token_control(fault, rule);
}

fn seal(m: &Mutations) -> Expect {
    Expect::Air(air_of(m, "np-header-hdr"))
}

fn fault(f: impl FnOnce(&mut Spec)) -> Spec {
    let mut spec = Spec::default();
    f(&mut spec);
    spec
}

#[test]
fn hdr() {
    let m = Mutations::new();
    control(
        fault(|s| s.isprop = Some(1)),
        "isProp is not",
        seal(&m),
        "isProp",
    );
    control(
        fault(|s| s.idlv_shifted = true),
        "missing structural premise LevelParams",
        Expect::Bus(Bus::LevelParams),
        "idLv starting at 1",
    );
    control(
        fault(|s| s.elim_zero = true),
        "elim",
        seal(&m),
        "elim zero with L = 1",
    );
    control(
        fault(|s| s.block_twice = true),
        "|block| is not k",
        seal(&m),
        "two names, one member",
    );
    control(
        fault(|s| s.shape = Some("recprefix")),
        "recPrefix is not",
        seal(&m),
        "recPrefix one too large",
    );
    control(
        fault(|s| s.shape = Some("three-recs")),
        "nRecs is not k + nAux",
        seal(&m),
        "a recursor beyond k + nAux",
    );
    control(
        fault(|s| s.shape = Some("no-member")),
        "no original member or no auxiliary",
        Expect::Bus(Bus::Range12),
        "k = 0",
    );
    control(
        fault(|s| s.shape = Some("no-aux")),
        "no original member or no auxiliary",
        Expect::Bus(Bus::Range12),
        "nAux = 0",
    );
    for (bus, label) in [
        (Bus::ClNever, "ClNever"),
        (Bus::NpTake, "NpTake"),
        (Bus::NpAnchor, "NpAnchor"),
    ] {
        control(
            fault(|s| s.skip = Some(bus)),
            &format!("missing structural premise NestedPublic({label}"),
            Expect::Bus(bus),
            label,
        );
    }
    control(
        fault(|s| s.duplicate = Some("np-header-hdr")),
        "provided 2 times, read 1 times",
        Expect::Bus(Bus::NpChain),
        "a second header under one anchor",
    );
}

#[test]
fn close() {
    token_control(fault(|s| s.ntbls = Some(2)), "one table short of nTbls");
}

#[test]
fn mem() {
    let m = Mutations::new();
    control(
        fault(|s| s.member_typer_sort = true),
        "missing structural premise NestedPublic(NpLInst",
        Expect::Bus(Bus::NpLInst),
        "member typeR is not NpLInst(type, shLv)",
    );
    control(
        fault(|s| s.tholes_wrong = true),
        "target hole",
        seal(&m),
        "target hole of another annotation",
    );
    control(
        fault(|s| s.memberapps_wrong = true),
        "missing structural premise Apps",
        Expect::Bus(Bus::Apps),
        "member application of another argument",
    );
    duplicate("np-header-mem");
    // Rejected by `mem` itself: a header whose `shLv` is one level short of `nu` (B1's sibling).
    control(
        fault(|s| s.short_shlv = Some("mem")),
        "shLv does not cover the universes",
        seal(&m),
        "mem at a short shLv",
    );
}

#[test]
fn ctor() {
    control(
        fault(|s| s.ctor_typer_sort = true),
        "missing structural premise NestedPublic(NpLInst",
        Expect::Bus(Bus::NpLInst),
        "constructor typeR is not NpLInst(type, shLv)",
    );
    let m = Mutations::new();
    control(
        fault(|s| s.ctor_type_sort = true),
        "constructor slot",
        seal(&m),
        "constructor entry at another type",
    );
    control(
        fault(|s| s.q_plus = true),
        "constructor slot",
        seal(&m),
        "constructor not at the anchor's rank",
    );
    duplicate("np-header-ctor");
    // Rejected by `ctor` itself: a header whose `shLv` is one level short of `nu`.
    control(
        fault(|s| s.short_shlv = Some("ctor")),
        "shLv does not cover the universes",
        seal(&m),
        "ctor at a short shLv",
    );
}

#[test]
fn rec_orig() {
    let m = Mutations::new();
    control(
        fault(|s| s.tgt_orig = Some(1)),
        "original recursor target",
        seal(&m),
        "tgt 1",
    );
    control(
        fault(|s| s.rec_nidx = Some(1)),
        "missing structural premise NestedPublic(NpMem",
        Expect::Bus(Bus::NpMem),
        "original recursor with another index count",
    );
    duplicate("np-header-rec-orig");
}

#[test]
fn rec_aux() {
    let m = Mutations::new();
    control(
        fault(|s| s.tgt_aux = Some(0)),
        "auxiliary recursor target",
        seal(&m),
        "tgt 0",
    );
    duplicate("np-header-rec-aux");
}

#[test]
fn rule_orig() {
    let m = Mutations::new();
    control(
        fault(|s| s.rhs_bvar = Some(0)),
        "rule rhs is not Syntax",
        seal(&m),
        "open rhs",
    );
    control(
        fault(|s| s.rule_nf = Some(1)),
        "missing structural premise NestedPublic(NpCtorE",
        Expect::Bus(Bus::NpCtorE),
        "original rule with another field count",
    );
    duplicate("np-header-rule-orig");
}

#[test]
fn rule_aux() {
    let m = Mutations::new();
    control(
        fault(|s| s.rhs_bvar = Some(1)),
        "rule rhs is not Syntax",
        seal(&m),
        "open rhs",
    );
    duplicate("np-header-rule-aux");
}

#[test]
fn slot_motive() {
    let m = Mutations::new();
    control(
        fault(|s| s.motive_cls = Some(1)),
        "motive class ordinal",
        seal(&m),
        "class 1 first",
    );
    control(
        fault(|s| s.motive_ctor_mk = true),
        "motive slot ctor is not pinned",
        seal(&m),
        "motive with a constructor",
    );
    duplicate("np-header-slot-motive");
}

#[test]
fn slot_minor() {
    let m = Mutations::new();
    control(
        fault(|s| s.minor_var_type = true),
        "slot variable",
        seal(&m),
        "variable in Type",
    );
    control(
        fault(|s| s.minor_ind_member = true),
        "minor slot ind, lvls or ds is not pinned",
        seal(&m),
        "minor with a key",
    );
    control(
        fault(|s| s.minor_lvls = true),
        "minor slot ind, lvls or ds is not pinned",
        seal(&m),
        "minor with levels",
    );
    control(
        fault(|s| s.minor_ds = true),
        "minor slot ind, lvls or ds is not pinned",
        seal(&m),
        "minor with arguments",
    );
    duplicate("np-header-slot-minor");
}

#[test]
fn ih() {
    token_control(fault(|s| s.extra = Some("np-header-ih")), "IH beyond nIhs");
    duplicate("np-header-ih");
}

#[test]
fn cls() {
    control(
        fault(|s| s.cls_member = Some(2)),
        "class member",
        Expect::Bus(Bus::Range12),
        "member beyond k",
    );
    duplicate("np-header-cls");
}

#[test]
fn clsctor() {
    token_control(
        fault(|s| s.extra = Some("np-header-clsctor")),
        "beyond nCtors",
    );
    duplicate("np-header-clsctor");
}

#[test]
fn genctor() {
    control(
        fault(|s| s.genctor_step = true),
        "missing structural premise NestedPublic(NpClsCtor",
        Expect::Bus(Bus::NpClsCtor),
        "generated constructor of another slot",
    );
    duplicate("np-header-genctor");
}

#[test]
fn kind() {
    token_control(
        fault(|s| s.extra = Some("np-header-kind")),
        "kind beyond nF",
    );
    duplicate("np-header-kind");
}

#[test]
fn tbl() {
    token_control(
        fault(|s| s.extra = Some("np-header-tbl")),
        "table beyond nTbls",
    );
    duplicate("np-header-tbl");
}

#[test]
fn tblbody() {
    token_control(
        fault(|s| s.extra = Some("np-header-tblbody")),
        "body beyond nFields",
    );
    duplicate("np-header-tblbody");
}

#[test]
fn aux() {
    let m = Mutations::new();
    control(
        fault(|s| s.grec = Some(0)),
        "missing ranked premise 0",
        Expect::Bus(Bus::IndData),
        "container data with another recursive flag",
    );
    control(
        fault(|s| s.first_at_container = true),
        "the container is not before first",
        Expect::Bus(Bus::Range12),
        "container admitted at first",
    );
    control(
        fault(|s| s.no_ind_member = true),
        "missing structural premise Member",
        Expect::Bus(Bus::IndMember),
        "container membership not derived",
    );
    control(
        fault(|s| s.aux_nidx = Some(0)),
        "missing structural premise PiTail",
        Expect::Bus(Bus::PiTail),
        "major premise one binder early",
    );
    control(
        fault(|s| s.aux_no_rules = true),
        "rule count is not |m.ctors|",
        Expect::Air(air_of(&m, "np-header-aux")),
        "no rule for a one-constructor container",
    );
    duplicate("np-header-aux");
}

#[test]
fn auxrule() {
    control(
        fault(|s| s.aux_ctor_start = true),
        "missing structural premise CtorOf",
        Expect::Bus(Bus::CtorOf),
        "auxiliary rule of another inductive's constructor",
    );
    control(
        fault(|s| s.aux_rule_nf_one = true),
        "missing ranked premise 0",
        Expect::Bus(Bus::CtorData),
        "auxiliary rule with another field count",
    );
    duplicate("np-header-auxrule");
}
