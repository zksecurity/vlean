//! The `view` rows (`docs/nested-public/view.json`, `docs/nested-public/contract.md` §1.7). Each
//! entry is provided at the lowest view level that resolves it (sources 0, formers 1, constructors
//! 2, generated recursors 3); a reader at `view(b)` reads any `lvl ≤ view(b)`. Source entries are
//! read off the context before the block (ranked facts of the imports below `first`) and the
//! authenticated source groups (`BlockType`, `NpAll`, `NpCtorList`); block entries are read off the
//! header's tables. Entries hold raw positional terms (`docs/nested-public/contract.md` §0 "View
//! representation").

use vlean_cert::Field;
use vlean_conleche::env::{ConstantInfo, ConstantVal};
use vlean_conleche::expr::Expr;
use vlean_conleche::layout::{shape, SourceEntry};
use vlean_conleche::level::Level;
use vlean_conleche::{len, Name};

use super::cx::Cx;
use super::sink::Id;
use super::{catalog, header, shift};

/// Whether this module emits the family's rows (rather than stating its facts).
pub const EMITS: bool = true;

/// The family's roots among the certificate's judgments.
pub fn roots(_: &mut Cx) {}

type Fields = Vec<(&'static str, u64)>;

/// `NpViewAny(K, lvl, c, arity, type)` for the entry of `c`: its level and its record.
pub fn any(cx: &mut Cx, c: Name) -> (u64, ConstantInfo) {
    let (lvl, ci) = cx.entry(c);
    match lvl {
        0 => source(cx, c),
        1 => {
            let (t, mem) = mem_e(cx, c);
            let hdr = hdr(cx);
            cx.keyed(
                "np-view-blk-former",
                &[hdr.as_slice(), &[("t", t)], &mem].concat(),
            );
        }
        2 => {
            let ctor = ctor_e(cx, c);
            let hdr = hdr(cx);
            cx.keyed("np-view-blk-ctor", &[hdr, ctor].concat());
        }
        _ => {
            let rec = rec_e(cx, c);
            let hdr = hdr(cx);
            cx.keyed("np-view-gen-rec", &[hdr, rec].concat());
        }
    }
    (lvl, ci)
}

/// `NpViewDefn(K, lvl, c, arity, type, value)` for the definition `c`: its level, its constant
/// and its value (over the constant's universe names). Definitions are source entries.
pub fn defn(cx: &mut Cx, c: Name) -> (u64, ConstantVal, Expr) {
    let (lvl, ci) = cx.entry(c);
    let ConstantInfo::DefnInfo(cv, value, _) = ci else {
        panic!("the constant {c} is not a definition in its view");
    };
    assert_eq!(lvl, 0, "a definition outside the source view");
    source(cx, c);
    (lvl, cv, value)
}

/// `NpStage(K, s, c, fam)`: `c` is a family (`fam = 1`) or a stuck constant (`fam = 0`) at stage
/// `s`: a block former (`stage-blk`) or a slot of the context before the block
/// (`stage-src-family`, `stage-src-stuck`).
pub fn stage(cx: &mut Cx, s: u64, c: Name, fam: u64) {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    if sh.member_names().contains(&c) {
        assert_eq!(fam, 1, "a block former is a family");
        let (t, mem) = mem_e(cx, c);
        cx.keyed(
            "np-view-stage-blk",
            &[&[("s", s), ("t", t)], &mem[..]].concat(),
        );
        return;
    }
    let (lvl, ci) = cx.entry(c);
    assert_eq!(lvl, 0, "a stage head outside the source view");
    let cv = ci.to_constant_val().clone();
    let slot = cx.slot(c);
    let fields = [
        ("s", s),
        ("c", slot),
        ("u", len(cv.level_params.len())),
        ("t", cx.entry_type(&ci)),
        ("premise_0_rank", cx.rank(slot)),
    ];
    let rule = if fam == 1 {
        "np-view-stage-src-family"
    } else {
        "np-view-stage-src-stuck"
    };
    at_first(cx, rule, &fields);
}

/// `NpLit(K, str, slot)`: literal support for nat (`str = 0`) or string (`str = 1`) at `slot`, the
/// literal's type: `np-view-lit-nat`/`-str` (`NestedPublicInference.lean:52–61`), whose premises
/// are the declared types of the type and of the support constants of `NatSlots`/`StringSlots`
/// (`fv/Spec/Rules/Strings.lean`), found in the context before the block by their pins.
pub fn lit(cx: &mut Cx, str_: u64, c: Name) {
    use vlean_conleche::context::StringPin;
    if !cx.first("NpLit", &[str_, c]) {
        return;
    }
    let src = &cx.x.before.env;
    let pinned = |p: &dyn Fn(Name) -> bool, arity: u64| -> Name {
        src.const_type
            .iter()
            .find(|(n, a, ..)| *a == arity && p(*n))
            .map(|(n, ..)| *n)
            .expect("a pinned literal support constant in the context before the block")
    };
    let zero = pinned(&|n| src.nat_ctor_address.at(n) == Some(false), 0);
    let succ = pinned(&|n| src.nat_ctor_address.at(n) == Some(true), 0);
    let mut d = super::digest::Digests::default();
    let mut slot_ty = |cx: &mut Cx, n: Name| {
        let id = cx.slot(n);
        (id, d.slot(cx.sink(), id).ty)
    };
    let (ci, ti) = slot_ty(cx, c);
    let (zi, tz) = slot_ty(cx, zero);
    let (si, ts) = slot_ty(cx, succ);
    let mut fields = vec![
        ("c", ci),
        ("t", ti),
        ("nat_zero", zi),
        ("t_zero", tz),
        ("nat_succ", si),
        ("t_succ", ts),
    ];
    let mut ranks = vec![ci, zi, si];
    let rule = if str_ == 1 {
        for (name, pin, arity) in [
            ("string_of_list", StringPin::OfList, 0),
            ("list_nil", StringPin::ListNil, 1),
            ("list_cons", StringPin::ListCons, 1),
            ("char_of_nat", StringPin::CharOfNat, 0),
        ] {
            let n = pinned(&|n| src.string_address.at(n) == Some(pin), arity);
            let id = cx.slot(n);
            fields.push((name, id));
            ranks.push(id);
        }
        "np-view-lit-str"
    } else {
        "np-view-lit-nat"
    };
    let premises: Vec<(String, u64)> = ranks
        .iter()
        .enumerate()
        .map(|(i, &id)| (format!("premise_{i}_rank"), cx.rank(id)))
        .collect();
    let mut all: Vec<(&str, u64)> = fields;
    all.extend(premises.iter().map(|(k, v)| (k.as_str(), *v)));
    at_first(cx, rule, &all);
}

/// The key and the `NpHdr` fields of a row that reads the header.
fn hdr(cx: &mut Cx) -> Fields {
    let h = header::hdr(cx);
    header::HDR.iter().copied().zip(h).collect()
}

/// Add an R@first row: ranked at `first`, its key first.
fn at_first(cx: &mut Cx, rule: &str, fields: &[(&str, u64)]) {
    let first = cx.key[1];
    let mut all = vec![("block", cx.key[0]), ("first", first)];
    all.extend_from_slice(fields);
    cx.ranked(rule, first, &all);
}

/// Member `t` of the block whose former is `c`, and its `NpMem` fields (`slot`, `nidx`, `nctors`,
/// `type`, `typer`).
fn mem_e(cx: &mut Cx, c: Name) -> (u64, Fields) {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    let t = sh.member_names().iter().position(|&n| n == c).unwrap();
    let m = &sh.members[t];
    let (ty, typer) = shifted(cx, &m.cv_t);
    let fields = vec![
        ("slot", cx.slot(c)),
        ("nidx", m.n_idx),
        ("nctors", len(m.ctors.len())),
        ("type", ty),
        ("typer", typer),
    ];
    (t as u64, fields)
}

/// The `NpCtorE` fields of the block constructor `c`.
fn ctor_e(cx: &mut Cx, c: Name) -> Fields {
    let sh = shape(&cx.x.p, &cx.x.w.sort);
    for (t, m) in sh.members.iter().enumerate() {
        if let Some(j) = m.ctors.iter().position(|(cv, _)| cv.name == c) {
            let (cv, nf) = &m.ctors[j];
            let (ty, typer) = shifted(cx, cv);
            return vec![
                ("t", t as u64),
                ("j", j as u64),
                ("slot", cx.slot(c)),
                ("nf", *nf),
                ("type", ty),
                ("typer", typer),
            ];
        }
    }
    panic!("{c} is not a block constructor")
}

/// The `NpRecE` fields of the recursor `c`, with its generated type `gty`.
fn rec_e(cx: &mut Cx, c: Name) -> Fields {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let r = sh.recs.iter().position(|r| r.cv_r.name == c).unwrap();
    let rec = &sh.recs[r];
    let ty = cx.e_in(&rec.cv_r.ty, &rec.cv_r.level_params);
    vec![
        ("r", r as u64),
        ("slot", cx.slot(c)),
        ("nidx", x.p.recursors()[r].num_indices),
        ("tgt", rec.tgt),
        ("nrules", len(rec.rules.len())),
        ("type", ty),
        ("cls", x.w.read.rec_cls[r]),
        ("gty", cx.e(&x.w.gtys[r])),
    ]
}

/// A block entry's stored type (raw over `formals nu`) and its shift `NpLInst(type, shLv)`.
fn shifted(cx: &mut Cx, cv: &ConstantVal) -> (Id, Id) {
    let ty = cx.e_in(&cv.ty, &cv.level_params);
    let us: Vec<Level> = cv.level_params.iter().map(|&p| Level::Param(p)).collect();
    let out = shift::linst(cx, &cv.level_params, &cv.ty, &us);
    (ty, cx.e(&out))
}

/// The source entry of `c` (`NestedSources.lean:66–81`), by its kind, with the rows of the
/// authenticated groups it reads.
fn source(cx: &mut Cx, c: Name) {
    let x = cx.x;
    let entry = x
        .src
        .entries
        .iter()
        .find(|e| e.index() == c)
        .unwrap_or_else(|| panic!("{c} has no source entry"));
    let slot = cx.slot(c);
    let rank = cx.rank(slot);
    match entry {
        // `| .typeOnly _ _ _ => True`
        SourceEntry::TypeOnly(_, arity, ty) => {
            let t = cx.raw(ty);
            at_first(
                cx,
                "np-view-src-thm",
                &[
                    ("c", slot),
                    ("u", *arity),
                    ("t", t),
                    ("premise_0_rank", rank),
                ],
            );
        }
        // `| .former g m => g ∈ groups ∧ m ∈ g.members ∧ before.2.indData …`
        SourceEntry::Former(g, m) => {
            let i = g.members.iter().position(|n| n.former.index == c).unwrap() as u64;
            let block = cx.source_block(c);
            let all = all(cx, c, g);
            let ctors: Vec<Name> = m.ctors.iter().map(|k| k.index).collect();
            let ctors = ctor_list(cx, c, i, &ctors);
            let t = cx.raw(&m.former.ty);
            let fields = [
                ("c", slot),
                ("u", g.num_universes),
                ("t", t),
                ("np", g.num_params),
                ("nidx", m.num_indices),
                ("nctors", len(m.ctors.len())),
                ("rec", u64::from(g.recursive)),
                ("count", len(g.members.len())),
                ("i", i),
                ("all", all),
                ("ctors", ctors),
                ("premise_0_rank", rank),
                ("premise_1_rank", rank),
            ];
            let first = cx.key[1];
            let fields = [&[("block", cx.key[0]), ("first", first)], &fields[..]].concat();
            cx.row_with(
                "np-view-src-ind",
                &fields,
                &[("root", Field::Digest(block.address))],
                Some(first),
            );
        }
        // `| .ctor g m c j nf => g ∈ groups ∧ m ∈ g.members ∧ m.ctors[j]? = some c ∧ …`
        SourceEntry::Ctor(g, m, k, j, nf) => {
            let ind = m.former.index;
            let i = g
                .members
                .iter()
                .position(|n| n.former.index == ind)
                .unwrap() as u64;
            let block = cx.source_block(ind);
            block_type(
                cx,
                g.num_universes,
                g.num_params,
                len(g.members.len()),
                i,
                ind,
            );
            catalog::ctor_of(cx, k.index, ind, i, *j);
            let (t, ind_slot) = (cx.raw(&k.ty), cx.slot(ind));
            let fields = [
                ("block", cx.key[0]),
                ("first", cx.key[1]),
                ("k", slot),
                ("u", g.num_universes),
                ("t", t),
                ("ind", ind_slot),
                ("j", *j),
                ("np", g.num_params),
                ("nf", *nf),
                ("count", len(g.members.len())),
                ("i", i),
                ("premise_0_rank", rank),
                ("premise_1_rank", rank),
            ];
            let first = cx.key[1];
            cx.row_with(
                "np-view-src-ctor",
                &fields,
                &[("root", Field::Digest(block.address))],
                Some(first),
            );
        }
        // `| .alias i target _ => … constType i 0 e.type q ∧ constValue i (.const target []) q`
        SourceEntry::Alias(_, target, s) => {
            let si = cx.raw_l(s);
            let t = cx.sort(si);
            let (target, lnil) = (cx.slot(*target), cx.la(&[]));
            let v = cx.cnst(target, lnil);
            at_first(
                cx,
                "np-view-src-alias",
                &[
                    ("c", slot),
                    ("s", si),
                    ("t", t),
                    ("target", target),
                    ("lnil", lnil),
                    ("v", v),
                    ("premise_0_rank", rank),
                    ("premise_1_rank", rank),
                ],
            );
        }
        // `| .definition i arity type body => Syntax arity body ∧ … constValue i body q`
        SourceEntry::Definition(_, arity, ty, body) => {
            let (t, v) = (cx.raw(ty), cx.raw(body));
            at_first(
                cx,
                "np-view-src-defn",
                &[
                    ("c", slot),
                    ("u", *arity),
                    ("t", t),
                    ("v", v),
                    ("premise_0_rank", rank),
                    ("premise_1_rank", rank),
                ],
            );
        }
    }
}

/// `BlockType(root, u, np, count, i, c)` for member `i` of the source block of `c`: its
/// `block-spec-prefix` row and the `np-view-blocktype` row.
fn block_type(cx: &mut Cx, u: u64, np: u64, count: u64, i: u64, c: Name) {
    let block = cx.source_block(c);
    catalog::block_spec_prefix(cx, c);
    let slot = cx.slot(c);
    cx.row_with(
        "np-view-blocktype",
        &[
            ("c", slot),
            ("u", u),
            ("params", np),
            ("count", count),
            ("i", i),
        ],
        &[
            ("root", Field::Digest(block.address)),
            ("interfaces", Field::Digest(block.interfaces)),
        ],
        None,
    );
}

/// `NpAll(root, count, first, count, all)` over the members of the source group `g` of `c`
/// (`NestedSources.lean:60`): `all-nil`, then one `all-step` per member. Returns `all`.
fn all(cx: &mut Cx, c: Name, g: &vlean_conleche::block::SourceGroup) -> Id {
    let root = Field::Digest(cx.source_block(c).address);
    let (first, count, lnil) = (cx.key[1], len(g.members.len()), cx.la(&[]));
    let nil = cx.ea(&[]);
    cx.row_with(
        "np-view-all-nil",
        &[("count", count), ("first", first), ("all", nil)],
        &[("root", root.clone())],
        None,
    );
    let mut names = vec![];
    for (j, m) in g.members.iter().enumerate() {
        let ind = m.former.index;
        block_type(cx, g.num_universes, g.num_params, count, j as u64, ind);
        let slot = cx.slot(ind);
        let x = cx.cnst(slot, lnil);
        let p = cx.ea(&names);
        names.push(x);
        let a = cx.ea(&names);
        cx.row_with(
            "np-view-all-step",
            &[
                ("count", count),
                ("first", first),
                ("j", j as u64),
                ("u", g.num_universes),
                ("np", g.num_params),
                ("p", p),
                ("c", slot),
                ("lnil", lnil),
                ("x", x),
                ("all", a),
            ],
            &[("root", root.clone())],
            None,
        );
    }
    cx.ea(&names)
}

/// `NpCtorList(c, n, cs)` over the constructors `ks` of `c`, member `i` of its source block
/// (`NestedSources.lean:62`): `ctorlist-nil`, then one `ctorlist-step` per constructor. Returns
/// `cs`.
fn ctor_list(cx: &mut Cx, c: Name, i: u64, ks: &[Name]) -> Id {
    let (ind, lnil, nil) = (cx.slot(c), cx.la(&[]), cx.ea(&[]));
    cx.row("np-view-ctorlist-nil", &[("c", ind), ("cs", nil)]);
    let mut names = vec![];
    for (j, &k) in ks.iter().enumerate() {
        catalog::ctor_of(cx, k, c, i, j as u64);
        let slot = cx.slot(k);
        let x = cx.cnst(slot, lnil);
        let p = cx.ea(&names);
        names.push(x);
        let cs = cx.ea(&names);
        cx.row(
            "np-view-ctorlist-step",
            &[
                ("c", ind),
                ("j", j as u64),
                ("p", p),
                ("k", slot),
                ("lnil", lnil),
                ("x", x),
                ("cs", cs),
            ],
        );
    }
    cx.ea(&names)
}

// The view's facts as their readers see them.

/// The fields of an `NpViewInd` fact after `K, lvl, c`, with the entry's record.
pub struct ViewInd {
    pub arity: u64,
    pub ty: Id,
    pub nparams: u64,
    pub n_idx: u64,
    pub all: Id,
    pub ctors: Id,
    pub cv: ConstantVal,
}

/// `NpViewInd(K, 0, c, arity, type, nparams, nIdx, all, ctors)` for the source inductive `c`
/// (`np-view-src-ind`), `type` raw and `all`, `ctors` as `const(·, [])` arrays.
pub fn ind(cx: &mut Cx, c: Name) -> ViewInd {
    let (lvl, ci) = any(cx, c);
    assert_eq!(lvl, 0, "NpViewInd of {c} outside the source view");
    let ConstantInfo::IndInfo(cv, caps) = ci else {
        panic!("the constant {c} is no inductive in the source view");
    };
    let names = |cx: &mut Cx, ns: &[Name]| {
        let nil = cx.la(&[]);
        let ids: Vec<Id> = ns
            .iter()
            .map(|n| {
                let slot = cx.slot(*n);
                cx.cnst(slot, nil)
            })
            .collect();
        cx.ea(&ids)
    };
    ViewInd {
        arity: len(cv.level_params.len()),
        ty: cx.e_in(&cv.ty, &cv.level_params),
        nparams: caps.nparams,
        n_idx: caps.n_idx,
        all: names(cx, &caps.all),
        ctors: names(cx, &caps.ctors),
        cv,
    }
}

/// `NpFCtor(K, k, arity, type, np, nf)`: `F k = ctorInfo cvj np nf _` in the pushDelta view (a
/// source constructor, `np-view-src-ctor`, or a block constructor, `np-view-blk-ctor`). Returns
/// `cvj` and `np`.
pub fn fctor(cx: &mut Cx, k: Name) -> (ConstantVal, u64) {
    let x = cx.x;
    let sh = shape(&x.p, &x.w.sort);
    let env = x.src.environment();
    let pushed = vlean_conleche::install::push_delta(
        &env,
        &vlean_conleche::install::block_constants(&sh),
        &x.w.tables,
    );
    let Some(ConstantInfo::CtorInfo(cv, np, _, _)) = pushed.find(k) else {
        panic!("{k} is no constructor of the pushDelta view");
    };
    any(cx, k);
    (cv, np)
}

/// `NpViewNot(K, c, tag)`: `c` has no source record of kind `tag` (0 former, 2 constructor,
/// 3 alias or definition, `NestedSources.lean:66–81`), by the kind of its slot (`not-ind`,
/// `not-ctor`, `not-defn-kind`) or, failing that, by its admission at or after `first`
/// (`not-late`). The `natOpClass` and eliminator arms (`not-defn-natop`, `not-defn-elim`) read
/// `NatOp` facts the emission context does not have; no repository input reaches them.
pub fn not(cx: &mut Cx, c: Name, tag: u64) {
    use vlean_cert::SlotKind;
    let slot = cx.slot(c);
    let kind = cx.kind(slot);
    let rule = match tag {
        0 if kind != SlotKind::Inductive => Some("np-view-not-ind"),
        2 if kind != SlotKind::Constructor => Some("np-view-not-ctor"),
        3 if kind != SlotKind::Definition => Some("np-view-not-defn-kind"),
        _ => None,
    };
    if let Some(rule) = rule {
        at_first(cx, rule, &[("c", slot)]);
    } else {
        assert!(
            cx.rank(slot) >= cx.key[1],
            "{c} (kind {kind:?}) has no NpViewNot row for tag {tag}"
        );
        at_first(cx, "np-view-not-late", &[("c", slot), ("tag", tag)]);
    }
}

/// `NpAnnRole(K, c, arity)`: `Reserved.annotations c = some arity` for a slot of the context
/// before the block whose address is the pinned address of a binder annotation of that arity
/// (`annrole-two`: `optParam`, `autoParam`; `annrole-one`: `outParam`, `semiOutParam`).
pub fn ann_role(cx: &mut Cx, c: Name, arity: u64) {
    let slot = cx.slot(c);
    let rule = match arity {
        2 => "np-view-annrole-two",
        1 => "np-view-annrole-one",
        _ => panic!("no binder annotation of arity {arity}"),
    };
    at_first(cx, rule, &[("c", slot)]);
}
