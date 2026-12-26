//! Controls of the `view` rules (`docs/nested-public/view.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, over the mutual block
//! `LeftTree`/`RightTree` of `InductiveAdmission.lean`.

use vlean_circuit::air::Bus;
use vlean_hash as hash;

use super::harness::{air_of, Rows};
use super::np_header::{block, header, shift, Block, Spec};
use super::*;

/// The rules of `docs/nested-public/view.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-view-ctorlist-nil",
    "np-view-ctorlist-step",
    "np-view-blocktype",
    "np-view-all-nil",
    "np-view-all-step",
    "np-view-src-thm",
    "np-view-src-ind",
    "np-view-src-ctor",
    "np-view-src-alias",
    "np-view-src-defn",
    "np-view-not-ind",
    "np-view-not-ctor",
    "np-view-not-defn-kind",
    "np-view-not-defn-natop",
    "np-view-not-defn-elim",
    "np-view-not-late",
    "np-view-annrole-two",
    "np-view-annrole-one",
    "np-view-lit-nat",
    "np-view-lit-str",
    "np-view-blk-former",
    "np-view-blk-ctor",
    "np-view-gen-rec",
    "np-view-stage-src-family",
    "np-view-stage-src-stuck",
    "np-view-stage-blk",
];

/// An emitted certificate with an admitted two-member block, as hand-row material.
pub(super) struct Tree {
    pub rows: Rows,
    /// The member slots `LeftTree`, `RightTree`.
    pub members: [u64; 2],
    /// Constructor slots per member, in constructor order.
    pub ctors: [Vec<u64>; 2],
    /// The block's structural root (the `BlockSpecPrefix` state over all member specs).
    pub root: [u32; 8],
    pub interfaces: [u32; 8],
    pub u: u64,
    pub np: u64,
    /// The member specifications, in order (the `block-spec-prefix` row's `specs`).
    pub specs: Vec<[u32; 8]>,
    /// One more than every admission rank of the certificate: a `first` after the block.
    pub first: u64,
}

pub(super) fn tree() -> Tree {
    let names = ["LeftTree", "RightTree"];
    let (cert, importer) = emit_with_importer(
        INDUCTIVES,
        &[names[0], names[1], "eliminateEmpty", "SmallChoice"],
    );
    let slot = |name: &str| nested::slot_named(&cert, name) as u64;
    let members = names.map(slot);
    let ctors = [
        vec![slot("LeftTree.leaf"), slot("LeftTree.branch")],
        vec![slot("RightTree.branch")],
    ];
    let decl = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "LeftTree")
        .unwrap();
    let block = &importer.blocks[decl.block.unwrap() as usize];
    let (u, np) = (block.universes, block.params);
    let specs: Vec<[u32; 8]> = block.member_specs.iter().map(hash::to_u32s).collect();
    let (root, interfaces) = (block.address, block.interfaces);
    let first = after(&cert);
    let mut tree = Tree {
        rows: Rows::from_certificate(cert),
        members,
        ctors,
        root: hash::to_u32s(&root),
        interfaces: hash::to_u32s(&interfaces),
        u,
        np,
        specs,
        first,
    };
    // `CtorOf(k, c, j)` for every constructor, from the certificate or added here.
    let blocks = [
        (members.to_vec(), tree.ctors.to_vec(), root, interfaces),
        choice(&importer, &tree.rows),
    ];
    for (members, ctors, root, interfaces) in blocks {
        let bound = hash::to_u32s(&hash::inductive::bind_block(root, interfaces));
        for (i, c) in members.iter().enumerate() {
            for (j, &k) in ctors[i].iter().enumerate() {
                let has = tree.rows.certificate().rules.iter().any(|r| {
                    r.rule == "ctor-parent"
                        && field(r, "k") == k
                        && field(r, "c") == *c
                        && field(r, "j") == j as u64
                });
                if !has {
                    let fields = [("c", *c), ("k", k), ("i", i as u64), ("j", j as u64)];
                    let row = tree.rows.row("ctor-parent", &fields);
                    row.fields.insert("root".into(), Field::Digest(bound));
                }
            }
        }
    }
    tree
}

impl Tree {
    fn bound(&self) -> [u32; 8] {
        hash::to_u32s(&hash::inductive::bind_block(
            hash::from_u32s(self.root),
            hash::from_u32s(self.interfaces),
        ))
    }

    /// The `block-spec-prefix` row of the block: `BlockSpecPrefix(u, np, 2, i, ·)` for `i ≤ 2`,
    /// ending at `root`.
    pub(super) fn spec_prefix(&mut self) {
        let fields = [("u", self.u), ("params", self.np), ("count", 2)]
            .into_iter()
            .map(|(key, value)| (key.to_string(), Field::Integer(value)))
            .chain([("specs".to_string(), Field::Digests(self.specs.clone()))])
            .collect();
        self.rows
            .certificate_mut()
            .rules
            .push(vlean_cert::RuleInstance {
                rule: "block-spec-prefix".into(),
                fields,
                rank: None,
            });
    }

    /// Add the `np-view-blocktype` row of member `i` with `count` and the block's digests.
    pub(super) fn block_type(&mut self, c: u64, i: u64, count: u64) {
        let fields = [
            ("c", c),
            ("u", self.u),
            ("params", self.np),
            ("count", count),
            ("i", i),
        ];
        let (root, interfaces) = (self.root, self.interfaces);
        let row = self.rows.row("np-view-blocktype", &fields);
        row.fields.insert("root".into(), Field::Digest(root));
        row.fields
            .insert("interfaces".into(), Field::Digest(interfaces));
    }

    /// Add the rows deriving `NpAll(root, 2, first, n, all)` over the member slots `order`;
    /// return `all`.
    pub(super) fn all(&mut self, first: u64, order: &[u64]) -> u64 {
        let root = Field::Digest(self.bound());
        let rows = &mut self.rows;
        let lnil = rows.levels(&[]);
        let mut all = rows.exprs(&[]);
        let fields = [("count", 2), ("first", first), ("all", all)];
        let row = rows.row("np-view-all-nil", &fields);
        row.fields.insert("root".into(), root.clone());
        let mut names = Vec::new();
        for (j, &c) in order.iter().enumerate() {
            let x = rows.cnst(c, lnil);
            names.push(x);
            let p = all;
            all = rows.exprs(&names);
            let fields = [
                ("count", 2),
                ("first", first),
                ("j", j as u64),
                ("u", self.u),
                ("np", self.np),
                ("p", p),
                ("c", c),
                ("lnil", lnil),
                ("x", x),
                ("all", all),
            ];
            let row = rows.row("np-view-all-step", &fields);
            row.fields.insert("root".into(), root.clone());
        }
        all
    }

    /// The prefix assumption, both `np-view-blocktype` rows and `NpAll(root, 2, first, 2, all)`.
    pub(super) fn block(&mut self) -> u64 {
        self.spec_prefix();
        let members = self.members;
        for (i, c) in members.into_iter().enumerate() {
            self.block_type(c, i as u64, 2);
        }
        self.all(self.first, &members)
    }
}

/// One more than every admission rank of `cert`.
pub(super) fn after(cert: &Certificate) -> u64 {
    1 + cert
        .slots
        .rows
        .iter()
        .filter_map(|row| row.node.role.admission_rank())
        .max()
        .unwrap()
}

/// The slot record of `c`.
pub(super) fn slot_of(rows: &Rows, c: u64) -> vlean_cert::Slot {
    rows.certificate().slots.rows[c as usize].node.clone()
}

/// The rank of the ranked facts of slot `c` (its admission rank; imports have rank 0).
pub(super) fn rank_of(rows: &Rows, c: u64) -> u64 {
    slot_of(rows, c).role.admission_rank().unwrap_or(0)
}

/// Add an R@first row of `rule` at `first` with the key's `block` (an empty array).
pub(super) fn at_first<'a>(
    rows: &'a mut Rows,
    rule: &str,
    first: u64,
    fields: &[(&str, u64)],
) -> &'a mut vlean_cert::RuleInstance {
    let block = rows.exprs(&[]);
    let fields = [&[("block", block), ("first", first)], fields].concat();
    rows.ranked(rule, first, &fields)
}

/// The `np-view-src-thm` fields of slot `c`.
fn thm_fields(rows: &Rows, c: u64) -> Vec<(&'static str, u64)> {
    let record = slot_of(rows, c);
    vec![
        ("c", c),
        ("u", record.u),
        ("t", record.ty),
        ("premise_0_rank", rank_of(rows, c)),
    ]
}

/// The `np-view-src-defn` fields of definition `c`.
fn defn_fields(rows: &Rows, c: u64) -> Vec<(&'static str, u64)> {
    let record = slot_of(rows, c);
    let q = rank_of(rows, c);
    vec![
        ("c", c),
        ("u", record.u),
        ("t", record.ty),
        ("v", record.value.unwrap()),
        ("premise_0_rank", q),
        ("premise_1_rank", q),
    ]
}

impl Tree {
    /// The `np-view-src-ind` row of member `i` (`nctors` constructors, recursive block) over the
    /// rows of [`Tree::block`] and the constructor list.
    pub(super) fn src_ind(&mut self, i: usize, all: u64, nctors: u64) {
        let c = self.members[i];
        let ks = self.ctors[i][..nctors as usize].to_vec();
        let ctors = ctor_list(&mut self.rows, c, &ks);
        let mut fields = thm_fields(&self.rows, c);
        let q = rank_of(&self.rows, c);
        fields.extend([
            ("np", self.np),
            ("nidx", 0),
            ("nctors", nctors),
            ("rec", 1),
            ("count", 2),
            ("i", i as u64),
            ("all", all),
            ("ctors", ctors),
            ("premise_1_rank", q),
        ]);
        let (first, root) = (self.first, self.bound());
        let row = at_first(&mut self.rows, "np-view-src-ind", first, &fields);
        row.fields.insert("root".into(), Field::Digest(root));
    }

    /// The `np-view-src-ctor` row of constructor `j` of member `i` with `nf` fields, claimed at
    /// position `claimed`.
    pub(super) fn src_ctor(&mut self, i: usize, j: usize, claimed: u64, nf: u64) {
        let k = self.ctors[i][j];
        let mut fields = thm_fields(&self.rows, k);
        fields[0] = ("k", k);
        let q = rank_of(&self.rows, k);
        fields.extend([
            ("ind", self.members[i]),
            ("j", claimed),
            ("np", self.np),
            ("nf", nf),
            ("count", 2),
            ("i", i as u64),
            ("premise_1_rank", q),
        ]);
        let (first, root) = (self.first, self.bound());
        let row = at_first(&mut self.rows, "np-view-src-ctor", first, &fields);
        row.fields.insert("root".into(), Field::Digest(root));
    }
}

/// The block of `SmallChoice` (one member, constructors `left`, `right`).
type Members = (Vec<u64>, Vec<Vec<u64>>, hash::Digest, hash::Digest);

fn choice(importer: &vlean_import::Import, rows: &Rows) -> Members {
    let slot = |name: &str| nested::slot_named(rows.certificate(), name) as u64;
    let decl = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "SmallChoice")
        .unwrap();
    let block = &importer.blocks[decl.block.unwrap() as usize];
    (
        vec![slot("SmallChoice")],
        vec![vec![slot("SmallChoice.left"), slot("SmallChoice.right")]],
        block.address,
        block.interfaces,
    )
}

pub(super) fn field(row: &vlean_cert::RuleInstance, key: &str) -> u64 {
    match row.fields[key] {
        Field::Integer(n) => n,
        _ => unreachable!(),
    }
}

/// Add the rows deriving `NpCtorList(c, n, cs)` for the first `n` constructors `ks` of `c`;
/// return `cs`.
pub(super) fn ctor_list(rows: &mut Rows, c: u64, ks: &[u64]) -> u64 {
    let lnil = rows.levels(&[]);
    let mut cs = rows.exprs(&[]);
    rows.row("np-view-ctorlist-nil", &[("c", c), ("cs", cs)]);
    let mut names = Vec::new();
    for (j, &k) in ks.iter().enumerate() {
        let x = rows.cnst(k, lnil);
        names.push(x);
        let p = cs;
        cs = rows.exprs(&names);
        let fields = [
            ("c", c),
            ("j", j as u64),
            ("p", p),
            ("k", k),
            ("lnil", lnil),
            ("x", x),
            ("cs", cs),
        ];
        rows.row("np-view-ctorlist-step", &fields);
    }
    cs
}

#[test]
fn ctorlist_nil() {
    let m = Mutations::new();
    let Tree {
        mut rows, members, ..
    } = tree();
    ctor_list(&mut rows, members[0], &[]);
    rows.accept(&m);
    // Rejected: a one-entry array is not the empty prefix.
    let Tree {
        mut rows, members, ..
    } = tree();
    let lnil = rows.levels(&[]);
    let x = rows.cnst(members[0], lnil);
    let cs = rows.exprs(&[x]);
    rows.row("np-view-ctorlist-nil", &[("c", members[0]), ("cs", cs)]);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-view-ctorlist-nil")),
        "nil with an entry",
    );
}

#[test]
fn ctorlist_step() {
    let m = Mutations::new();
    let Tree {
        mut rows,
        members,
        ctors,
        ..
    } = tree();
    for (c, ks) in members.iter().zip(&ctors) {
        ctor_list(&mut rows, *c, ks);
    }
    rows.accept(&m);
    // Rejected: the constructors of `LeftTree` in the wrong order (no `CtorOf(branch, c, 0)`).
    let Tree {
        mut rows,
        members,
        ctors,
        ..
    } = tree();
    ctor_list(&mut rows, members[0], &[ctors[0][1], ctors[0][0]]);
    rows.reject(
        &m,
        "missing structural premise CtorOf",
        Expect::Bus(Bus::CtorOf),
        "constructors out of order",
    );
    // Rejected: the entry is not the constructor's name (`k` with levels).
    let Tree {
        mut rows,
        members,
        ctors,
        ..
    } = tree();
    ctor_list(&mut rows, members[1], &ctors[1]);
    let zero = rows.zero();
    let us = rows.levels(&[zero]);
    let x = rows.cnst(ctors[1][0], us);
    rows.set("np-view-ctorlist-step", 0, "x", x);
    rows.set("np-view-ctorlist-step", 0, "lnil", us);
    rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-view-ctorlist-step")),
        "constructor name with levels",
    );
}

#[test]
fn blocktype() {
    let m = Mutations::new();
    let mut t = tree();
    t.spec_prefix();
    let members = t.members;
    t.block_type(members[0], 0, 2);
    t.block_type(members[1], 1, 2);
    t.rows.accept(&m);
    // Rejected: a count the block-spec-prefix chain does not close at.
    let mut t = tree();
    t.spec_prefix();
    t.block_type(t.members[0], 0, 3);
    t.rows.reject(
        &m,
        "missing structural premise NestedPublic(BlockSpecPrefix",
        Expect::Bus(Bus::BlockSpecPrefix),
        "count beyond the block",
    );
    // Rejected: the second member at index 0 has another address.
    let mut t = tree();
    t.spec_prefix();
    t.block_type(t.members[1], 0, 2);
    t.rows.reject(
        &m,
        "member address is not member i",
        Expect::Bus(Bus::Address),
        "member at another index",
    );
}

#[test]
fn all_nil() {
    let m = Mutations::new();
    let mut t = tree();
    let first = t.first;
    t.all(first, &[]);
    t.rows.accept(&m);
    // Rejected: a one-entry array is not the empty prefix.
    let mut t = tree();
    let lnil = t.rows.levels(&[]);
    let x = t.rows.cnst(t.members[0], lnil);
    let all = t.rows.exprs(&[x]);
    let fields = [("count", 2), ("first", t.first), ("all", all)];
    let bound = t.bound();
    let row = t.rows.row("np-view-all-nil", &fields);
    row.fields.insert("root".into(), Field::Digest(bound));
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-view-all-nil")),
        "nil with an entry",
    );
}

#[test]
fn all_step_requires_the_authenticated_interface() {
    let m = Mutations::new();
    for legacy in [false, true] {
        let mut t = tree();
        t.spec_prefix();
        let members = t.members;
        for (i, c) in members.into_iter().enumerate() {
            t.block_type(c, i as u64, 2);
        }
        // Keep both authenticated member openings intact. Change only the key
        // of the entire prefix, so its internal NpAll requests still balance.
        let start = t.rows.certificate().rules.len();
        t.interfaces[0] ^= 1;
        t.all(t.first, &members);
        if legacy {
            for row in &mut t.rows.certificate_mut().rules[start..] {
                if row.rule.starts_with("np-view-all-") {
                    row.fields.insert("root".into(), Field::Digest(t.root));
                }
            }
        }
        t.rows.reject(
            &m,
            "missing structural premise NestedPublic(BlockType",
            Expect::Bus(Bus::BlockType),
            if legacy {
                "structural root alone"
            } else {
                "another interface over the same structure"
            },
        );
    }
}

#[test]
fn all_step() {
    let m = Mutations::new();
    let mut t = tree();
    t.block();
    t.rows.accept(&m);
    // Rejected: `first` at the block's own rank, so the members are not before it.
    let mut t = tree();
    t.spec_prefix();
    let members = t.members;
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    let rank = rank_of(&t.rows, members[1]);
    t.all(rank, &members);
    t.rows.reject(
        &m,
        "rank is not below first",
        Expect::Bus(Bus::Range12),
        "members not before first",
    );
    // Rejected: the members out of order (no `BlockType(root, …, 0, RightTree)`).
    let mut t = tree();
    t.spec_prefix();
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    let first = t.first;
    t.all(first, &[members[1], members[0]]);
    t.rows.reject(
        &m,
        "missing structural premise NestedPublic(BlockType",
        Expect::Bus(Bus::BlockType),
        "members out of order",
    );
}

#[test]
fn src_thm() {
    let m = Mutations::new();
    let mut t = tree();
    let fields = thm_fields(&t.rows, t.members[1]);
    at_first(&mut t.rows, "np-view-src-thm", t.first, &fields);
    t.rows.accept(&m);
    // Rejected: an arity the constant's type fact does not have.
    let mut t = tree();
    let mut fields = thm_fields(&t.rows, t.members[1]);
    fields[1].1 += 1;
    at_first(&mut t.rows, "np-view-src-thm", t.first, &fields);
    t.rows.reject(
        &m,
        "missing ranked premise 0",
        Expect::Bus(Bus::ConstType),
        "typeOnly at another arity",
    );
}

#[test]
fn src_ind() {
    let m = Mutations::new();
    let mut t = tree();
    let all = t.block();
    t.src_ind(0, all, 2);
    t.src_ind(1, all, 1);
    t.rows.accept(&m);
    // Rejected: `LeftTree` with one constructor, against its `IndData`.
    let mut t = tree();
    let all = t.block();
    t.src_ind(0, all, 1);
    t.rows.reject(
        &m,
        "missing ranked premise 1",
        Expect::Bus(Bus::IndData),
        "former with a short constructor list",
    );
}

#[test]
fn src_ctor() {
    let m = Mutations::new();
    let mut t = tree();
    t.spec_prefix();
    let members = t.members;
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    t.src_ctor(0, 0, 0, 0);
    t.src_ctor(0, 1, 1, 1);
    t.src_ctor(1, 0, 0, 1);
    t.rows.accept(&m);
    // Rejected: `LeftTree.branch` claimed at position 0.
    let mut t = tree();
    t.spec_prefix();
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    t.src_ctor(0, 1, 0, 1);
    t.rows.reject(
        &m,
        "missing structural premise CtorOf",
        Expect::Bus(Bus::CtorOf),
        "constructor at another position",
    );
    // Rejected: the parent claimed at another index of its block.
    let mut t = tree();
    t.spec_prefix();
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    t.src_ctor(0, 0, 0, 0);
    t.rows.set("np-view-src-ctor", 0, "i", 1);
    t.rows.reject(
        &m,
        "missing structural premise NestedPublic(BlockType",
        Expect::Bus(Bus::BlockType),
        "parent at another member index",
    );
    // Rejected: `first` at the parent's own rank. This does not isolate `rank(ind) < first`: no
    // storable state separates it, since `CtorOf(k, ind, j)` puts `k` under its parent's
    // admission root, so the constructor's ranked facts sit at the parent's rank; the replay
    // stops at the constructor's premise, and at the AIR the parent's rank is the record of the
    // schema field `ind` and its range check `first − rank − 1` equals the premises' checks.
    let mut t = tree();
    t.spec_prefix();
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    t.src_ctor(0, 0, 0, 0);
    let rank = rank_of(&t.rows, members[0]);
    let row = t.rows.nth("np-view-src-ctor", 0);
    row.rank = Some(rank);
    row.fields.insert("first".into(), Field::Integer(rank));
    t.rows.reject(
        &m,
        "strictly smaller",
        Expect::Bus(Bus::Range12),
        "parent at first",
    );
}

/// `Allowed._nested.value : Prop := True` (`NestedNames.lean`): an alias, with its rows.
fn alias() -> (Rows, u64, u64) {
    let source = include_str!("../../../../../../tests/lean/NestedNames.ndjson");
    let cert = emit(source, &["Allowed._nested.value"]);
    let first = after(&cert);
    let c = cert
        .slots
        .rows
        .iter()
        .position(|row| row.node.kind == SlotKind::Definition)
        .unwrap() as u64;
    (Rows::from_certificate(cert), c, first)
}

fn alias_fields(rows: &mut Rows, c: u64, target: u64) -> Vec<(&'static str, u64)> {
    let record = slot_of(rows, c);
    let q = rank_of(rows, c);
    let ExprNode::Sort { level } = rows.expr(record.ty).node else {
        panic!("alias type is a sort")
    };
    let lnil = rows.levels(&[]);
    vec![
        ("c", c),
        ("s", level),
        ("t", record.ty),
        ("target", target),
        ("lnil", lnil),
        ("v", record.value.unwrap()),
        ("premise_0_rank", q),
        ("premise_1_rank", q),
    ]
}

#[test]
fn src_alias() {
    let m = Mutations::new();
    let (mut rows, c, first) = alias();
    let ExprNode::Const { slot: target, .. } = rows.expr(slot_of(&rows, c).value.unwrap()).node
    else {
        panic!("alias value is a constant")
    };
    let fields = alias_fields(&mut rows, c, target);
    at_first(&mut rows, "np-view-src-alias", first, &fields);
    rows.accept(&m);
    // Rejected: the value names another target.
    let (mut rows, c, first) = alias();
    let fields = alias_fields(&mut rows, c, c);
    at_first(&mut rows, "np-view-src-alias", first, &fields);
    rows.reject(
        &m,
        "value is not a constant without levels",
        Expect::Air(air_of(&m, "np-view-src-alias")),
        "alias of another target",
    );
}

#[test]
fn src_defn() {
    let m = Mutations::new();
    let mut t = tree();
    let c = nested::slot_named(t.rows.certificate(), "eliminateEmpty") as u64;
    let fields = defn_fields(&t.rows, c);
    at_first(&mut t.rows, "np-view-src-defn", t.first, &fields);
    t.rows.accept(&m);
    // Rejected: a body the definition does not have.
    let mut t = tree();
    let mut fields = defn_fields(&t.rows, c);
    fields[3].1 = t.rows.sort_zero();
    at_first(&mut t.rows, "np-view-src-defn", t.first, &fields);
    t.rows.reject(
        &m,
        "missing ranked premise 1",
        Expect::Bus(Bus::ConstValue),
        "definition with another body",
    );
}

/// An accepted and a rejected `NpViewNot` row of `rule` on the slots named `good` and `bad`.
fn not_kind(rule: &str, good: &str, bad: &str) {
    let m = Mutations::new();
    let mut t = tree();
    let c = nested::slot_named(t.rows.certificate(), good) as u64;
    at_first(&mut t.rows, rule, t.first, &[("c", c)]);
    t.rows.accept(&m);
    let mut t = tree();
    let c = nested::slot_named(t.rows.certificate(), bad) as u64;
    at_first(&mut t.rows, rule, t.first, &[("c", c)]);
    t.rows
        .reject(&m, "excluded kind", Expect::Air(air_of(&m, rule)), rule);
}

#[test]
fn not_ind() {
    not_kind("np-view-not-ind", "LeftTree.leaf", "LeftTree");
}

#[test]
fn not_ctor() {
    not_kind("np-view-not-ctor", "LeftTree", "LeftTree.leaf");
}

#[test]
fn not_defn_kind() {
    not_kind("np-view-not-defn-kind", "LeftTree", "eliminateEmpty");
}

#[test]
fn not_defn_natop() {
    let m = Mutations::new();
    let natop = |name, class| {
        let cert = emit(NAT_ARITHMETIC, &["literalSub"]);
        let (first, c) = (after(&cert), nested::slot_named(&cert, name) as u64);
        let mut rows = Rows::from_certificate(cert);
        let fields = [("c", c), ("class", class), ("elim", 0)];
        at_first(&mut rows, "np-view-not-defn-natop", first, &fields);
        rows
    };
    // `Nat.sub` is the second primitive (`vlean_hash::reserved::nat_primitive_addresses`).
    natop("Nat.sub", 2).accept(&m);
    // Rejected: `Nat` has class 0, which is no reason.
    natop("Nat", 0).reject(
        &m,
        "class is 0",
        Expect::Air(air_of(&m, "np-view-not-defn-natop")),
        "natOpClass 0",
    );
}

#[test]
fn not_defn_elim() {
    let m = Mutations::new();
    let mut t = tree();
    let c = nested::slot_named(t.rows.certificate(), "LeftTree.rec") as u64;
    let fields = [("c", c), ("class", 0)];
    at_first(&mut t.rows, "np-view-not-defn-elim", t.first, &fields);
    t.rows.accept(&m);
    // Rejected: a definition is not an eliminator.
    let mut t = tree();
    let c = nested::slot_named(t.rows.certificate(), "eliminateEmpty") as u64;
    let fields = [("c", c), ("class", 0)];
    at_first(&mut t.rows, "np-view-not-defn-elim", t.first, &fields);
    t.rows.reject(
        &m,
        "not an eliminator",
        Expect::Bus(Bus::NatOp),
        "definition as eliminator",
    );
}

#[test]
fn not_late() {
    let m = Mutations::new();
    let mut t = tree();
    let c = t.members[0];
    let rank = rank_of(&t.rows, c);
    at_first(
        &mut t.rows,
        "np-view-not-late",
        rank,
        &[("c", c), ("tag", 0)],
    );
    t.rows.accept(&m);
    // Rejected: the member lies before `first`.
    let mut t = tree();
    at_first(
        &mut t.rows,
        "np-view-not-late",
        rank + 1,
        &[("c", c), ("tag", 0)],
    );
    t.rows.reject(
        &m,
        "before first",
        Expect::Bus(Bus::Range12),
        "member before first",
    );
}

/// A certificate importing the reserved wrapper `name`, with that slot and a `first` after it.
fn reserved(source: &str, export: &str, name: &str) -> (Rows, u64, u64) {
    let cert = emit(source, &[export]);
    let (first, c) = (after(&cert), nested::slot_named(&cert, name) as u64);
    (Rows::from_certificate(cert), c, first)
}

/// `annotations c = some arity` for the wrapper `name` of `source`, and the other branch refused.
fn annrole(source: &str, export: &str, name: &str, rule: &str, other: &str) {
    let m = Mutations::new();
    let (mut rows, c, first) = reserved(source, export, name);
    at_first(&mut rows, rule, first, &[("c", c)]);
    rows.accept(&m);
    let (mut rows, c, first) = reserved(source, export, name);
    at_first(&mut rows, other, first, &[("c", c)]);
    rows.reject(
        &m,
        "not a pinned wrapper",
        Expect::Air(air_of(&m, other)),
        other,
    );
}

#[test]
fn annrole_two() {
    annrole(
        INDUCTIVES,
        "AnnotatedField",
        "optParam",
        "np-view-annrole-two",
        "np-view-annrole-one",
    );
}

#[test]
fn annrole_one() {
    let source = include_str!("../../../../../../tests/lean/MetadataPositions.ndjson");
    annrole(
        source,
        "MetadataField",
        "outParam",
        "np-view-annrole-one",
        "np-view-annrole-two",
    );
}

const PREMISES: [&str; 7] = [
    "premise_0_rank",
    "premise_1_rank",
    "premise_2_rank",
    "premise_3_rank",
    "premise_4_rank",
    "premise_5_rank",
    "premise_6_rank",
];

/// The literal package of `stringEmptyEq` (`Step6String`): rows, `first`, and the
/// `np-view-lit-str` fields of the `String` slot, read off the certificate's `check-string` row.
fn literals() -> (Rows, u64, Vec<(&'static str, u64)>) {
    let cert = emit(string::SOURCE, &["stringEmptyEq"]);
    let first = after(&cert);
    let row = cert
        .rules
        .iter()
        .find(|row| row.rule == "check-string")
        .expect("a string literal")
        .clone();
    let rows = Rows::from_certificate(cert);
    let mut fields = vec![("t", field(&row, "t"))];
    let names = [
        "c",
        "nat_zero",
        "nat_succ",
        "string_of_list",
        "list_nil",
        "list_cons",
        "char_of_nat",
    ];
    for (index, name) in names.into_iter().enumerate() {
        let id = field(&row, name);
        fields.extend([(name, id), (PREMISES[index], rank_of(&rows, id))]);
    }
    for (ty, name) in [("t_zero", "nat_zero"), ("t_succ", "nat_succ")] {
        fields.push((ty, slot_of(&rows, field(&row, name)).ty));
    }
    (rows, first, fields)
}

/// The `np-view-lit-nat` fields: the `Nat` slot and the constructor fields of `string`.
fn nat_fields(rows: &Rows, string: &[(&'static str, u64)]) -> Vec<(&'static str, u64)> {
    let nat = nested::slot_named(rows.certificate(), "Nat") as u64;
    let keep = [
        "nat_zero",
        "t_zero",
        "premise_1_rank",
        "nat_succ",
        "t_succ",
        "premise_2_rank",
    ];
    let mut fields: Vec<_> = string
        .iter()
        .copied()
        .filter(|(name, _)| keep.contains(name))
        .collect();
    fields.extend([
        ("c", nat),
        ("t", slot_of(rows, nat).ty),
        ("premise_0_rank", rank_of(rows, nat)),
    ]);
    fields
}

/// Honest rows for the per-slot axiom-set mutation controls.
pub(in super::super) fn with_literal_rows() -> Certificate {
    let (mut rows, first, string) = literals();
    let nat = nat_fields(&rows, &string);
    at_first(&mut rows, "np-view-lit-nat", first, &nat);
    at_first(&mut rows, "np-view-lit-str", first, &string);
    rows.certificate().clone()
}

#[test]
fn lit_nat() {
    let m = Mutations::new();
    let (mut rows, first, string) = literals();
    let fields = nat_fields(&rows, &string);
    at_first(&mut rows, "np-view-lit-nat", first, &fields);
    rows.accept(&m);
    // Rejected: `Nat.zero` at a type it does not have.
    let (mut rows, first, string) = literals();
    let mut fields = nat_fields(&rows, &string);
    let other = rows.sort_zero();
    fields
        .iter_mut()
        .find(|(name, _)| *name == "t_zero")
        .unwrap()
        .1 = other;
    at_first(&mut rows, "np-view-lit-nat", first, &fields);
    rows.reject(
        &m,
        "missing ranked premise 1",
        Expect::Bus(Bus::ConstType),
        "Nat.zero at another type",
    );
}

#[test]
fn lit_str() {
    let m = Mutations::new();
    let (mut rows, first, fields) = literals();
    at_first(&mut rows, "np-view-lit-str", first, &fields);
    rows.accept(&m);
    // Rejected: `Nat` as the string type.
    let (mut rows, first, string) = literals();
    let nat = nat_fields(&rows, &string);
    let mut fields = string.clone();
    for (name, value) in nat {
        if ["c", "t", "premise_0_rank"].contains(&name) {
            fields.iter_mut().find(|(n, _)| *n == name).unwrap().1 = value;
        }
    }
    at_first(&mut rows, "np-view-lit-str", first, &fields);
    rows.reject(
        &m,
        "c is not the pinned literal package member",
        Expect::Bus(Bus::Address),
        "Nat as the string type",
    );
    // Rejected: each `StringSlots` member replaced by another member of the same arity, whose
    // type fact holds but whose address is not the pinned one.
    for (name, other) in [
        ("string_of_list", "char_of_nat"),
        ("char_of_nat", "string_of_list"),
        ("list_nil", "list_cons"),
        ("list_cons", "list_nil"),
    ] {
        let (mut rows, first, mut fields) = literals();
        let value =
            |fields: &[(&str, u64)], key: &str| fields.iter().find(|(n, _)| *n == key).unwrap().1;
        let replacement = value(&fields, other);
        let index = PREMISES
            .iter()
            .position(|p| {
                let premise = [
                    "c",
                    "nat_zero",
                    "nat_succ",
                    "string_of_list",
                    "list_nil",
                    "list_cons",
                    "char_of_nat",
                ];
                premise.iter().position(|n| *n == name).map(|i| PREMISES[i]) == Some(*p)
            })
            .unwrap();
        let rank = rank_of(&rows, replacement);
        for (n, v) in fields.iter_mut() {
            if *n == name {
                *v = replacement;
            } else if *n == PREMISES[index] {
                *v = rank;
            }
        }
        at_first(&mut rows, "np-view-lit-str", first, &fields);
        rows.reject(
            &m,
            &format!("{name} is not the pinned literal package member"),
            Expect::Bus(Bus::Address),
            name,
        );
    }
}

/// The honest header of `super::np_header` with one block view row of `rule` built by `fields`
/// from the fixture.
fn block_view(rule: &str, fields: impl Fn(&mut Block) -> Vec<(&'static str, u64)>) -> Rows {
    let mut b = block();
    let (key_block, mut hdr) = header(&mut b, &Spec::default());
    if rule == "np-view-stage-blk" {
        hdr.clear();
    }
    let own = fields(&mut b);
    let key = [("block", key_block), ("first", b.q)];
    b.rows.row(rule, &[&key[..], &hdr, &own].concat());
    b.rows
}

/// The `NpMem` fields of the fixture's member.
fn tree_mem(b: &mut Block) -> Vec<(&'static str, u64)> {
    let ty = slot_of(&b.rows, b.member).ty;
    let typer = shift(&mut b.rows, ty);
    vec![
        ("t", 0),
        ("slot", b.member),
        ("nidx", 0),
        ("nctors", 1),
        ("type", ty),
        ("typer", typer),
    ]
}

#[test]
fn blk_former() {
    let m = Mutations::new();
    block_view("np-view-blk-former", tree_mem).accept(&m);
    // Rejected: a type the member entry does not have.
    let rows = block_view("np-view-blk-former", |t| {
        let mut fields = tree_mem(t);
        fields[4].1 = t.rows.sort_zero();
        fields
    });
    rows.reject(
        &m,
        "missing structural premise NestedPublic(NpMem",
        Expect::Bus(Bus::NpMem),
        "former at another type",
    );
}

fn tree_ctor(b: &mut Block, nf: u64) -> Vec<(&'static str, u64)> {
    let ty = slot_of(&b.rows, b.mk).ty;
    let typer = shift(&mut b.rows, ty);
    vec![
        ("t", 0),
        ("j", 0),
        ("slot", b.mk),
        ("nf", nf),
        ("type", ty),
        ("typer", typer),
    ]
}

#[test]
fn blk_ctor() {
    let m = Mutations::new();
    block_view("np-view-blk-ctor", |t| tree_ctor(t, 2)).accept(&m);
    // Rejected: `AnnotatedField.mk` with one field.
    block_view("np-view-blk-ctor", |t| tree_ctor(t, 1)).reject(
        &m,
        "missing structural premise NestedPublic(NpCtorE",
        Expect::Bus(Bus::NpCtorE),
        "constructor with another field count",
    );
}

fn tree_rec(b: &mut Block, gty: u64) -> Vec<(&'static str, u64)> {
    let ty = slot_of(&b.rows, b.aux_rec).ty;
    vec![
        ("r", 1),
        ("slot", b.aux_rec),
        ("nidx", 1),
        ("tgt", 1),
        ("nrules", 1),
        ("type", ty),
        ("cls", 1),
        ("gty", gty),
    ]
}

#[test]
fn gen_rec() {
    let m = Mutations::new();
    block_view("np-view-gen-rec", |t| {
        let gty = t.rows.sort_zero();
        tree_rec(t, gty)
    })
    .accept(&m);
    // Rejected: a generated type the recursor entry does not have.
    block_view("np-view-gen-rec", |t| {
        let zero = t.rows.zero();
        let one = t.rows.succ(zero);
        let gty = t.rows.sort(one);
        tree_rec(t, gty)
    })
    .reject(
        &m,
        "missing structural premise NestedPublic(NpRecE",
        Expect::Bus(Bus::NpRecE),
        "recursor at another generated type",
    );
}

#[test]
fn stage_blk() {
    let m = Mutations::new();
    for s in 1..4 {
        let rows = block_view("np-view-stage-blk", |t| {
            [vec![("s", s)], tree_mem(t)].concat()
        });
        rows.accept(&m);
    }
    // Rejected: the former at stage 4, beyond `ruleStage`.
    let rows = block_view("np-view-stage-blk", |t| {
        [vec![("s", 4)], tree_mem(t)].concat()
    });
    rows.reject(
        &m,
        "stage is not 1, 2 or 3",
        Expect::Bus(Bus::Range12),
        "former at stage 4",
    );
    // Rejected: the former at the stage before the block.
    let rows = block_view("np-view-stage-blk", |t| {
        [vec![("s", 0)], tree_mem(t)].concat()
    });
    rows.reject(
        &m,
        "stage is not 1, 2 or 3",
        Expect::Bus(Bus::Range12),
        "former at stage 0",
    );
}

#[test]
fn stage_src_family() {
    let m = Mutations::new();
    let stage = |name: &str, s: u64| {
        let mut t = tree();
        let c = nested::slot_named(t.rows.certificate(), name) as u64;
        let mut fields = thm_fields(&t.rows, c);
        fields.push(("s", s));
        at_first(&mut t.rows, "np-view-stage-src-family", t.first, &fields);
        t.rows
    };
    stage("LeftTree", 0).accept(&m);
    stage("RightTree", 3).accept(&m);
    // Rejected: stage 4 does not exist.
    stage("LeftTree", 4).reject(
        &m,
        "stage is not below 4",
        Expect::Bus(Bus::Range12),
        "family at stage 4",
    );
    // Rejected: a constructor is not a family.
    stage("LeftTree.leaf", 0).reject(
        &m,
        "not an inductive",
        Expect::Air(air_of(&m, "np-view-stage-src-family")),
        "constructor as a family",
    );
}

#[test]
fn stage_src_stuck() {
    let m = Mutations::new();
    let stage = |name: &str| {
        let source = include_str!("../../../../../../tests/lean/NestedNames.ndjson");
        let cert = emit(source, &["NestedNameField.mk"]);
        let first = after(&cert);
        let mut rows = Rows::from_certificate(cert);
        let c = nested::slot_named(rows.certificate(), name) as u64;
        let mut fields = thm_fields(&rows, c);
        fields.push(("s", 2));
        at_first(&mut rows, "np-view-stage-src-stuck", first, &fields);
        rows
    };
    // `opaque NestedNameSource (α : Type) : Type := α`.
    stage("NestedNameSource").accept(&m);
    // `axiom LeftDependency : Type` (`InductiveAdmission.lean`).
    let cert = emit(INDUCTIVES, &["LeftDependency"]);
    let first = after(&cert);
    let mut rows = Rows::from_certificate(cert);
    let c = nested::slot_named(rows.certificate(), "LeftDependency") as u64;
    let mut fields = thm_fields(&rows, c);
    fields.push(("s", 0));
    at_first(&mut rows, "np-view-stage-src-stuck", first, &fields);
    rows.accept(&m);
    // Rejected: an inductive is not a stuck head.
    stage("NestedNameField").reject(
        &m,
        "not an axiom or opaque",
        Expect::Air(air_of(&m, "np-view-stage-src-stuck")),
        "inductive as a stuck head",
    );
}
