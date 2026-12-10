//! Controls of the `view` rules (`docs/nested-public/view.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, over the mutual block
//! `LeftTree`/`RightTree` of `InductiveAdmission.lean`.

use vlean_circuit::air::Bus;
use vlean_hash as hash;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/view.json` that this module controls.
pub(super) const COVERED: &[&str] = &[
    "np-view-ctorlist-nil",
    "np-view-ctorlist-step",
    "np-view-blocktype",
    "np-view-all-nil",
    "np-view-all-step",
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
    /// One more than every admission rank of the certificate: a `first` after the block.
    pub first: u64,
}

pub(super) fn tree() -> Tree {
    let names = ["LeftTree", "RightTree"];
    let (cert, importer) = emit_with_importer(INDUCTIVES, &names);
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
    let (root, interfaces) = (block.address, block.interfaces);
    let first = 1 + cert
        .slots
        .rows
        .iter()
        .filter_map(|row| row.node.role.admission_rank())
        .max()
        .unwrap();
    let mut tree = Tree {
        rows: Rows::from_certificate(cert),
        members,
        ctors,
        root: hash::to_u32s(&root),
        interfaces: hash::to_u32s(&interfaces),
        u,
        np,
        first,
    };
    // `CtorOf(k, c, j)` for every constructor, from the certificate or added here.
    let bound = hash::to_u32s(&hash::inductive::bind_block(root, interfaces));
    for (i, c) in members.iter().enumerate() {
        for (j, &k) in tree.ctors[i].clone().iter().enumerate() {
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
    tree
}

impl Tree {
    /// State `BlockSpecPrefix(u, np, 2, 2, root)`, which no rule provides yet (contract issue).
    pub(super) fn assume_prefix(&mut self) {
        let mut values = vec![self.u, self.np, 2, 2];
        values.extend(self.root.map(u64::from));
        self.rows.assume(Bus::BlockSpecPrefix, &values);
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
        let root = Field::Digest(self.root);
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
        self.assume_prefix();
        let members = self.members;
        for (i, c) in members.into_iter().enumerate() {
            self.block_type(c, i as u64, 2);
        }
        self.all(self.first, &members)
    }
}

fn field(row: &vlean_cert::RuleInstance, key: &str) -> u64 {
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
    t.assume_prefix();
    let members = t.members;
    t.block_type(members[0], 0, 2);
    t.block_type(members[1], 1, 2);
    t.rows.accept(&m);
    // Rejected: a count the block-spec-prefix chain does not close at.
    let mut t = tree();
    t.assume_prefix();
    t.block_type(t.members[0], 0, 3);
    t.rows.reject(
        &m,
        "missing structural premise NestedPublic(BlockSpecPrefix",
        Expect::Bus(Bus::BlockSpecPrefix),
        "count beyond the block",
    );
    // Rejected: the second member at index 0 has another address. Only the circuit checks it:
    // the view replay has no address digests (contract issue).
    let mut t = tree();
    t.assume_prefix();
    t.block_type(t.members[1], 0, 2);
    let traces = t.rows.traces(&m);
    t.rows.reject_traces(
        &m,
        &traces,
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
    let row = t.rows.row("np-view-all-nil", &fields);
    row.fields.insert("root".into(), Field::Digest(t.root));
    t.rows.reject(
        &m,
        "shape mismatch",
        Expect::Air(air_of(&m, "np-view-all-nil")),
        "nil with an entry",
    );
}

#[test]
fn all_step() {
    let m = Mutations::new();
    let mut t = tree();
    t.block();
    t.rows.accept(&m);
    // Rejected: `first` at the block's own rank, so the members are not before it.
    let mut t = tree();
    t.assume_prefix();
    let members = t.members;
    for (i, c) in members.into_iter().enumerate() {
        t.block_type(c, i as u64, 2);
    }
    let rank = t.first - 1;
    t.all(rank, &members);
    t.rows.reject(
        &m,
        "rank is not below first",
        Expect::Bus(Bus::Range12),
        "members not before first",
    );
    // Rejected: the members out of order (no `BlockType(root, …, 0, RightTree)`).
    let mut t = tree();
    t.assume_prefix();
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
