//! Controls of the `view` rules (`docs/nested-public/view.md`): per rule, an accepted control and
//! a rejected control built with `super::harness::Rows`, over the mutual block
//! `LeftTree`/`RightTree` of `InductiveAdmission.lean`.

use vlean_circuit::air::Bus;
use vlean_hash as hash;

use super::harness::{air_of, Rows};
use super::*;

/// The rules of `docs/nested-public/view.json` that this module controls.
pub(super) const COVERED: &[&str] = &["np-view-ctorlist-nil", "np-view-ctorlist-step"];

/// An emitted certificate with an admitted two-member block, as hand-row material.
pub(super) struct Tree {
    pub rows: Rows,
    /// The member slots `LeftTree`, `RightTree`.
    pub members: [u64; 2],
    /// Constructor slots per member, in constructor order.
    pub ctors: [Vec<u64>; 2],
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
    let (root, interfaces) = (block.address, block.interfaces);
    let mut tree = Tree {
        rows: Rows::from_certificate(cert),
        members,
        ctors,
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
