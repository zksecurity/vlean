//! Mutations of honest nested certificates (`docs/rules.md` section 9.3). Each test isolates one
//! check of the nested specification fold or of the public seal and its publication chains.
use std::io::Cursor;

use vlean_cert::{AxiomSet, Certificate, ExprNode, Field, Id, RuleInstance};
use vlean_hash as hash;
use vlean_refcheck::check;
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

const NESTED: &str = include_str!("../../../tests/lean/NestedAdmission.ndjson");
const ROSE: &[&str] = &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"];
const MUTUAL: &[&str] = &[
    "LeftNested",
    "RightNested",
    "LeftNested.node",
    "RightNested.node",
    "LeftNested.rec",
    "RightNested.rec",
    "LeftNested.rec_1",
    "LeftNested.rec_2",
];
const LAYERS: &[&str] = &[
    "Layers",
    "Layers.node",
    "Layers.rec",
    "Layers.rec_1",
    "Layers.rec_2",
];
const AXIOM: &[&str] = &[
    "NestedAxiom",
    "NestedAxiom.node",
    "NestedAxiom.rec",
    "NestedAxiom.rec_1",
];

fn emit(names: &[&str]) -> Certificate {
    emit_from(NESTED, names)
}

fn emit_from(input: &str, names: &[&str]) -> Certificate {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(input)).unwrap();
    let (env, ds) = env::load(Cursor::new(input)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let names = names.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let cert = emit_selected(env, ds, boundary, &names).unwrap();
    check(&cert).unwrap();
    cert
}

fn n(row: &RuleInstance, name: &str) -> u64 {
    let Field::Integer(value) = row.fields[name] else {
        panic!("expected integer {name}")
    };
    value
}

fn set(row: &mut RuleInstance, field: &str, value: u64) {
    *row.fields.get_mut(field).unwrap() = Field::Integer(value);
}

fn reject(cert: &Certificate, reason: &str) {
    let error = check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}

/// Indices of the rows of `rule`, in certificate order.
fn rows(cert: &Certificate, rule: &str) -> Vec<usize> {
    (0..cert.rules.len())
        .filter(|&i| cert.rules[i].rule == rule)
        .collect()
}

/// The publication rows of one nested seal, which all carry the seal's context.
fn seal_rows(cert: &Certificate) -> Vec<usize> {
    (0..cert.rules.len())
        .filter(|&i| {
            let rule = cert.rules[i].rule.as_str();
            rule == "adm-nested-block" || rule.starts_with("nested-publish-")
        })
        .collect()
}

fn name_digest(name: &str) -> [u32; 8] {
    let parts: Vec<_> = name
        .split('.')
        .map(|part| hash::NamePart::Str(part.into()))
        .collect();
    hash::to_u32s(&hash::name_digest(&parts).unwrap())
}

fn slot(cert: &Certificate, name: &str) -> Id {
    let digest = name_digest(name);
    cert.slots
        .rows
        .iter()
        .position(|row| row.node.name == digest)
        .unwrap() as Id
}

#[test]
fn a_wrong_block_root_is_rejected_at_the_seal() {
    let mut cert = emit(ROSE);
    for i in seal_rows(&cert) {
        let Field::Digest(root) = cert.rules[i].fields.get_mut("root").unwrap() else {
            unreachable!()
        };
        root[0] ^= 1;
    }
    reject(&cert, "missing ranked premise 1 NestedRoot");
}

#[test]
fn publication_follows_the_specification_chain_of_the_root() {
    let honest = emit(MUTUAL);
    // A type's constructor segment must be the specification's at the chain's offset.
    let mut cert = honest.clone();
    let row = rows(&cert, "nested-publish-type")[0];
    let Field::Digest(spec) = cert.rules[row].fields.get_mut("ctor_spec").unwrap() else {
        unreachable!()
    };
    spec[0] ^= 1;
    reject(&cert, "missing ranked premise 1 NestedCtorSpec");
    // The completed publication chain must hash to the authenticated root.
    let mut cert = honest;
    let seal = rows(&cert, "adm-nested-block")[0];
    let Field::Digest(chain) = cert.rules[seal].fields.get_mut("chain").unwrap() else {
        unreachable!()
    };
    chain[0] ^= 1;
    reject(
        &cert,
        "nested publication chain does not hash to the block root",
    );
}

#[test]
fn omitted_publication_rows_break_the_fixed_multiplicity_chains() {
    let honest = emit(ROSE);
    for (rule, reason) in [
        (
            "nested-publish-type",
            "outer link at recursor 0 is provided but not consumed",
        ),
        (
            "nested-publish-aux",
            "outer link at recursor 1 is provided but not consumed",
        ),
        (
            "nested-publish-ctor",
            "inner link at recursor 0 rule 0 is provided but not consumed",
        ),
        (
            "nested-publish-rule",
            "inner link at recursor 1 rule 0 is provided but not consumed",
        ),
    ] {
        let mut cert = honest.clone();
        cert.rules.remove(rows(&cert, rule)[0]);
        reject(&cert, reason);
    }
}

#[test]
fn public_types_are_published_at_their_block_positions() {
    let mut cert = emit(MUTUAL);
    let types = rows(&cert, "nested-publish-type");
    assert_eq!(types.len(), 2);
    let [left, right] = [types[0], types[1]].map(|i| n(&cert.rules[i], "i"));
    set(&mut cert.rules[types[0]], "i", right);
    set(&mut cert.rules[types[1]], "i", left);
    reject(&cert, "missing structural premise Get");
}

#[test]
fn constructors_are_bound_to_their_rule_and_segment() {
    // Out of order within the segment of `Rose`.
    let honest = emit(ROSE);
    let mut swapped = honest.clone();
    let ctors = rows(&swapped, "nested-publish-ctor");
    set(&mut swapped.rules[ctors[0]], "j", 1);
    set(&mut swapped.rules[ctors[1]], "j", 0);
    reject(&swapped, "missing ranked premise 0 NestedRecRule");

    // `RightNested.node` assigned to the segment of `LeftNested`.
    let mut moved = emit(MUTUAL);
    let ctors = rows(&moved, "nested-publish-ctor");
    let right = ctors
        .iter()
        .copied()
        .find(|&i| n(&moved.rules[i], "i") == 1)
        .unwrap();
    set(&mut moved.rules[right], "i", 0);
    set(&mut moved.rules[right], "j", 1);
    reject(&moved, "missing ranked premise 0 NestedRecRule");

    // A constructor publication at another position of the public constructor array.
    let mut shifted = honest;
    let ctor = rows(&shifted, "nested-publish-ctor")[0];
    let offset = n(&shifted.rules[ctor], "offset");
    set(&mut shifted.rules[ctor], "offset", offset + 1);
    reject(&shifted, "missing structural premise Get");
}

#[test]
fn auxiliary_recursors_are_published_in_order() {
    let mut cert = emit(LAYERS);
    let aux = rows(&cert, "nested-publish-aux");
    assert_eq!(aux.len(), 2);
    set(&mut cert.rules[aux[0]], "i", 2);
    set(&mut cert.rules[aux[1]], "i", 1);
    reject(&cert, "missing ranked premise 0 NestedRecType");
}

#[test]
fn rules_must_be_the_checked_restored_rules() {
    let honest = emit(ROSE);
    let rules = rows(&honest, "nested-publish-rule");
    assert_eq!(rules.len(), 2);
    let other = |cert: &Certificate, key| n(&cert.rules[rules[1]], key);
    for (field, value) in [
        ("j", 1),
        ("nfields", n(&honest.rules[rules[0]], "nfields") + 1),
        ("k", other(&honest, "k")),
        ("rhs", other(&honest, "rhs")),
    ] {
        let mut cert = honest.clone();
        set(&mut cert.rules[rules[0]], field, value);
        reject(&cert, "missing ranked premise 0 NestedRecRule");
    }
}

#[test]
fn recursor_names_are_derived_from_the_first_type() {
    let honest = emit(ROSE);
    for recursor in ["Rose.rec", "Rose.rec_1"] {
        let mut cert = honest.clone();
        let id = slot(&cert, recursor);
        cert.slots.rows[id as usize].node.name = name_digest("Rose.recursor");
        reject(&cert, "incorrect public nested recursor name");
    }
}

#[test]
fn a_member_is_published_once_by_name() {
    let mut cert = emit(ROSE);
    let ctor = rows(&cert, "nested-publish-ctor")[0];
    let copy = cert.rules[ctor].clone();
    cert.rules.insert(ctor + 1, copy);
    reject(&cert, "duplicate name in the public nested block");
}

#[test]
fn an_off_chain_rule_row_cannot_publish_a_rule_item() {
    let mut cert = emit(ROSE);
    let rule = rows(&cert, "nested-publish-rule")[0];
    let copy = cert.rules[rule].clone();
    cert.rules.push(copy);
    reject(
        &cert,
        "inner link at recursor 1 rule 0 is consumed but not provided",
    );
}

#[test]
fn publication_requires_scope_clearance_of_public_types() {
    let honest = emit(ROSE);
    let seal = &honest.rules[rows(&honest, "adm-nested-block")[0]];
    let hidden = n(seal, "hidden");
    // The public type and constructor type (checked by the publication rows), the restored
    // recursor type (`nested-recursor-type`), and a restored rule (`nested-recursor-rule`).
    let rhs = n(
        &honest.rules[rows(&honest, "nested-publish-rule")[0]],
        "rhs",
    );
    let terms = ["Rose", "Rose.node", "Rose.rec_1"]
        .map(|member| honest.slots.rows[slot(&honest, member) as usize].node.ty)
        .into_iter()
        .chain([rhs]);
    for term in terms {
        let mut cert = honest.clone();
        let len = cert.rules.len();
        cert.rules.retain(|row| {
            !(row.rule == "scope-clear" && n(row, "e") == term && n(row, "hidden") == hidden)
        });
        assert_eq!(cert.rules.len(), len - 1);
        reject(&cert, "missing structural premise ScopeClear");
    }
    // A term that mentions a private slot cannot be cleared: claim it for the constant naming
    // the private copy of `Rose`.
    let mut cert = honest.clone();
    let shadows = n(seal, "shadows");
    let entry = cert
        .stores
        .expression_arrays
        .rows
        .iter()
        .find(|row| row.seq == shadows)
        .map(|row| match row.node.node {
            vlean_cert::ArrayNode::Snoc { entry, .. } => entry,
            _ => unreachable!(),
        })
        .unwrap();
    cert.rules.push(RuleInstance {
        rule: "scope-clear".into(),
        fields: [("e", entry), ("hidden", hidden)]
            .into_iter()
            .map(|(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank: None,
    });
    reject(&cert, "missing structural premise Member");
}

#[test]
fn the_block_axiom_set_is_the_specification_union() {
    let mut cert = emit(AXIOM);
    let empty = cert
        .stores
        .axiom_sets
        .iter()
        .find(|set| set.addresses.as_deref() == Some(&[]))
        .unwrap()
        .id;
    for i in seal_rows(&cert) {
        assert_ne!(n(&cert.rules[i], "ax"), empty);
        set(&mut cert.rules[i], "ax", empty);
    }
    reject(&cert, "nested block axiom set mismatch");
}

/// Recompute every expression's axiom-set attribute from its children and the slots' sets,
/// adding opened sets to the store as needed.
fn recompute_expression_axioms(cert: &mut Certificate) {
    let mut by_addresses: std::collections::HashMap<Vec<[u32; 8]>, Id> = cert
        .stores
        .axiom_sets
        .iter()
        .filter_map(|set| Some((set.addresses.clone()?, set.id)))
        .collect();
    let opening = |cert: &Certificate, id: Id| {
        cert.stores
            .axiom_sets
            .iter()
            .find(|set| set.id == id)
            .and_then(|set| set.addresses.clone())
            .unwrap()
    };
    let providers = cert.stores.expressions.providers;
    let mut ids: Vec<usize> = (0..cert.stores.expressions.rows.len()).collect();
    ids.sort_by_key(|&i| cert.stores.expressions.rows[i].id(providers).unwrap());
    let position: std::collections::HashMap<Id, usize> = ids
        .iter()
        .map(|&i| (cert.stores.expressions.rows[i].id(providers).unwrap(), i))
        .collect();
    for i in ids {
        let node = cert.stores.expressions.rows[i].node.node.clone();
        let children: Vec<Id> = match node {
            ExprNode::App { function, argument } => vec![function, argument],
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => vec![domain, body],
            ExprNode::Let { ty, value, body } => vec![ty, value, body],
            ExprNode::Proj { target, .. } => vec![target],
            ExprNode::Fvar { ty, .. } => vec![ty],
            _ => vec![],
        };
        let mut addresses: Vec<[u32; 8]> = Vec::new();
        if let ExprNode::Const { slot, .. } = node {
            addresses.extend(opening(cert, cert.slots.rows[slot as usize].node.ax));
        }
        for child in children {
            let ax = cert.stores.expressions.rows[position[&child]].node.ax;
            addresses.extend(opening(cert, ax));
        }
        let list: Vec<_> = hash::canonical_axioms(
            &addresses
                .iter()
                .map(|a| hash::from_u32s(*a))
                .collect::<Vec<_>>(),
        )
        .iter()
        .map(hash::to_u32s)
        .collect();
        let id = *by_addresses.entry(list.clone()).or_insert_with(|| {
            let id = cert.stores.axiom_sets.iter().map(|s| s.id).max().unwrap() + 1;
            let digest = hash::to_u32s(
                &hash::axiom_set(&list.iter().map(|a| hash::from_u32s(*a)).collect::<Vec<_>>())
                    .unwrap(),
            );
            cert.stores.axiom_sets.push(AxiomSet {
                id,
                digest,
                addresses: Some(list.clone()),
            });
            id
        });
        cert.stores.expressions.rows[i].node.ax = id;
    }
}

#[test]
fn a_restored_term_may_not_add_an_axiom() {
    // `Prod.mk` occurs in the restored recursor types of `NestedAxiom` (the minor premise of the
    // auxiliary constructor) but in no original type or constructor. Give its import an axiom
    // outside the block's set; the block's set, from the original types and constructors, is
    // unchanged.
    let mut cert = emit(AXIOM);
    let prod_mk = slot(&cert, "Prod.mk");
    let fake = [7u32; 8];
    let set_id = cert.stores.axiom_sets.iter().map(|s| s.id).max().unwrap() + 1;
    let digest = hash::to_u32s(&hash::axiom_set(&[hash::from_u32s(fake)]).unwrap());
    cert.stores.axiom_sets.push(AxiomSet {
        id: set_id,
        digest,
        addresses: Some(vec![fake]),
    });
    cert.slots.rows[prod_mk as usize].node.ax = set_id;
    let import = cert
        .imports
        .iter_mut()
        .find(|import| import.slot == prod_mk)
        .unwrap();
    import.axioms = digest;
    recompute_expression_axioms(&mut cert);
    reject(&cert, "restoration introduced an undeclared axiom");
}

#[test]
fn seal_counts_and_flags_come_from_the_checked_maps() {
    let honest = emit(ROSE);
    for field in ["is_rec", "large", "u", "count", "nminors"] {
        let mut cert = honest.clone();
        for i in seal_rows(&cert) {
            let value = n(&cert.rules[i], field);
            set(&mut cert.rules[i], field, value ^ 1);
        }
        reject(&cert, "missing ranked premise 0 NestedMaps");
    }
}

#[test]
fn the_seal_closes_its_own_admission_span() {
    let honest = emit(ROSE);
    // Outside: the seal names an interval that was not reserved. Every original type's stage at
    // the interval's first rank requires the same reserved interval and reads the seal's first
    // rank before the seal is replayed, so it reports the mismatch (moving the stages to the
    // claimed first rank fails their own span lookup). The circuit test isolates the seal's
    // `AdmissionSpan` lookup.
    let mut outside = honest.clone();
    for i in seal_rows(&outside) {
        let first = n(&outside.rules[i], "first");
        set(&mut outside.rules[i], "first", first + 1);
    }
    reject(&outside, "unsealed or inconsistent inductive type stage");

    // Overlapping: the public interval reaches back into the private family's interval.
    let mut overlapping = honest;
    let private = n(
        &overlapping.rules[rows(&overlapping, "adm-nested-block")[0]],
        "private_rank",
    );
    let block = n(
        &overlapping.rules[rows(&overlapping, "adm-nested-block")[0]],
        "block",
    );
    let span = rows(&overlapping, "admission-span")
        .into_iter()
        .find(|&i| n(&overlapping.rules[i], "owner") == block)
        .unwrap();
    set(&mut overlapping.rules[span], "first", private);
    reject(&overlapping, "overlapping admission spans");
}

#[test]
fn provisional_type_facts_need_the_nested_seal() {
    let mut cert = emit(ROSE);
    cert.rules.remove(rows(&cert, "adm-nested-block")[0]);
    reject(&cert, "unsealed or inconsistent inductive type stage");
}

#[test]
fn a_family_can_hash_the_type_of_an_earlier_nested_admission() {
    // The suffix encodes the single-field family RoseBox (α : Type u),
    // with constructor Rose α → RoseBox α, using the fixture's Rose.
    let input = [NESTED, include_str!("data/rose-box.ndjson")].concat();
    let cert = emit_from(&input, &["Rose", "RoseBox", "RoseBox.mk", "RoseBox.rec"]);
    assert_eq!(cert.exports.len(), 4);
}
