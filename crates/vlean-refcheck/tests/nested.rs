//! Nested blocks recorded through the Lean nested rule's certificate (`vlean_trace::nested_public`,
//! `docs/nested-public/`): every nested block of the repository inputs is recorded and replays,
//! and later declarations use an
//! admitted nested type and its recursor.
use std::io::Cursor;

use vlean_cert::{Certificate, Field, SlotRole};
use vlean_refcheck::check;
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env::{self, ConstKind, Declaration},
};

const NESTED: &str = include_str!("../../../tests/lean/NestedAdmission.ndjson");

/// The repository's inputs with nested blocks.
const INPUTS: [(&str, &str); 10] = [
    (
        "NestedCoverage",
        include_str!("../../../tests/lean/NestedCoverage.ndjson"),
    ),
    (
        "KernelNames",
        include_str!("../../../tests/lean/KernelNames.ndjson"),
    ),
    ("NestedAdmission", NESTED),
    (
        "NestedApart",
        include_str!("../../../tests/lean/NestedApart.ndjson"),
    ),
    (
        "NestedConstructorNames",
        include_str!("../../../tests/lean/NestedConstructorNames.ndjson"),
    ),
    (
        "NestedNames",
        include_str!("../../../tests/lean/NestedNames.ndjson"),
    ),
    (
        "NestedProducerShapes",
        include_str!("../../../tests/lean/NestedProducerShapes.ndjson"),
    ),
    (
        "NestedShadowCapture",
        include_str!("../../../tests/lean/NestedShadowCapture.ndjson"),
    ),
    (
        "NestedSharedFamily",
        include_str!("../../../tests/lean/NestedSharedFamily.ndjson"),
    ),
    (
        "NestedTwins",
        include_str!("../../../tests/lean/NestedTwins.ndjson"),
    ),
];

/// The certificate of the constants `names` of `input`, or the recorder's error.
fn emit_from(input: &str, names: &[String]) -> Result<Certificate, String> {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(input)).unwrap();
    let (env, ds) = env::load(Cursor::new(input)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    emit_selected(env, ds, boundary, names).map_err(|e| e.to_string())
}

fn strings(names: &[&str]) -> Vec<String> {
    names.iter().map(|s| s.to_string()).collect()
}

/// Every nested block of `input`, as the names of its constants.
fn nested_blocks(input: &str) -> Vec<Vec<String>> {
    let (env, ds) = env::load(Cursor::new(input)).unwrap();
    ds.iter()
        .filter_map(|d| match d {
            Declaration::Inductive { types, ctors, recs }
                if types.iter().any(
                    |t| matches!(t.kind, ConstKind::Induct { num_nested, .. } if num_nested > 0),
                ) =>
            {
                Some(
                    types
                        .iter()
                        .chain(ctors)
                        .chain(recs)
                        .map(|c| env.name_string(c.name))
                        .collect(),
                )
            }
            _ => None,
        })
        .collect()
}

/// The verdict of every nested block of the repository inputs, by block: the number of exports
/// of its certificate, which the reference checker accepts with nothing assumed, or why it has
/// none.
fn verdicts() -> Vec<(String, Result<usize, String>)> {
    let mut out = vec![];
    for (file, input) in INPUTS {
        for names in nested_blocks(input) {
            let block = format!("{file}:{}", names[0]);
            let verdict = emit_from(input, &names).and_then(|cert| {
                check(&cert).map_err(|e| e.to_string())?;
                Ok(cert.exports.len())
            });
            out.push((block, verdict));
        }
    }
    out
}

/// Every nested block of the repository inputs replays with nothing assumed.
#[test]
fn every_nested_block_records_and_replays() {
    let mut accepted = 0;
    for (block, verdict) in verdicts() {
        let n = verdict.unwrap_or_else(|e| panic!("{block}: {e}"));
        assert!(n > 0, "{block}: nothing exported");
        accepted += 1;
    }
    assert_eq!(accepted, 49, "the accepted nested blocks");
}

/// FNV-1a (64 bits) of `bytes`.
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// Restore the old structural key in every source lookup, including the whole list chain.
fn use_structural_roots(cert: &mut Certificate) -> usize {
    use vlean_hash as hash;
    let mut keys = std::collections::BTreeMap::new();
    for row in &cert.rules {
        if row.rule == "np-view-blocktype" {
            let Field::Digest(root) = row.fields["root"] else {
                panic!("root")
            };
            let Field::Digest(interfaces) = row.fields["interfaces"] else {
                panic!("interfaces")
            };
            let bound =
                hash::inductive::bind_block(hash::from_u32s(root), hash::from_u32s(interfaces));
            keys.insert(hash::to_u32s(&bound), root);
        }
    }
    let mut changed = 0;
    for row in &mut cert.rules {
        if matches!(
            row.rule.as_str(),
            "np-view-src-ind" | "np-view-src-ctor" | "np-view-all-nil" | "np-view-all-step"
        ) {
            let Field::Digest(bound) = row.fields.get_mut("root").unwrap() else {
                panic!("root")
            };
            *bound = keys[bound];
            changed += 1;
        }
    }
    changed
}

/// The recorder's output for three blocks is pinned: the row count and a digest of the whole
/// certificate (rows, stores and slots, as JSON). A recorder change that alters a row, a stored
/// term or their order changes it; re-pin only after checking that the change is intended.
#[test]
fn recorded_certificates_are_pinned() {
    for (file, first, rows, digest) in [
        ("KernelNames", "Lean.Syntax", 7112, 0x047d_9c9e_ebe9_15ae),
        ("NestedAdmission", "Rose", 3620, 0x6190_bffe_f18c_fc4b),
        ("NestedApart", "ApLevels", 3712, 0x14a2_ec16_9dd4_a8fd),
    ] {
        let input = INPUTS.iter().find(|(f, _)| *f == file).unwrap().1;
        let names = nested_blocks(input)
            .into_iter()
            .find(|block| block[0] == first)
            .unwrap();
        let cert = emit_from(input, &names).unwrap();
        let mut json = vec![];
        cert.write(&mut json, vlean_cert::Format::Json).unwrap();
        assert_eq!((cert.rules.len(), fnv1a(&json)), (rows, digest), "{first}");
        check(&cert).unwrap();
        let mut legacy = cert;
        assert!(use_structural_roots(&mut legacy) > 0, "{first}");
        assert!(check(&legacy).is_err(), "{first} accepted structural keys");
    }
}

#[test]
fn the_nested_members_are_admitted_at_the_seal_rank() {
    let names = strings(&["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"]);
    let cert = emit_from(NESTED, &names).unwrap();
    check(&cert).unwrap();
    let adm = cert
        .rules
        .iter()
        .find(|r| r.rule == "np-seal-adm")
        .expect("the seal's admission");
    let q = adm.rank.unwrap();
    let Field::Integer(first) = adm.fields["first"] else {
        panic!("first")
    };
    assert!(first < q);
    for &e in &cert.exports {
        assert_eq!(
            cert.slots.rows[e as usize].node.role,
            SlotRole::Admitted { rank: q }
        );
    }
    let span = cert
        .rules
        .iter()
        .find(|r| r.rule == "admission-span")
        .expect("the seal's span");
    assert_eq!(span.fields["first"], Field::Integer(first));
    assert_eq!(span.fields["last"], Field::Integer(q));
}

#[test]
fn a_family_can_use_an_imported_nested_type() {
    // The suffix encodes the single-field family RoseBox (α : Type u),
    // with constructor Rose α → RoseBox α, using the fixture's Rose.
    let input = [NESTED, include_str!("data/rose-box.ndjson")].concat();
    let names = strings(&["RoseBox", "RoseBox.mk", "RoseBox.rec"]);
    let cert = emit_from(&input, &names).unwrap();
    let rose = cert
        .slots
        .rows
        .iter()
        .find(|r| {
            r.node.name
                == vlean_hash::to_u32s(
                    &vlean_hash::name_str(&vlean_hash::name_anon(), "Rose").unwrap(),
                )
        })
        .unwrap();
    assert_eq!(rose.node.role, SlotRole::Imported);
    assert_eq!(check(&cert).unwrap().exports.len(), 3);
}

#[test]
fn a_family_can_hash_the_type_of_an_earlier_nested_admission() {
    // `Rose` admitted in the same batch as `RoseBox`, whose constructor's type mentions it.
    let input = [NESTED, include_str!("data/rose-box.ndjson")].concat();
    let names = strings(&["Rose", "RoseBox", "RoseBox.mk", "RoseBox.rec"]);
    let cert = emit_from(&input, &names).unwrap();
    check(&cert).unwrap();
    assert_eq!(cert.exports.len(), 4);
}

/// Later declarations reduce with the nested block's recursors (`Rose.leaf_isLeaf` by iota on
/// `Rose.rec`, `Rose.node_nil_isBare` on `Rose.rec_1`): admitted in the block's batch, and in a
/// batch that imports the block.
#[test]
fn later_declarations_reduce_with_the_nested_recursors() {
    let block = ["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"];
    let users = [
        "Rose.isLeaf",
        "Rose.isBare",
        "Rose.leaf_isLeaf",
        "Rose.node_nil_isBare",
    ];
    for names in [[&block[..], &users[..]].concat(), users.to_vec()] {
        let cert = emit_from(NESTED, &strings(&names)).unwrap();
        check(&cert).unwrap();
        for recursor in ["Rose.rec", "Rose.rec_1"] {
            let digest = vlean_hash::to_u32s(
                &vlean_hash::name_digest(
                    &recursor
                        .split('.')
                        .map(|p| vlean_hash::NamePart::Str(p.into()))
                        .collect::<Vec<_>>(),
                )
                .unwrap(),
            );
            let slot = cert
                .slots
                .rows
                .iter()
                .position(|r| r.node.name == digest)
                .unwrap() as u64;
            assert!(
                cert.rules.iter().any(|r| r.rule.starts_with("red-iota")
                    && r.fields.values().any(|f| *f == Field::Integer(slot))),
                "{names:?}: no iota on {recursor}"
            );
        }
    }
}

/// Propagate the new singleton axiom set through all explicit uses of the
/// imported slot. Implicit dependencies of literal syntax do not appear here.
fn propagate_set(cert: &mut Certificate, pin: u64, ax: u64) {
    let mut reaches = std::collections::BTreeSet::new();
    let exprs = &mut cert.stores.expressions;
    assert!(exprs.rows.is_sorted_by_key(|row| row.id(exprs.providers)));
    for row in &mut exprs.rows {
        // A projection contributes its target, but not its owner, to the set.
        let mentions = match row.node.node {
            vlean_cert::ExprNode::Proj { target, .. } => reaches.contains(&target),
            _ => row
                .node
                .node
                .mentions_private::<()>(
                    |slot| Ok(slot == pin),
                    |child| Ok(reaches.contains(&child)),
                )
                .unwrap(),
        };
        if mentions {
            reaches.insert(row.id(exprs.providers).unwrap());
            row.node.ax = ax;
        }
    }
}

/// Change just the axiom set of one imported pin, including its import commitment.
/// The nested literal rule must reject it even when the import and slot agree.
#[test]
fn nested_literal_pins_need_empty_axiom_sets() {
    use vlean_hash as hash;
    let input = INPUTS
        .iter()
        .find(|(f, _)| *f == "NestedCoverage")
        .unwrap()
        .1;
    for (first, rule, fields) in [
        // NatRose also uses Nat explicitly in its block specification. Changing
        // Nat itself fails at the seal before the literal rule gets to run.
        ("NatRose", "np-view-lit-nat", &["nat_zero", "nat_succ"][..]),
        (
            "StrRose",
            "np-view-lit-str",
            &[
                "c",
                "nat_zero",
                "nat_succ",
                "string_of_list",
                "list_nil",
                "list_cons",
                "char_of_nat",
            ][..],
        ),
    ] {
        let names = nested_blocks(input)
            .into_iter()
            .find(|block| block[0] == first)
            .unwrap();
        let cert = emit_from(input, &names).unwrap();
        check(&cert).unwrap();
        let row = cert.rules.iter().find(|r| r.rule == rule).expect(rule);
        for &field in fields {
            let Field::Integer(slot) = row.fields[field] else {
                panic!("{field}")
            };
            let mut changed = cert.clone();
            let import = changed
                .imports
                .iter_mut()
                .find(|i| i.slot == slot)
                .expect(field);
            let address = import.address;
            let digest = hash::to_u32s(&hash::axiom_set(&[hash::from_u32s(address)]).unwrap());
            assert_ne!(import.axioms, digest);
            import.axioms = digest;
            let id = changed.stores.axiom_sets.len() as u64;
            changed.stores.axiom_sets.push(vlean_cert::AxiomSet {
                id,
                digest,
                addresses: Some(vec![address]),
            });
            let providers = changed.slots.providers;
            changed
                .slots
                .rows
                .iter_mut()
                .find(|r| r.id(providers) == Some(slot))
                .unwrap()
                .node
                .ax = id;
            propagate_set(&mut changed, slot, id);
            let error = check(&changed).unwrap_err().to_string();
            assert!(
                error.contains(rule)
                    && error.contains("implicit literal pin has a nonempty axiom set"),
                "{rule} {field}: {error}"
            );
        }
    }
}
