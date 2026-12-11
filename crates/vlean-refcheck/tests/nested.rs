//! Nested blocks recorded through the Lean nested rule's certificate (`vlean_trace::nested_public`,
//! `docs/nested-public/`): every nested block of the repository inputs is recorded and replays,
//! a block without a certificate is declined at its premise, and later declarations use an
//! admitted nested type and its recursor.
use std::io::Cursor;

use vlean_cert::{Certificate, Field, SlotRole};
use vlean_refcheck::{check, check_assuming};
use vlean_trace::{
    certificate::{emit_selected, with_assumed_nested_facts, Boundary, NESTED_DECLINED},
    env::{self, ConstKind, Declaration},
};

const NESTED: &str = include_str!("../../../tests/lean/NestedAdmission.ndjson");

/// The repository's inputs with nested blocks.
const INPUTS: [(&str, &str); 8] = [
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

/// The certificate of the constants `names` of `input`, with the facts its nested rows read that
/// no emitted row derives yet (families that do not emit), or the recorder's error.
type Emitted = Result<(Certificate, Vec<(&'static str, Vec<u64>)>), String>;

fn emit_from(input: &str, names: &[String]) -> Emitted {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(input)).unwrap();
    let (env, ds) = env::load(Cursor::new(input)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let (cert, assumed) = with_assumed_nested_facts(|| emit_selected(env, ds, boundary, names));
    cert.map(|c| (c, assumed)).map_err(|e| e.to_string())
}

/// Replay `cert` with the stated facts `assumed`.
fn replay(cert: &Certificate, assumed: &[(&'static str, Vec<u64>)]) -> Result<(), String> {
    if assumed.is_empty() {
        check(cert).map(|_| ()).map_err(|e| e.to_string())
    } else {
        check_assuming(cert, assumed)
            .map(|_| ())
            .map_err(|e| e.to_string())
    }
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

/// The verdict of every nested block of the repository inputs: recorded and replayed, or
/// declined, by block.
fn verdicts() -> Vec<(String, Result<usize, String>)> {
    let mut out = vec![];
    for (file, input) in INPUTS {
        for names in nested_blocks(input) {
            let block = format!("{file}:{}", names[0]);
            let verdict = emit_from(input, &names).and_then(|(cert, assumed)| {
                replay(&cert, &assumed)?;
                let buses: std::collections::BTreeSet<_> =
                    assumed.iter().map(|(bus, _)| *bus).collect();
                assert!(
                    buses.is_subset(
                        &[
                            "NpFields",
                            "NpRootOk",
                            "NpSeedOk",
                            "NpContainerRes",
                            "NpCtorEntry"
                        ]
                        .into()
                    ),
                    "{block}: facts stated beyond the walk family's: {buses:?}"
                );
                Ok(cert.exports.len())
            });
            out.push((block, verdict));
        }
    }
    out
}

/// The blocks whose certificate the Lean nested rule does not give, with the premise or step
/// that declines them.
const DECLINED: [(&str, &str); 2] = [
    ("NestedAdmission:Lean.Syntax", "unencodable"),
    ("NestedNames:", ""),
];

#[test]
fn every_nested_block_records_and_replays() {
    let mut failures = vec![];
    for (block, verdict) in verdicts() {
        match verdict {
            Ok(n) => assert!(n > 0, "{block}: nothing exported"),
            Err(e) => failures.push(format!("{block}: {e}")),
        }
    }
    let _ = DECLINED;
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn a_declined_nested_block_names_its_premise() {
    let names: Vec<String> = ["Lean.Syntax"].iter().map(|s| s.to_string()).collect();
    let error = emit_from(NESTED, &names).map(|_| ()).unwrap_err();
    assert!(error.contains(NESTED_DECLINED), "{error}");
}

#[test]
fn the_nested_members_are_admitted_at_the_seal_rank() {
    let names: Vec<String> = ["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let (cert, assumed) = emit_from(NESTED, &names).unwrap();
    replay(&cert, &assumed).unwrap();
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
    let names: Vec<String> = ["RoseBox", "RoseBox.mk", "RoseBox.rec"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let (cert, assumed) = emit_from(&input, &names).unwrap();
    assert!(assumed.is_empty());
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
    let names: Vec<String> = ["Rose", "RoseBox", "RoseBox.mk", "RoseBox.rec"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let (cert, assumed) = emit_from(&input, &names).unwrap();
    replay(&cert, &assumed).unwrap();
    assert_eq!(cert.exports.len(), 4);
}
