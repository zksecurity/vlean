//! Nested blocks recorded through the Lean nested rule's certificate (`vlean_trace::nested_public`,
//! `docs/nested-public/`): every nested block of the repository inputs is recorded and replays,
//! a block without a certificate is declined at its premise, and later declarations use an
//! admitted nested type and its recursor.
use std::io::Cursor;

use vlean_cert::{Certificate, Field, SlotRole};
use vlean_refcheck::check;
use vlean_trace::{
    certificate::{emit_selected, Boundary, NESTED_DECLINED},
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

/// The blocks the Lean nested rule rejects, with the premise that declines them: `OptRose`'s
/// stream recursor type does not infer a sort in the rule's inference (an `optParam` field).
const DECLINED: [(&str, &str); 1] = [(
    "NestedProducerShapes:OptRose",
    "premise C(\"streamTyped\", [0], Some(J(\"InferAt\", \"sort\", \"conclusion\")))",
)];

/// The number of nested blocks of [`INPUTS`] that are recorded and replay: all 49 but the
/// [`DECLINED`] one.
const ACCEPTED: usize = 48;

/// Every nested block of the repository inputs is recorded through its certificate and replays
/// with nothing assumed, but the blocks of [`DECLINED`], declined at their premise.
#[test]
fn every_nested_block_records_and_replays() {
    let mut failures = vec![];
    let mut declined = vec![];
    let mut accepted = 0;
    for (block, verdict) in verdicts() {
        match verdict {
            Ok(n) => {
                assert!(n > 0, "{block}: nothing exported");
                accepted += 1;
            }
            Err(e) if e.contains(NESTED_DECLINED) => declined.push((block, e)),
            Err(e) => failures.push(format!("{block}: {e}")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert_eq!(accepted, ACCEPTED, "the accepted nested blocks");
    assert_eq!(declined.len(), DECLINED.len(), "{declined:?}");
    for ((block, e), (expected, premise)) in declined.iter().zip(DECLINED) {
        assert_eq!(block, expected);
        assert!(e.contains(premise), "{block}: {e}");
    }
}

/// FNV-1a (64 bits) of `bytes`.
fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3)
    })
}

/// The recorder's output for three blocks is pinned: the row count and a digest of the whole
/// certificate (rows, stores and slots, as JSON). A recorder change that alters a row, a stored
/// term or their order changes it; re-pin only after checking that the change is intended.
#[test]
fn recorded_certificates_are_pinned() {
    for (file, first, rows, digest) in [
        ("KernelNames", "Lean.Syntax", 13849, 0x0841_a69e_9336_ff43),
        ("NestedAdmission", "Rose", 5902, 0x2148_5e9e_bf6a_500d),
        ("NestedApart", "ApLevels", 5946, 0xb9d7_7651_55ae_7ab3),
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
