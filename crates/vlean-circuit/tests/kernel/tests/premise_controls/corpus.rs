use super::*;
use std::collections::BTreeSet;

// Both literal judgments use exactly the same package and lower-rank premises.
// Export the Infer judgment to require a real consumer of its new row.
pub(super) fn with_literal_inference(mut cert: Certificate, literal: &str) -> Certificate {
    use vlean_cert::{ExportEntry, ImportEntry, Judgment, JudgmentKind, MixedBoundary};
    let mut inference = cert
        .rules
        .iter()
        .find(|r| r.rule == format!("check-{literal}"))
        .unwrap()
        .clone();
    inference.rule = format!("infer-{literal}");
    let rank = inference.rank.unwrap();
    let opening = Judgment {
        kind: JudgmentKind::Infer,
        left: number(&inference, "e"),
        right: number(&inference, "T"),
        kl: 0,
        kr: 0,
    };
    cert.rules.push(inference);
    let boundary = cert.boundary.get_or_insert_with(|| MixedBoundary {
        imports: std::mem::take(&mut cert.imports)
            .into_iter()
            .map(ImportEntry::Declaration)
            .collect(),
        exports: std::mem::take(&mut cert.exports)
            .into_iter()
            .map(ExportEntry::Declaration)
            .collect(),
    });
    boundary.exports.push(ExportEntry::Judgment {
        opening,
        provider_rank: rank,
    });
    cert
}

const CHANGED: &[&str] = &[
    "check-nat",
    "infer-nat",
    "check-string",
    "infer-string",
    "red-nat-zero",
    "red-nat-succ",
    "red-nat-succ-lit",
    "red-nat-ble-true",
    "red-nat-ble-false",
    "red-nat-beq-true",
    "red-nat-beq-less",
    "red-nat-beq-greater",
    "string-expand",
    "string-list-nil",
    "string-list-cons",
    "defeq-lam",
    "defeq-eta",
    "defeq-struct",
    "defeq-unit",
    "red-quot-lift",
    "eta-major",
    "check-proj",
    "infer-proj",
    "red-proj",
    "red-proj-string",
    "red-iota",
    "red-iota-eta",
    "red-iota-succ",
    "red-iota-string",
    "red-iota-k",
    "former-positive",
    "parameter-pairs-nil",
    "parameter-pairs-snoc",
    "projection-guard-former",
    "projection-guard-fields",
    "field-prefix-start",
    "field-prefix-param",
    "field-prefix-independent",
    "field-prefix-proof",
    "peel-start",
    "peel-step",
    "peel-checked",
    "iota-certificate",
    "iota-certificate-indexed",
];

#[test]
fn every_strengthened_catalog_rule_has_an_honest_selected_air_row() {
    let m = Mutations::new();
    let mut missing: BTreeSet<_> = CHANGED.iter().copied().collect();
    let mut observe = |cert: Certificate| {
        vlean_refcheck::check(&cert).unwrap();
        let traces = m.honest(&cert);
        missing.retain(|rule| {
            let count = cert.rules.iter().filter(|r| r.rule == *rule).count();
            if count == 0 {
                return true;
            }
            assert_eq!(
                rule_rows(&m.circuit, &traces, rule).1.len(),
                count,
                "{rule}"
            );
            false
        });
    };
    for (name, rule, flag) in [
        ("literalK", "red-iota-k", None),
        ("orBeta", "red-iota", Some(("certificate", 1))),
        ("positiveLift", "red-quot-lift", Some(("check_rep", 0))),
    ] {
        let cert = emit(CONVERSIONS, &[name]);
        assert!(
            cert.rules
                .iter()
                .any(|r| r.rule == rule && flag.is_none_or(|(key, value)| number(r, key) == value)),
            "{name}: {rule}"
        );
        observe(cert);
    }
    for (source, names) in [
        (
            CONVERSIONS,
            &[
                "indexConversion",
                "lambdaConversion",
                "etaConversion",
                "universeEta",
            ][..],
        ),
        (
            INDUCTIVES,
            &[
                "computedFromPackage",
                "Package.carrier",
                "ProofPackage.identity",
            ],
        ),
        (AND, &["And.right"]),
        (
            include_str!("../../../../../../tests/lean/NatGuardVerify.ndjson"),
            &["verUnitApp"],
        ),
        (
            string::SOURCE,
            &["stringIota", "stringScalarsEq", "String.toByteArray_empty"],
        ),
        (LITERALS, &["literalBleTrue", "literalBleFalse"]),
        (
            NAT_ARITHMETIC,
            &["literalBeqTrue", "literalBeqFalse", "pinBeqGreater"],
        ),
    ] {
        observe(emit(source, names));
    }
    observe(literal_successor_certificate());
    observe(with_literal_inference(
        emit(string::SOURCE, &["stringEmptyEq"]),
        "string",
    ));
    observe(with_literal_inference(emit(RESIDUAL, &["revOld"]), "nat"));
    assert!(
        missing.is_empty(),
        "no honest circuit instance for {missing:?}"
    );
}
