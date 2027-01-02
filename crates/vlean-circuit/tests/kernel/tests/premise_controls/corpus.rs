use super::*;
use std::collections::BTreeSet;

// These literal inferences are not emitted in the checked corpus or the Init
// scan. The admission path checks literals and the inference-only queries in
// those inputs encounter other term heads. The two judgments use the same
// literal package and lower-rank premises.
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

fn fingerprint(text: &str) -> u64 {
    text.bytes().fold(0xcbf29ce484222325u64, |acc, b| {
        (acc ^ u64::from(b)).wrapping_mul(0x100000001b3)
    })
}

fn strengthened_rules() -> BTreeSet<String> {
    let baseline: HashMap<_, _> = include_str!("catalog-main.tsv")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            (
                fields[0],
                (
                    u64::from_str_radix(fields[1], 16).unwrap(),
                    u64::from_str_radix(fields[2], 16).ok(),
                ),
            )
        })
        .collect();
    let raw: serde_json::Value =
        serde_json::from_str(include_str!("../../../../../../docs/rule-fields.json")).unwrap();
    let circuit = KernelCircuit::with_groups(&[]);
    raw["rules"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|row| {
            let rule = row["rule"].as_str().unwrap();
            if row["reference_only"].as_bool() == Some(true) {
                return None;
            }
            let (air, None) = circuit
                .locate(rule)
                .unwrap_or_else(|| panic!("{rule} has no AIR"))
            else {
                unreachable!()
            };
            let vlean_circuit::Table::Single(spec) = &circuit.tables()[air - IMPORTS_AIR] else {
                unreachable!()
            };
            let schema = fingerprint(&row.to_string());
            let air = fingerprint(&format!("{spec:?}"));
            (baseline.get(rule).copied() != Some((schema, Some(air)))).then(|| rule.to_string())
        })
        .collect()
}

#[test]
fn every_strengthened_catalog_rule_has_an_honest_selected_air_row() {
    let m = Mutations::new();
    let mut missing = strengthened_rules();
    let mut routes: BTreeSet<_> = vlean_cert::schema::catalog()
        .rules
        .iter()
        .filter(|schema| missing.contains(&schema.rule))
        .flat_map(|schema| {
            schema
                .premises
                .iter()
                .filter_map(|premise| premise.present_if.as_deref())
                .flat_map(|flag| [0, 1].map(|route| (schema.rule.as_str(), flag, route)))
        })
        .chain([("peel-start", "checked", 0), ("peel-start", "checked", 1)])
        .collect();
    // The eta constructor route is reached by the proof-field
    // structure over a declared sort alias in ROUTES. A recursor of And cannot
    // exercise this alternative: structure eta is skipped for propositions.
    // The lambda/Pi route requires the conditional control in
    // nat_guard_verify::late_comparison instead of a recorded declaration.
    assert!(routes.remove(&("defeq-unit", "check_lambda", 1)));
    let mut observe = |cert: Certificate| {
        vlean_refcheck::check(&cert).unwrap();
        let traces = m.honest(&cert);
        routes.retain(|&(rule, flag, route)| {
            !cert
                .rules
                .iter()
                .any(|r| r.rule == rule && number(r, flag) == route)
        });
        missing.retain(|rule| {
            let count = cert.rules.iter().filter(|r| r.rule == *rule).count();
            if count == 0 {
                return true;
            }
            let (air, rows) = rule_rows(&m.circuit, &traces, rule);
            assert_eq!(rows.len(), count, "{rule}");
            if rule.starts_with("inst-") && rule.contains("-skip-") {
                mutation_sweep::sweep(&m, &traces, air, rows[0], rule);
            }
            false
        });
    };
    observe(emit(PHASE, &["baseP", "letId"]));
    observe(emit(RESIDUAL, &["P"]));
    // Arithmetic reductions select the versioned addresses of their primitives.
    observe(natural_mutations::binary_literal_certificate());
    for case in literal_certificates() {
        observe(case.certificate.clone());
        observe(case.positive.clone());
    }
    for &(source, name, _, _) in IOTA.iter().chain(IOTA_CERTIFICATE) {
        observe(emit(source, &[name]));
    }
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
                "quotientConversion",
                "lambdaConversion",
                "etaConversion",
                "universeEta",
            ][..],
        ),
        (
            INDUCTIVES,
            &[
                "computedFromPackage",
                "Empty.rec",
                "Nat.rec",
                "True.rec",
                "Package.carrier",
                "ProofPackage.identity",
                "AnnotatedIndex.rec",
                "BranchPair.rec",
                "VecLike.rec",
                "ErasedField.rec",
            ],
        ),
        (AND, &["And.right"]),
        (quotient::PACKAGE, quotient::EXPORTS),
        (quotient::IND, &["quotIndMajor"]),
        (FAMILY_DOMAINS, &["AliasIndex.rec", "FieldOrder.rec"]),
        (
            include_str!("../../../../../../tests/lean/NatGuardVerify.ndjson"),
            &["verUnitApp"],
        ),
        (
            string::SOURCE,
            &["stringIota", "stringScalarsEq", "String.toByteArray_empty"],
        ),
        (
            LITERALS,
            &["literalBleTrue", "literalBleFalse", "computedLiteralIndex"],
        ),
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
        routes.is_empty(),
        "no honest circuit instance for routes {routes:?}"
    );
    assert!(
        missing.is_empty(),
        "no honest circuit instance for {missing:?}"
    );
}
