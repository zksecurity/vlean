use std::io::Cursor;
use vlean_cert::{Certificate, Field};
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

const CONVERSIONS: &str = include_str!("inputs/conversions.ndjson");
const INDUCTIVES: &str = include_str!("../../../tests/lean/InductiveAdmission.ndjson");
const STRINGS: &str = include_str!("../../../tests/lean/Step6String.ndjson");
const RESIDUAL: &str = include_str!("../../../tests/lean/NatGuardResidual.ndjson");

fn certificate(source: &str, name: &str) -> Certificate {
    let (env, units, mut source) = env::load_with_import(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &units, &mut source).unwrap();
    let cert = emit_selected(env, units, boundary, &[name.to_owned()]).unwrap();
    vlean_refcheck::check(&cert).unwrap();
    cert
}

/// Disconnect one required witness while preserving all other rows, field types and ranks.
fn disconnect(cert: &Certificate, rule: &str, fields: &[&str]) {
    for &field in fields {
        let mut bad = cert.clone();
        let row = bad
            .rules
            .iter_mut()
            .find(|r| r.rule == rule && r.fields.contains_key(field))
            .unwrap_or_else(|| panic!("no {rule} with {field}"));
        let Field::Integer(original) = row.fields[field] else {
            panic!("expected numeric witness")
        };
        // Rank zero names imports. Positive ranks name derived facts. An adjacent rank
        // changes a lookup's provider even when the certificate has only one slot.
        row.fields.insert(
            field.to_owned(),
            Field::Integer(if original == 0 { 1 } else { 0 }),
        );
        assert!(
            vlean_refcheck::check(&bad).is_err(),
            "{rule} accepted disconnected {field}"
        );
    }
}

#[test]
fn literal_package_members_require_addresses_and_type_providers() {
    for (source, name, rule, start, members) in [
        (RESIDUAL, "revOld", "red-nat-succ-lit", 3, &["nat_zero"][..]),
        (
            RESIDUAL,
            "revOld",
            "check-nat",
            1,
            &["nat_zero", "nat_succ"][..],
        ),
        (
            STRINGS,
            "stringEmptyEq",
            "check-string",
            1,
            &[
                "nat_zero",
                "nat_succ",
                "string_of_list",
                "list_nil",
                "list_cons",
                "char_of_nat",
            ][..],
        ),
    ] {
        let mut cert = certificate(source, name);
        let mut rules = vec![rule.to_owned()];
        if let Some(kind) = rule.strip_prefix("check-") {
            let mut row = cert.rules.iter().find(|r| r.rule == rule).unwrap().clone();
            row.rule = format!("infer-{kind}");
            rules.push(row.rule.clone());
            cert.rules.push(row);
            vlean_refcheck::check(&cert).unwrap();
        }
        for r in rules {
            for (offset, member) in members.iter().enumerate() {
                disconnect(
                    &cert,
                    &r,
                    &[member, &format!("premise_{}_rank", start + offset)],
                );
            }
        }
    }
}

#[test]
fn opened_body_and_representative_checks_bind_both_types() {
    for (name, rule, fields) in [
        (
            "lambdaConversion",
            "defeq-lam",
            &["premise_2_rank", "premise_3_rank", "premise_4_rank"][..],
        ),
        (
            "etaConversion",
            "defeq-eta",
            &["V", "premise_5_rank", "premise_6_rank"][..],
        ),
        (
            "quotientConversion",
            "red-quot-lift",
            &["check_rep", "premise_6_rank", "premise_7_rank"][..],
        ),
    ] {
        disconnect(&certificate(CONVERSIONS, name), rule, fields);
    }
}

#[test]
fn constructor_and_recursor_premises_bind_their_witnesses() {
    for (name, rule, fields) in [
        (
            "computedProjection",
            "red-proj",
            &["j", "np", "nf", "rec", "premise_2_rank"][..],
        ),
        (
            "computedValue",
            "red-iota",
            &[
                "ordinal",
                "rec_tail",
                "premise_2_rank",
                "premise_3_rank",
                "premise_4_rank",
            ][..],
        ),
        (
            "computedValue",
            "former-positive",
            &["l", "tail", "depth", "premise_0_rank"][..],
        ),
        (
            "computedTruth",
            "red-iota-k",
            &[
                "rec_tail",
                "major_level",
                "premise_5_rank",
                "premise_6_rank",
                "premise_7_rank",
            ][..],
        ),
        (
            "convertedTicketValue",
            "defeq-struct",
            &[
                "family",
                "family_head",
                "family_params",
                "vs",
                "premise_10_rank",
            ][..],
        ),
    ] {
        disconnect(&certificate(INDUCTIVES, name), rule, fields);
    }
}

#[test]
fn projection_guards_bind_the_former_and_the_opened_field() {
    let data = certificate(INDUCTIVES, "Package.carrier");
    disconnect(
        &data,
        "check-proj",
        &["indices", "premise_6_rank", "premise_7_rank"],
    );
    disconnect(&data, "projection-guard-former", &["depth", "tail", "l"]);
    let proof = certificate(INDUCTIVES, "ProofPackage.identity");
    disconnect(
        &proof,
        "infer-proj",
        &["indices", "premise_6_rank", "premise_7_rank"],
    );
    disconnect(
        &proof,
        "projection-guard-fields",
        &[
            "raw",
            "cursor",
            "A",
            "l",
            "premise_0_rank",
            "premise_1_rank",
        ],
    );
}

#[test]
fn the_field_telescope_opens_parameters_and_dependent_fields_in_order() {
    let and = certificate(
        include_str!("../../../tests/lean/InitRecorderFailures.ndjson"),
        "And.right",
    );
    for rule in ["field-prefix-param", "field-prefix-independent"] {
        disconnect(
            &and,
            rule,
            &[
                "cursor",
                "A",
                "body",
                "z",
                "args",
                "opened",
                "premise_0_rank",
            ],
        );
    }
    let proof = certificate(INDUCTIVES, "ProofPackage.identity");
    disconnect(
        &proof,
        "field-prefix-proof",
        &[
            "d",
            "cursor",
            "A",
            "body",
            "z",
            "args",
            "opened",
            "l",
            "premise_0_rank",
            "premise_1_rank",
        ],
    );
}

#[test]
fn each_major_representation_checks_the_recursor_and_constructor() {
    for (text, name, rule, first) in [
        (
            include_str!("../../../tests/lean/NatGuards.ndjson"),
            "iotaSucc",
            "red-iota-succ",
            3,
        ),
        (STRINGS, "stringIota", "red-iota-string", 4),
        (INDUCTIVES, "computedFromPackage", "red-iota-eta", 4),
    ] {
        let cert = certificate(text, name);
        for i in first..first + 3 {
            disconnect(&cert, rule, &[&format!("premise_{i}_rank")]);
        }
        disconnect(&cert, rule, &["rec_tail", "ordinal"]);
    }
    let cert = certificate(STRINGS, "String.toByteArray_empty");
    disconnect(
        &cert,
        "red-proj-string",
        &["j", "nf", "rec", "premise_4_rank"],
    );
}

#[test]
fn literal_equality_constructor_uses_the_k_row() {
    let cert = certificate(CONVERSIONS, "literalK");
    assert!(cert
        .rules
        .iter()
        .any(|r| r.rule == "red-iota-k" && r.fields["major"] == r.fields["major_reduced"]));
}
