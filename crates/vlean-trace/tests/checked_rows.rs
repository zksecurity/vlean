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

/// Change only the proof of Char.ofNat._proof_1. The theorem address omits
/// its proof, so the address of the definition using it stays pinned.
fn string_export_with_axiom() -> Vec<u8> {
    use serde_json::{json, Value};
    let (env, _, original) = env::load_with_import(Cursor::new(STRINGS)).unwrap();
    let lemma = original
        .decls
        .iter()
        .find(|d| env.name_string(d.name) == "Char.ofNat._proof_1")
        .unwrap()
        .name;
    let rows: Vec<Value> = STRINGS
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let fresh = |key: &str| {
        rows.iter()
            .filter_map(|row| row[key].as_u64())
            .max()
            .unwrap()
            + 1
    };
    let ax = fresh("in");
    let proof = fresh("ie");
    let mut bytes = vec![];
    let mut emit = |row: &Value| {
        serde_json::to_writer(&mut bytes, row).unwrap();
        bytes.push(b'\n');
    };
    for mut row in rows {
        if row["thm"]["name"].as_u64() == Some(u64::from(lemma)) {
            assert_eq!(row["thm"]["levelParams"], json!([]));
            emit(&json!({"in": ax, "str": {"pre": 0, "str": "charProofAxiom"}}));
            emit(
                &json!({"axiom": {"name": ax, "type": row["thm"]["type"], "isUnsafe": false, "levelParams": []}}),
            );
            emit(&json!({"ie": proof, "const": {"name": ax, "us": []}}));
            row["thm"]["value"] = json!(proof);
        }
        emit(&row);
    }
    bytes
}

#[test]
fn string_literal_rejects_an_admitted_pinned_member_with_an_axiom() {
    let source = string_export_with_axiom();
    let emit = |with_literal| {
        let (env, units, mut import) = env::load_with_import(Cursor::new(&source)).unwrap();
        let member = import
            .decls
            .iter()
            .find(|d| env.name_string(d.name) == "Char.ofNat")
            .unwrap();
        assert_eq!(member.address, vlean_hash::char_of_nat_address());
        assert_eq!(import.axiom_sets[member.axioms as usize].len(), 1);
        let boundary = Boundary::from_export(&env, &units, &mut import).unwrap();
        let mut names = vec![
            "charProofAxiom".into(),
            "Char.ofNat._proof_1".into(),
            "Char.ofNat".into(),
        ];
        if with_literal {
            names.push("stringEmptyEq".into());
        }
        emit_selected(env, units, boundary, &names).unwrap()
    };
    vlean_refcheck::check(&emit(false)).unwrap();
    let cert = emit(true);
    let read = cert
        .rules
        .iter()
        .find(|r| r.rule == "check-string")
        .unwrap();
    let Field::Integer(member) = read.fields["char_of_nat"] else {
        unreachable!()
    };
    let slot = &cert
        .slots
        .rows
        .iter()
        .find(|s| s.id(cert.slots.providers) == Some(member))
        .unwrap()
        .node;
    assert_eq!(
        slot.role.admission_rank(),
        match read.fields["premise_6_rank"] {
            Field::Integer(q) if q > 0 => Some(q),
            _ => panic!("missing local Char.ofNat admission"),
        }
    );
    let err = vlean_refcheck::check(&cert).unwrap_err();
    assert!(
        err.to_string()
            .contains("implicit literal pin has a nonempty axiom set"),
        "{err}"
    );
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
    disconnect(&and, "field-prefix-start", &["raw", "np"]);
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

#[test]
fn constructor_certificates_bind_each_opening_and_comparison() {
    let params = certificate(CONVERSIONS, "parameterConversion");
    disconnect(&params, "red-iota", &["certificate"]);
    disconnect(
        &params,
        "iota-certificate",
        &[
            "r",
            "us",
            "before_major",
            "k",
            "family_slot",
            "ctor_levels",
            "ctor_prefix",
            "ctor_args",
            "indices",
            "rec_instance",
            "major_pi",
            "domain",
            "domain_head",
            "vs",
            "domain_args",
            "params",
            "domain_indices",
            "ctor_instance",
            "residual",
            "premise_0_rank",
            "premise_1_rank",
            "premise_3_rank",
            "premise_4_rank",
        ],
    );
    disconnect(&params, "parameter-pairs-nil", &["xs", "ys"]);
    disconnect(
        &params,
        "parameter-pairs-snoc",
        &["premise_0_rank", "premise_1_rank"],
    );
    disconnect(&params, "peel-start", &["args", "checked"]);
    disconnect(
        &params,
        "peel-step",
        &[
            "p",
            "x",
            "cursor",
            "A",
            "body",
            "args_one",
            "opened",
            "premise_0_rank",
        ],
    );
    let fields = certificate(CONVERSIONS, "fieldConversion");
    disconnect(
        &fields,
        "peel-checked",
        &[
            "p",
            "x",
            "cursor",
            "A",
            "body",
            "args_one",
            "opened",
            "T",
            "premise_0_rank",
            "premise_1_rank",
            "premise_2_rank",
        ],
    );
    let indices = certificate(CONVERSIONS, "indexConversion");
    disconnect(
        &indices,
        "iota-certificate-indexed",
        &[
            "indices",
            "residual_head",
            "residual_args",
            "residual_params",
            "residual_indices",
            "premise_5_rank",
        ],
    );
    disconnect(&indices, "parameter-pairs-snoc", &["premise_1_rank"]);
}

#[test]
fn definition_and_universe_conversions_provide_the_optional_premises() {
    let eta = certificate(CONVERSIONS, "universeEta");
    disconnect(
        &eta,
        "defeq-struct",
        &["us", "premise_8_rank", "premise_9_rank"],
    );
    let iota = certificate(CONVERSIONS, "universeIota");
    disconnect(&iota, "iota-certificate", &["premise_2_rank"]);
    let positive = certificate(CONVERSIONS, "positiveLift");
    assert!(positive
        .rules
        .iter()
        .any(|r| r.rule == "red-quot-lift" && r.fields["check_rep"] == Field::Integer(0)));
    disconnect(&positive, "red-quot-lift", &["check_rep"]);
}

#[test]
fn alternate_rules_cannot_skip_a_required_telescope_check() {
    let projections = include_str!("../../../tests/lean/InitRecorderFailures.ndjson");
    for (source, name, from, to, omitted, reason) in [
        (
            CONVERSIONS,
            "indexConversion",
            "iota-certificate-indexed",
            "iota-certificate",
            &[
                "residual_head",
                "residual_args",
                "residual_params",
                "residual_indices",
                "premise_5_rank",
            ][..],
            "index comparison presence",
        ),
        (
            CONVERSIONS,
            "fieldConversion",
            "peel-checked",
            "peel-step",
            &["T", "premise_1_rank", "premise_2_rank"],
            "PeelArgs",
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "field-prefix-proof",
            "field-prefix-independent",
            &["S", "sort", "l", "premise_1_rank", "premise_2_rank"],
            "later field depends",
        ),
        (
            projections,
            "And.right",
            "field-prefix-param",
            "field-prefix-independent",
            &[],
            "expected a field binder",
        ),
        (
            projections,
            "And.right",
            "field-prefix-independent",
            "field-prefix-param",
            &[],
            "expected a parameter binder",
        ),
    ] {
        let mut cert = certificate(source, name);
        let row = cert.rules.iter_mut().find(|r| r.rule == from).unwrap();
        row.rule = to.into();
        for field in omitted {
            row.fields.remove(*field);
        }
        let error = vlean_refcheck::check(&cert).unwrap_err();
        assert!(error.to_string().contains(reason), "{from}→{to}: {error}");
    }
}

#[test]
fn a_proposition_cannot_supply_a_positive_or_nonzero_former() {
    use vlean_cert::{ExprNode, RuleInstance};
    let mut cert = certificate(CONVERSIONS, "orBeta");
    let iota = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-iota" && r.fields["certificate"] == Field::Integer(1))
        .unwrap();
    let Field::Integer(family) = iota.fields["family_slot"] else {
        unreachable!()
    };
    let mut tail = cert.slots.rows[family as usize].node.ty;
    let mut binders = Vec::new();
    while let ExprNode::Pi { body, .. } = cert.stores.expressions.rows[tail as usize].node.node {
        binders.push((tail, body));
        tail = body;
    }
    let ExprNode::Sort { level } = cert.stores.expressions.rows[tail as usize].node.node else {
        panic!("expected a former sort")
    };
    let make = |name: &str, fields: &[(&str, u64)], rank| RuleInstance {
        rule: name.into(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank,
    };
    cert.rules.push(make("pi-tail-nil", &[("t", tail)], None));
    for (n, &(t, body)) in binders.iter().rev().enumerate() {
        cert.rules.push(make(
            "pi-tail-step",
            &[
                ("t", t),
                ("body", body),
                ("tail", tail),
                ("n", n as u64 + 1),
            ],
            None,
        ));
    }
    vlean_refcheck::check(&cert).unwrap();
    for (name, extra, reason) in [
        ("former-positive", &[("premise_0_rank", 0)][..], "Pos("),
        (
            "projection-guard-former",
            &[("k", family), ("us", 0), ("np", 0), ("i", 0)],
            "declared family sort is zero",
        ),
    ] {
        let mut bad = cert.clone();
        let mut fields = vec![
            ("c", family),
            ("depth", binders.len() as u64),
            ("tail", tail),
            ("l", level),
        ];
        fields.extend_from_slice(extra);
        bad.rules.push(make(name, &fields, Some(1)));
        let error = vlean_refcheck::check(&bad).unwrap_err();
        assert!(error.to_string().contains(reason), "{name}: {error}");
    }
}

#[test]
fn the_projection_and_eta_constructor_must_have_the_family_universe_arity() {
    use vlean_cert::{ArrayNode, ExprNode, LevelArray, LevelNode, Row, RuleInstance};
    let n = |r: &RuleInstance, k: &str| match r.fields[k] {
        Field::Integer(v) => v,
        _ => unreachable!(),
    };
    for (name, rule, reason) in [
        (
            "computedProjection",
            "red-proj",
            "projection constructor ordinal or arity differs",
        ),
        (
            "computedFromPackage",
            "eta-major",
            "eta major universe arity differs",
        ),
    ] {
        let mut cert = certificate(INDUCTIVES, name);
        let mut row = cert.rules.iter().find(|r| r.rule == rule).unwrap().clone();
        let k = n(&row, "k");
        let head = n(&row, "head");
        let ExprNode::Const { levels, .. } = cert.stores.expressions.rows[head as usize].node.node
        else {
            panic!("expected a constructor")
        };
        let zero = cert
            .stores
            .levels
            .rows
            .iter()
            .find(|r| r.node.node == LevelNode::Zero)
            .unwrap()
            .seq;
        let arrays = &mut cert.stores.level_arrays;
        let original = &arrays.rows[levels as usize].node;
        let wrong = arrays.rows.len() as u64;
        arrays.rows.push(Row {
            seq: wrong,
            tag: 0,
            node: LevelArray {
                node: ArrayNode::Snoc {
                    prefix: levels,
                    entry: zero,
                },
                len: original.len + 1,
                lpb: original.lpb,
            },
        });
        let clone_expr = |cert: &mut Certificate, id: u64, node: ExprNode| {
            let exprs = &mut cert.stores.expressions;
            let mut r = exprs.rows[id as usize].clone();
            r.seq = exprs.rows.len() as u64;
            r.node.node = node;
            let result = r.seq;
            exprs.rows.push(r);
            result
        };
        let h = clone_expr(
            &mut cert,
            head,
            ExprNode::Const {
                slot: k,
                levels: wrong,
            },
        );
        row.fields.insert("head".into(), Field::Integer(h));
        if rule == "eta-major" {
            // Give the altered constructor its real spine so that the arity check
            // is reached after constructor membership and the two data lookups.
            let mut cursor = n(&row, "b");
            let mut spine = vec![];
            while cursor != head {
                let step = cert
                    .rules
                    .iter()
                    .find(|r| r.rule == "spine-app" && n(r, "e") == cursor && n(r, "h") == head)
                    .unwrap()
                    .clone();
                cursor = n(&step, "f");
                spine.push(step);
            }
            let mut start = cert
                .rules
                .iter()
                .find(|r| r.rule == "spine-head" && n(r, "e") == head)
                .unwrap()
                .clone();
            start.fields.insert("e".into(), Field::Integer(h));
            cert.rules.push(start);
            let mut f = h;
            for mut step in spine.into_iter().rev() {
                let e = clone_expr(
                    &mut cert,
                    n(&step, "e"),
                    ExprNode::App {
                        function: f,
                        argument: n(&step, "a"),
                    },
                );
                for (field, val) in [("e", e), ("f", f), ("h", h)] {
                    step.fields.insert(field.into(), Field::Integer(val));
                }
                cert.rules.push(step);
                f = e;
            }
            row.fields.insert("us".into(), Field::Integer(wrong));
            row.fields.insert("b".into(), Field::Integer(f));
        }
        vlean_refcheck::check(&cert).unwrap();
        cert.rules.push(row);
        let error = vlean_refcheck::check(&cert).unwrap_err();
        assert!(error.to_string().contains(reason), "{rule}: {error}");
    }
}
