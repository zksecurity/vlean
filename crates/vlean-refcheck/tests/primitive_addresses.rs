#[path = "../../../tests/lean/primitive_address_test.rs"]
mod fixture;

use std::collections::BTreeSet;
use vlean_cert::{Certificate, ExprNode, Field};
use vlean_refcheck::check;

#[test]
fn replacing_only_the_required_primitive_address_fails() {
    let bad = fixture::division_with_modulus_pin();
    let error = check(&bad).unwrap_err().to_string();
    assert!(
        error.contains("(red-nat-mod): natural reduction needs the pinned operation"),
        "{error}"
    );
}

fn complete_literal_rules(cert: &mut Certificate) {
    // The two typing modes use the same imported constant premise.
    for ty in ["nat", "string"] {
        for mode in ["check", "infer"] {
            let rule = format!("{mode}-{ty}");
            if !cert.rules.iter().any(|r| r.rule == rule) {
                let mut copy = cert
                    .rules
                    .iter()
                    .find(|r| r.rule == format!("check-{ty}") || r.rule == format!("infer-{ty}"))
                    .unwrap()
                    .clone();
                copy.rule = rule;
                cert.rules.push(copy);
            }
        }
    }
    if !cert.rules.iter().any(|r| r.rule == "red-nat-succ") {
        let mut copy = cert
            .rules
            .iter()
            .find(|r| r.rule == "red-nat-succ-lit")
            .unwrap()
            .clone();
        let n = |k: &str| match copy.fields[k] {
            Field::Integer(n) => n,
            _ => unreachable!(),
        };
        let store = &mut cert.stores.expressions;
        let mut app = store
            .rows
            .iter()
            .find(|r| r.id(store.providers) == Some(n("e")))
            .unwrap()
            .clone();
        app.seq = 1 + store
            .rows
            .iter()
            .filter(|r| r.tag == app.tag)
            .map(|r| r.seq)
            .max()
            .unwrap();
        app.node.node = ExprNode::App {
            function: n("head"),
            argument: n("pred"),
        };
        copy.rule = "red-nat-succ".into();
        copy.fields
            .insert("e".into(), copy.fields["e_prime"].clone());
        copy.fields.insert(
            "e_prime".into(),
            Field::Integer(app.id(store.providers).unwrap()),
        );
        copy.fields.remove("a");
        copy.fields.remove("premise_1_rank");
        store.rows.push(app);
        cert.rules.push(copy);
    }
}

#[test]
fn every_primitive_rule_accepts_the_pinned_lean_declaration() {
    let mut lits = fixture::arithmetic(
        include_str!("../../../tests/lean/LiteralAdmission.ndjson"),
        &[
            "LiteralIndex",
            "LiteralIndex.zero",
            "LiteralIndex.carry",
            "LiteralIndex.large",
            "LiteralIndex.rec",
            "StringIndex",
            "StringIndex.empty",
            "StringIndex.international",
            "StringIndex.rec",
            "computedLiteralIndex",
            "literalZeroIndex",
            "literalSuccessorIndex",
            "literalBleTrue",
            "literalBleFalse",
        ],
    );
    complete_literal_rules(&mut lits);
    let ops = fixture::arithmetic(
        include_str!("../../../tests/lean/NatArithmetic.ndjson"),
        &[
            "literalBeqTrue",
            "literalBeqFalse",
            "pinBeqGreater",
            "literalSub",
            "literalSubTrunc",
            "literalMul",
            "literalDiv",
            "literalMod",
            "pinDivZero",
            "pinModZero",
            "pinGcdLeft",
            "pinGcdRight",
            "literalPow",
            "pinPowBase",
            "literalLand",
            "literalLor",
            "literalXor",
            "literalShiftL",
            "literalShiftR",
            "pinShiftLeftZero",
            "pinShiftRightZero",
        ],
    );
    let mut seen = BTreeSet::new();
    for cert in [&lits, &ops] {
        check(cert).unwrap();
        seen.extend(cert.rules.iter().map(|r| r.rule.as_str()));
    }
    for rule in &vlean_cert::schema::catalog().rules {
        let name = rule.rule.as_str();
        if name.starts_with("red-nat-")
            || matches!(
                name,
                "infer-nat" | "infer-string" | "check-nat" | "check-string"
            )
        {
            assert!(seen.contains(name), "missing primitive rule {name}");
        }
    }
}
