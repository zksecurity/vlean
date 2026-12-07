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
        for field in [
            "a",
            "a_whnf",
            "nat_zero",
            "premise_1_rank",
            "premise_2_rank",
            "premise_3_rank",
        ] {
            copy.fields.remove(field);
        }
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

#[test]
fn literal_typing_enforces_the_kernel_word_limit_in_both_modes() {
    let mut cert = fixture::arithmetic(
        include_str!("../../../tests/lean/NatArithmetic.ndjson"),
        &["pinDiv"],
    );
    let mut typing = cert
        .rules
        .iter()
        .find(|r| r.rule == "check-nat" || r.rule == "infer-nat")
        .unwrap()
        .clone();
    let store = &mut cert.stores.expressions;
    let mut literal = store
        .rows
        .iter()
        .find(|r| matches!(r.node.node, ExprNode::Nat { .. }))
        .unwrap()
        .clone();
    literal.seq = 1 + store
        .rows
        .iter()
        .filter(|r| r.tag == literal.tag)
        .map(|r| r.seq)
        .max()
        .unwrap();
    typing.fields.insert(
        "e".into(),
        Field::Integer(literal.id(store.providers).unwrap()),
    );
    // This detached literal exercises typing without hashing a 128 MiB value into an export.
    let bits = u64::from(vlean_hash::NAT_MAX_WORDS) * 64;
    let mut digits = vec![0; bits.div_ceil(24) as usize];
    let top = 1 << ((bits - 1) % 24);
    *digits.last_mut().unwrap() = top;
    literal.node.node = ExprNode::Nat { digits };
    store.rows.push(literal);
    cert.rules.push(typing);
    for mode in ["check-nat", "infer-nat"] {
        cert.rules.last_mut().unwrap().rule = mode.into();
        for (digit, allowed) in [(top, true), (top * 2, false)] {
            let ExprNode::Nat { digits } =
                &mut cert.stores.expressions.rows.last_mut().unwrap().node.node
            else {
                unreachable!()
            };
            *digits.last_mut().unwrap() = digit;
            let result = check(&cert);
            if allowed {
                result.unwrap();
            } else {
                assert!(result
                    .unwrap_err()
                    .to_string()
                    .contains(&format!("({mode}): Nat literal too large")));
            }
        }
    }
}
