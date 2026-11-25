//! Arithmetic witnesses with authenticated digits and deliberately false conclusions.
use super::*;
use crate::air::Bus;
use nested::Mutations;
use num_bigint::BigUint;
use std::collections::BTreeSet;

const BASE: u64 = 1 << 24;

fn digits_of(v: u64) -> Vec<u32> {
    let mut d = Vec::new();
    let mut v = v;
    while v > 0 {
        d.push((v % BASE) as u32);
        v /= BASE;
    }
    d
}

/// Add a literal row with these digits (a fresh id even if the value already exists).
fn add_nat(cert: &mut Certificate, digits: Vec<u32>) -> u64 {
    let store = &mut cert.stores.expressions;
    let mut row = store
        .rows
        .iter()
        .find(|r| matches!(r.node.node, ExprNode::Nat { .. }))
        .unwrap()
        .clone();
    row.seq = 1 + store
        .rows
        .iter()
        .filter(|r| r.tag == row.tag)
        .map(|r| r.seq)
        .max()
        .unwrap();
    row.node.node = ExprNode::Nat { digits };
    let id = row.id(store.providers).unwrap();
    store.rows.push(row);
    id
}

fn row(rule: &str, fields: &[(&str, u64)]) -> RuleInstance {
    RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|(k, v)| (k.to_string(), Field::Integer(*v)))
            .collect(),
        rank: None,
    }
}

/// Open every digit, including the claimed result, using carries computed from the addends.
fn add_chain(rows: &mut Vec<RuleInstance>, ids: [u64; 3], vals: [u64; 3]) {
    let [a, b, s] = ids;
    let d = vals.map(digits_of);
    let len = d.iter().map(|x| x.len()).max().unwrap();
    rows.push(row("nat-add-nil", &[("a", a), ("b", b), ("sum", s)]));
    let mut carry = 0u64;
    for i in 0..len {
        let g = |x: &Vec<u32>| u64::from(x.get(i).copied().unwrap_or(0));
        let (da, db, ds) = (g(&d[0]), g(&d[1]), g(&d[2]));
        let next = (da + db + carry) / BASE;
        rows.push(row(
            "nat-add-snoc",
            &[
                ("a", a),
                ("b", b),
                ("sum", s),
                ("i", i as u64),
                ("carry", carry),
                ("next", next),
                ("da", da),
                ("db", db),
                ("ds", ds),
            ],
        ));
        carry = next;
    }
}

/// One-row product of single-digit literals with an honest limb split.
fn small_product(ids: [u64; 3], da: u64, db: u64) -> RuleInstance {
    let h = 4096;
    let (al, ah, bl, bh) = (da % h, da / h, db % h, db / h);
    let cross = al * bh + ah * bl;
    row(
        "nat-product-small",
        &[
            ("a", ids[0]),
            ("b", ids[1]),
            ("v", ids[2]),
            ("al", al),
            ("ah", ah),
            ("bl", bl),
            ("bh", bh),
            ("cross_lo", cross % h),
            ("cross_hi", cross / h),
            ("bridge", 0),
            ("da", da),
            ("db", db),
            ("dv", da * db),
        ],
    )
}

fn rejected(
    m: &Mutations,
    cert: &Certificate,
    reason: &str,
    failed_air: Option<&str>,
    range: bool,
) {
    let error = vlean_refcheck::check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "{reason}: {error}");
    let traces = m.traces(cert);
    let failures = m.failing_airs(&traces);
    let buses = m.unbalanced_buses(&traces);
    assert_eq!(
        failures,
        failed_air.into_iter().map(String::from).collect(),
        "{reason}"
    );
    let expected = if range {
        BTreeSet::from([Bus::Range12.index()])
    } else {
        BTreeSet::new()
    };
    assert_eq!(buses, expected, "{reason}");
    reject_trace(&m.engine, &m.circuit, &traces, reason);
}

fn zero_power_cycle() -> Certificate {
    let two = BigUint::from(2u32);
    let zero = BigUint::default();
    let one = BigUint::from(1u32);
    let cert = emit(
        &arithmetic_fixture(&[(211, &two), (7, &zero), (18619893262512571, &one)]),
        &["literalPow"],
    );
    let pow = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-pow")
        .unwrap()
        .clone();
    vlean_refcheck::check(&cert).unwrap();
    let mut bad = cert.clone();
    let z = add_nat(&mut bad, vec![]);
    let a = number(&pow, "A");
    bad.rules.push(small_product([z, z, z], 0, 0));
    bad.rules.push(row(
        "nat-power-even",
        &[
            ("a", a),
            ("u", z),
            ("v", z),
            ("lo", 0),
            ("hi", 0),
            ("prev_lo", 0),
            ("prev_hi", 0),
            ("carry", 0),
        ],
    ));
    let mut invalid = pow.clone();
    invalid.fields.insert("e_prime".into(), Field::Integer(z));
    bad.rules.push(invalid);
    bad
}

#[test]
fn even_power_prefix_requires_a_positive_exponent() {
    rejected(
        &Mutations::new(),
        &zero_power_cycle(),
        "invalid binary exponent prefix",
        None,
        true,
    );
}

#[test]
fn odd_power_prefix_requires_a_positive_exponent() {
    let m = Mutations::new();
    let mut bad = zero_power_cycle();
    bad.rules.pop();
    let mut odd = bad.rules.pop().unwrap();
    let z = number(&odd, "u");
    let a = number(&odd, "a");
    odd.rule = "nat-power-odd".into();
    odd.fields.insert("sq".into(), Field::Integer(z));
    bad.rules.push(small_product([z, a, z], 0, 2));
    bad.rules.push(odd);
    // The odd parity equation also excludes zero independently of the positive-prefix guard.
    rejected(
        &m,
        &bad,
        "invalid binary exponent prefix",
        Some("group-natural-product"),
        true,
    );
}

#[test]
fn euclidean_remainder_is_strictly_less_than_the_divisor() {
    let m = Mutations::new();
    let v = |x: u64| BigUint::from(x);
    let fixture = arithmetic_fixture(&[
        (560002100002, &v(6)),
        (700001, &v(2)),
        (800001, &v(3)),
        (600001, &v(0)),
    ]);
    for (theorem, rule) in [("literalDiv", "red-nat-div"), ("literalMod", "red-nat-mod")] {
        let cert = emit(&fixture, &[theorem]);
        vlean_refcheck::check(&cert).unwrap();
        let div = cert.rules.iter().find(|r| r.rule == rule).unwrap().clone();
        let (a, b) = (number(&div, "A"), number(&div, "B"));
        let mut bad = cert.clone();
        let q = add_nat(&mut bad, digits_of(2));
        let rem = add_nat(&mut bad, digits_of(2));
        let product = add_nat(&mut bad, digits_of(4));
        let gap = add_nat(&mut bad, vec![]);
        bad.rules.push(small_product([b, q, product], 2, 2));
        add_chain(&mut bad.rules, [product, rem, a], [4, 2, 6]);
        add_chain(&mut bad.rules, [rem, gap, b], [2, 0, 2]);
        let mut invalid = div.clone();
        for (k, id) in [
            ("q", q),
            ("rem", rem),
            ("product", product),
            ("gap", gap),
            ("e_prime", if rule == "red-nat-div" { q } else { rem }),
        ] {
            invalid.fields.insert(k.into(), Field::Integer(id));
        }
        bad.rules.push(invalid);
        rejected(&m, &bad, "strict remainder bound required", None, true);
    }
}

#[test]
fn equal_values_at_distinct_ids_cannot_compare_less() {
    let m = Mutations::new();
    let cert = emit(NAT_ARITHMETIC, &["literalBeqFalse"]);
    let less = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-beq-less")
        .unwrap()
        .clone();
    let a = number(&less, "A");
    let mut bad = cert.clone();
    let dup = add_nat(&mut bad, digits_of(900001));
    let gap = add_nat(&mut bad, vec![]);
    add_chain(&mut bad.rules, [a, gap, dup], [900001, 0, 900001]);
    let store = &mut bad.stores.expressions;
    let mut app = store
        .rows
        .iter()
        .find(|r| r.id(store.providers) == Some(number(&less, "e")))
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
        function: number(&less, "f"),
        argument: dup,
    };
    let e = app.id(store.providers).unwrap();
    store.rows.push(app);
    let mut invalid = less.clone();
    for (k, id) in [("B", dup), ("gap", gap), ("b", dup), ("e", e)] {
        invalid.fields.insert(k.into(), Field::Integer(id));
    }
    invalid.fields.remove("premise_1_rank");
    bad.rules.push(invalid);
    rejected(
        &m,
        &bad,
        "false comparison requires a positive difference",
        None,
        true,
    );
}

#[test]
fn a_common_divisor_needs_a_bezout_identity() {
    let m = Mutations::new();
    let v = |x: u64| BigUint::from(x);
    let cert = emit(
        &arithmetic_fixture(&[(1800018, &v(12)), (2700027, &v(8)), (900009, &v(4))]),
        &["literalGcd"],
    );
    vlean_refcheck::check(&cert).unwrap();
    let gcd = cert
        .rules
        .iter()
        .find(|r| r.rule.starts_with("red-nat-gcd-"))
        .unwrap()
        .clone();
    let (a, b) = (number(&gcd, "A"), number(&gcd, "B"));
    let mut bad = cert.clone();
    // 2 divides 12 and 8, but 12*1 - 8*1 = 4. Open every
    // product honestly, including both sides of the false sum 8+2=12.
    let ids: Vec<u64> = [2, 6, 4, 1, 1, 12, 8]
        .into_iter()
        .map(|x| add_nat(&mut bad, digits_of(x)))
        .collect();
    let [g, x, y, u, vv, ua, vb] = ids[..] else {
        unreachable!()
    };
    bad.rules.push(small_product([g, x, a], 2, 6));
    bad.rules.push(small_product([g, y, b], 2, 4));
    bad.rules.push(small_product([u, a, ua], 1, 12));
    bad.rules.push(small_product([vv, b, vb], 1, 8));
    add_chain(&mut bad.rules, [vb, g, ua], [8, 2, 12]);
    let mut invalid = gcd.clone();
    invalid.rule = "red-nat-gcd-left".into();
    for (k, id) in [
        ("e_prime", g),
        ("x", x),
        ("y", y),
        ("u", u),
        ("v", vv),
        ("ua", ua),
        ("vb", vb),
    ] {
        invalid.fields.insert(k.into(), Field::Integer(id));
    }
    bad.rules.push(invalid);
    rejected(
        &m,
        &bad,
        "invalid natural addition digit or carry",
        Some("group-nat-add"),
        false,
    );
}

#[test]
fn a_product_must_hold_over_the_integers() {
    let m = Mutations::new();
    let v = |x: u64| BigUint::from(x);
    let fixture = arithmetic_fixture(&[
        (560002100002, &v(6)),
        (700001, &v(2)),
        (800001, &v(3)),
        (600001, &v(0)),
    ]);
    let cert = emit(&fixture, &["literalDiv"]);
    let mut bad = cert.clone();
    // The false digit is the residue of the square. These cross terms
    // satisfy the limb equations in BabyBear but exceed the integer bounds.
    let d = 16_776_788u64;
    assert_eq!(d * d % 2_013_265_921, 43_381);
    let x = add_nat(&mut bad, digits_of(d));
    let wrong = add_nat(&mut bad, digits_of(43381));
    let mut r = small_product([x, x, wrong], d, d);
    for (k, val) in [
        ("cross_lo", 264926006),
        ("cross_hi", 1996496896),
        ("dv", 43381),
        ("bridge", 0),
    ] {
        r.fields.insert(k.into(), Field::Integer(val));
    }
    bad.rules.push(r);
    rejected(&m, &bad, "certificate natural exceeds 28 bits", None, true);
}

// Use base one so the complete square-and-multiply chain at either boundary
// fits in a unit test. Both exponents go through the general power rule.
#[test]
fn power_word_budget_includes_the_endpoint() {
    let m = Mutations::new();
    for exponent in [BASE, BASE + 1] {
        let mut cert = emit(
            &arithmetic_fixture(&[
                (211, &1u32.into()),
                (7, &exponent.into()),
                (18619893262512571, &1u32.into()),
            ]),
            &["literalPow"],
        );
        let mut pow = cert
            .rules
            .iter()
            .find(|r| r.rule == "red-nat-pow-base")
            .unwrap()
            .clone();
        let a = number(&pow, "A");
        pow.rule = "red-nat-pow".into();
        pow.fields.remove("da");
        pow.fields.insert("words".into(), Field::Integer(1));
        assert_eq!(a, number(&pow, "e_prime"));
        cert.rules
            .push(row("nat-power-zero", &[("a", a), ("v", a)]));
        cert.rules.push(small_product([a, a, a], 1, 1));
        let mut k = exponent;
        while k > 0 {
            let prev = k / 2;
            let mut step = row(
                if k.is_multiple_of(2) {
                    "nat-power-even"
                } else {
                    "nat-power-odd"
                },
                &[
                    ("a", a),
                    ("u", a),
                    ("v", a),
                    ("lo", k % BASE),
                    ("hi", k / BASE),
                    ("prev_lo", prev % BASE),
                    ("prev_hi", prev / BASE),
                    ("carry", 2 * (prev % BASE) / BASE),
                ],
            );
            if !k.is_multiple_of(2) {
                step.fields.insert("sq".into(), Field::Integer(a));
            }
            cert.rules.push(step);
            k = prev;
        }
        cert.rules.push(pow);
        if exponent == BASE {
            vlean_refcheck::check(&cert).unwrap();
            m.honest(&cert);
        } else {
            rejected(&m, &cert, "power exceeds numeral budget", None, true);
        }
    }
}

#[test]
fn subtraction_and_product_check_the_arithmetic_of_opened_digits() {
    let m = Mutations::new();
    let fixture = arithmetic_fixture(&[
        (900003, &6u32.into()),
        (420001, &2u32.into()),
        (480002, &4u32.into()),
        (900001, &3u32.into()),
        (810003600003, &18u32.into()),
    ]);
    for (theorem, form, wrong, reason) in [
        (
            "literalSub",
            "sub",
            5,
            "invalid natural addition digit or carry",
        ),
        ("literalSubTrunc", "sub-trunc", 1, "expected truncated zero"),
        ("literalMul", "mul", 19, "invalid schoolbook limb product"),
    ] {
        let mut cert = emit(&fixture, &[theorem]);
        let mut root = cert
            .rules
            .iter()
            .find(|r| r.rule == format!("red-nat-{form}"))
            .unwrap()
            .clone();
        let result = add_nat(&mut cert, digits_of(wrong));
        let (a, b) = (number(&root, "A"), number(&root, "B"));
        match form {
            "sub" => add_chain(&mut cert.rules, [b, result, a], [2, wrong, 6]),
            "mul" => {
                let mut product = small_product([a, b, result], 6, 3);
                product.fields.insert("dv".into(), Field::Integer(wrong));
                cert.rules.push(product);
            }
            _ => {} // The honest proof of a positive gap remains valid.
        }
        root.fields.insert("e_prime".into(), Field::Integer(result));
        cert.rules.push(root);
        rejected(
            &m,
            &cert,
            reason,
            Some(match form {
                "sub" => "group-nat-add",
                "mul" => "group-natural-product",
                _ => "group-natural-difference",
            }),
            false,
        );
    }
}

#[test]
fn shift_and_bitwise_chains_check_the_opened_output_digit() {
    let m = Mutations::new();
    for (theorem, form, prefix, reason) in [
        (
            "literalShiftL",
            "shift-left",
            "nat-shift-",
            "invalid shifted digit",
        ),
        (
            "literalShiftR",
            "shift-right",
            "nat-shift-",
            "invalid shifted digit",
        ),
        (
            "literalLand",
            "land",
            "nat-logic-",
            "incorrect bitwise digit",
        ),
    ] {
        let mut cert = emit(NAT_ARITHMETIC, &[theorem]);
        let mut root = cert
            .rules
            .iter()
            .find(|r| r.rule == format!("red-nat-{form}"))
            .unwrap()
            .clone();
        let old = number(&root, "e_prime");
        let store = &cert.stores.expressions;
        let ExprNode::Nat { mut digits } = store
            .rows
            .iter()
            .find(|r| r.id(store.providers) == Some(old))
            .unwrap()
            .node
            .node
            .clone()
        else {
            unreachable!()
        };
        digits[0] ^= 1;
        let low = u64::from(digits[0]);
        let new = add_nat(&mut cert, digits);
        let mut chain: Vec<_> = cert
            .rules
            .iter()
            .filter(|r| r.rule.starts_with(prefix) && number(r, "v") == old)
            .cloned()
            .collect();
        assert!(chain.len() >= 2);
        for row in &mut chain {
            row.fields.insert("v".into(), Field::Integer(new));
            if row.fields.contains_key("i") && number(row, "i") == 0 {
                row.fields.insert("dv".into(), Field::Integer(low));
            }
        }
        cert.rules.extend(chain);
        root.fields.insert("e_prime".into(), Field::Integer(new));
        cert.rules.push(root);
        rejected(&m, &cert, reason, Some("group-nat-logic-shift"), false);
    }
}
