//! The kernel's `Nat` evaluation guards (`docs/rules.md` section 7.4).
use super::*;
use crate::air::Bus;
use nested::Mutations;
use std::collections::BTreeSet;

const GUARDS: &str = include_str!("../../../../tests/lean/NatGuards.ndjson");

fn rules(cert: &Certificate) -> BTreeSet<&str> {
    cert.rules.iter().map(|r| r.rule.as_str()).collect()
}

/// Declarations the kernel accepts, with the rules their certificates must use.
const CONTROLS: &[(&str, &[&str])] = &[
    (
        "addOne",
        &[
            "red-delta-nat-left",
            "stuck-fvar",
            "defeq-red-nat",
            "nat-safe-stuck",
        ],
    ),
    (
        "powSucc",
        &[
            "red-delta-nat-right",
            "stuck-succ",
            "defeq-app-nat",
            "nat-safe-red",
        ],
    ),
    ("axiomAdd", &["red-delta-nat-left", "stuck-const"]),
    ("recAdd", &["red-delta-nat-left", "stuck-rec"]),
    ("projAdd", &["red-delta-nat-left", "stuck-proj"]),
    ("lengthCons", &["defeq-app-nat", "stuck-rec", "stuck-proj"]),
    (
        "iotaSucc",
        &[
            "red-iota-succ",
            "nat-safe-stuck",
            "stuck-succ",
            "stuck-const",
        ],
    ),
    (
        "smallGuard",
        &["red-nat-pow", "red-nat-add", "defeq-red-nat"],
    ),
    ("bigPower", &[]),
    ("bigPowerRefl", &[]),
];

#[test]
fn kernel_accepted_primitive_unfoldings_have_honest_certificates() {
    let m = Mutations::new();
    for &(name, expected) in CONTROLS {
        let cert = emit(GUARDS, &[name]);
        vlean_refcheck::check(&cert).unwrap_or_else(|e| panic!("{name}: {e}"));
        m.honest(&cert);
        let used = rules(&cert);
        for rule in expected {
            assert!(used.contains(rule), "{name} does not use {rule}: {used:?}");
        }
    }
}

#[test]
fn successor_iota_instantiates_a_polymorphic_motive() {
    let cert = emit(GUARDS, &["iotaSuccPoly"]);
    vlean_refcheck::check(&cert).unwrap();
    Mutations::new().honest(&cert);
    let iota = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-iota-succ")
        .expect("the successor major must carry NatSafe evidence");
    let rhs = number(iota, "rhs");
    let shifted = number(iota, "rhs_shifted");
    assert_ne!(rhs, shifted);
    assert!(cert.rules.iter().any(|r| {
        r.rule.starts_with("linsts-")
            && r.rule != "linsts-skip"
            && number(r, "e") == rhs
            && number(r, "e_prime") == shifted
            && number(r, "us") == number(iota, "us")
    }));
}

const COPIES: &str = include_str!("../../../../tests/lean/NatGuardCopies.ndjson");

/// Admit the declarations of `source` other than `exclude`, then rename each copy
/// `Nat.<op>X` to `Nat.<op>`. The renamed slots have the genuine addresses, so K classifies
/// them as the primitives.
pub(super) fn genuine(source: &str, copies: &[&str], exclude: &[&str]) -> Certificate {
    let export = copies.iter().fold(source.to_string(), |text, copy| {
        text.replace(
            &format!("\"str\":\"{copy}X\""),
            &format!("\"str\":\"{copy}\""),
        )
    });
    let mut genuine = vlean_import::Import::new();
    genuine.read(Cursor::new(&export)).unwrap();
    let mut copy = vlean_import::Import::new();
    copy.read(Cursor::new(source)).unwrap();
    let names: Vec<_> = copy
        .decls
        .iter()
        .map(|d| copy.name_string(d.name))
        .filter(|name| !exclude.contains(&name.as_str()))
        .collect();
    let mut cert = emit(
        source,
        &names.iter().map(String::as_str).collect::<Vec<_>>(),
    );
    assert!(cert.imports.is_empty());
    for (old, new) in copy.decls.clone().into_iter().zip(genuine.decls.clone()) {
        if exclude.contains(&copy.name_string(old.name).as_str()) {
            continue;
        }
        let old = hash::to_u32s(&copy.name_digest(old.name));
        let parts = genuine.name_parts(new.name);
        let new = hash::to_u32s(&genuine.name_digest(new.name));
        if old != new {
            let slot = &mut cert
                .slots
                .rows
                .iter_mut()
                .find(|r| r.node.name == old)
                .unwrap()
                .node;
            slot.name = new;
            slot.name_components = parts
                .into_iter()
                .map(|p| match p {
                    hash::NamePart::Num(n) => vlean_cert::NameComponent::Num(n),
                    hash::NamePart::Str(s) => vlean_cert::NameComponent::Str(s),
                })
                .collect();
        }
    }
    cert.rules.retain(|r| r.rule != "digest");
    cert
}

fn refused(cert: &Certificate, reason: &str) {
    let error = vlean_refcheck::check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "{reason}: {error}");
}

#[test]
fn renamed_copies_have_the_pinned_primitive_addresses() {
    let export = ["add", "mul", "pow"]
        .iter()
        .fold(COPIES.to_string(), |text, op| {
            text.replace(&format!("\"str\":\"{op}X\""), &format!("\"str\":\"{op}\""))
        });
    let mut import = vlean_import::Import::new();
    import.read(Cursor::new(&export)).unwrap();
    for (name, address) in [
        ("Nat.add", hash::nat_add_address()),
        ("Nat.mul", hash::nat_mul_address()),
        ("Nat.pow", hash::nat_pow_address()),
    ] {
        let decl = import
            .decls
            .iter()
            .find(|d| import.name_string(d.name) == name)
            .unwrap();
        assert_eq!(decl.address, address, "{name}");
    }
}

const OPS: &[&str] = &["add", "mul", "pow"];
const GUARDED: [&str; 3] = ["natGuard", "natGuardValue", "myPowGuard"];

/// The certificate of one guard declaration of `COPIES` with the genuine primitives.
fn guard_certificate(name: &str) -> Certificate {
    let others: Vec<_> = GUARDED.into_iter().filter(|&n| n != name).collect();
    genuine(COPIES, OPS, &others)
}

/// `Nat.add (Nat.pow 2 5000000000) 0 = Nat.pow 2 5000000000`, as a theorem and as a
/// definition's value. Lean refuses to evaluate the power. The honest certificate of the copy
/// unfolds the addition by `red-delta`, which the genuine `Nat.add` does not allow, and
/// relates the power to the other side without evidence.
#[test]
fn unfolding_a_pinned_primitive_past_a_guard_is_rejected() {
    let m = Mutations::new();
    for name in ["natGuard", "natGuardValue"] {
        let cert = guard_certificate(name);
        let delta = cert
            .rules
            .iter()
            .filter(|r| r.rule == "red-delta")
            .filter(|r| {
                cert.slots.rows[number(r, "c") as usize]
                    .node
                    .name_components
                    == ["Nat", "add"].map(|c| vlean_cert::NameComponent::Str(c.into()))
            })
            .count();
        assert!(delta > 0, "{name} unfolds Nat.add");
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(
            error.contains("a pinned Nat primitive unfolds only through red-delta-nat")
                || error.contains("reduction beside a primitive application"),
            "{name}: {error}"
        );
        let traces = m.traces(&cert);
        // The unfolding finds no class-0 slot, and the comparison beside the power has no
        // evaluation evidence.
        m.reject(&traces, nested::Expect::Bus(Bus::NatOp), name);
        m.reject(&traces, nested::Expect::Air("defeq-red"), name);
    }
}

/// `Nat.pow 2 5000000000 = myPow 2 5000000000` with `myPow := Nat.pow`. The kernel's lazy delta
/// evaluates the closed power before it unfolds `myPow`. The certificate unfolds `myPow` and
/// compares by identity, which `defeq-red` no longer allows beside a primitive application.
#[test]
fn reducing_beside_a_guarded_application_is_rejected() {
    let m = Mutations::new();
    let cert = guard_certificate("myPowGuard");
    refused(
        &cert,
        "reduction beside a primitive application needs evaluation evidence",
    );
    let traces = m.traces(&cert);
    assert_eq!(
        m.failing_airs(&traces),
        BTreeSet::from(["defeq-red".to_string()])
    );
    assert!(m.unbalanced_buses(&traces).is_empty());
    m.reject(&traces, nested::Expect::Air("defeq-red"), "myPowGuard");
}

fn honest(name: &str) -> Certificate {
    let cert = emit(GUARDS, &[name]);
    vlean_refcheck::check(&cert).unwrap();
    cert
}

/// `Nat.rec 0 (fun _ _ => 1) (Nat.succ guardAxiom) = 1`: the kernel's `whnf` of the major
/// evaluates the successor, so iota needs `NatSafe` of it. Plain `red-iota` takes a successor
/// constructor only from a literal major.
#[test]
fn iota_on_a_successor_major_needs_evaluation_evidence() {
    let m = Mutations::new();
    let cert = honest("iotaSucc");
    m.honest(&cert);
    let mut bad = cert.clone();
    let row = bad
        .rules
        .iter_mut()
        .find(|r| r.rule == "red-iota-succ")
        .unwrap();
    row.rule = "red-iota".into();
    row.fields.remove("major_safe");
    row.fields.remove("premise_2_rank");
    refused(&bad, "iota on a Nat.succ major needs evaluation evidence");
    let traces = m.traces(&bad);
    m.reject(&traces, nested::Expect::Air("red-iota"), "iotaSucc");
}

/// Congruence beside `Nat.pow 2 (Nat.succ n)` needs evidence for each primitive subject.
#[test]
fn congruence_on_a_primitive_application_needs_evaluation_evidence() {
    let m = Mutations::new();
    let cert = honest("powSucc");
    let row = cert
        .rules
        .iter()
        .find(|r| r.rule == "defeq-app-nat")
        .unwrap()
        .clone();
    let (side, index) = if number(&row, "a_safe") != number(&row, "a") {
        ("a", 2)
    } else {
        ("b", 3)
    };
    // Dropping the evidence of a primitive subject breaks the presence constraint.
    let mut missing = cert.clone();
    let target = missing
        .rules
        .iter_mut()
        .find(|r| r.fields == row.fields)
        .unwrap();
    target
        .fields
        .insert(format!("{side}_safe"), row.fields[side].clone());
    target.fields.remove(&format!("premise_{index}_rank"));
    refused(&missing, "primitive application needs evaluation evidence");
    let traces = m.traces(&missing);
    m.reject(
        &traces,
        nested::Expect::Air("group-evaluation-guards"),
        "defeq-app-nat",
    );
    // Plain congruence on the same subjects is excluded.
    let mut plain = cert.clone();
    let target = plain
        .rules
        .iter_mut()
        .find(|r| r.fields == row.fields)
        .unwrap();
    target.rule = "defeq-app".into();
    for key in ["a_safe", "b_safe", "premise_2_rank", "premise_3_rank"] {
        target.fields.remove(key);
    }
    refused(
        &plain,
        "congruence on a primitive application needs evaluation evidence",
    );
    let traces = m.traces(&plain);
    m.reject(&traces, nested::Expect::Air("defeq-app"), "defeq-app");
}

/// The count guard: an exponent below 2^32 passes for base one, 2^32 does not.
#[test]
fn power_exponent_at_the_count_guard_is_rejected() {
    let m = Mutations::new();
    let cert = honest("powBaseMax");
    m.honest(&cert);
    let row = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-pow-base")
        .unwrap()
        .clone();
    assert_eq!((number(&row, "lo"), number(&row, "hi")), (0xff_ffff, 0xff));
    let mut bad = cert.clone();
    let exponent = negative_nat_certificates::add_nat(&mut bad, vec![0, 256]);
    let store = &mut bad.stores.expressions;
    let mut app = store
        .rows
        .iter()
        .find(|r| r.id(store.providers) == Some(number(&row, "e")))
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
        function: number(&row, "f"),
        argument: exponent,
    };
    let e = app.id(store.providers).unwrap();
    store.rows.push(app);
    let mut invalid = row.clone();
    for (key, value) in [
        ("e", e),
        ("b", exponent),
        ("B", exponent),
        ("b_whnf", exponent),
        ("lo", 0),
        ("hi", 256),
    ] {
        invalid.fields.insert(key.into(), Field::Integer(value));
    }
    bad.rules.push(invalid);
    refused(&bad, "pow exponent out of range");
    // The high exponent digit must be below 256: its range check has no provider.
    let traces = m.traces(&bad);
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(
        m.unbalanced_buses(&traces),
        BTreeSet::from([Bus::Range12.index()])
    );
    reject_trace(&m.engine, &m.circuit, &traces, "exponent 2^32");
    // A zero shifted by any count is zero.
    let shift = honest("shiftZeroHuge");
    m.honest(&shift);
    assert!(rules(&shift).contains("red-nat-shift-left-zero"));
}

/// `Nat.div 3 Nat.zero = 0`: the operand `Nat.zero` reduces to itself, which the literal 0
/// reduces to. An equality `DefEq(Nat.zero, 0)` no longer stands in for that reduction.
#[test]
fn operands_reach_their_literal_by_reduction_not_equality() {
    let m = Mutations::new();
    let mut cert = emit(NAT_ARITHMETIC, &["pinDivZero"]);
    vlean_refcheck::check(&cert).unwrap();
    let row = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-div-zero")
        .unwrap()
        .clone();
    let (zero, literal) = (number(&row, "b"), number(&row, "B"));
    assert_eq!(number(&row, "b_whnf"), zero);
    let expansion = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-zero" && number(r, "e") == literal)
        .unwrap()
        .rank
        .unwrap();
    let top = cert.rules.iter().filter_map(|r| r.rank).max().unwrap();
    let integer = |pairs: &[(&str, u64)]| {
        pairs
            .iter()
            .map(|&(k, v)| (k.to_string(), Field::Integer(v)))
            .collect()
    };
    cert.rules.push(RuleInstance {
        rule: "defeq-red".into(),
        fields: integer(&[
            ("a", literal),
            ("a_prime", zero),
            ("b", zero),
            ("premise_0_rank", expansion),
        ]),
        rank: Some(top + 1),
    });
    cert.rules.push(RuleInstance {
        rule: "defeq-symm".into(),
        fields: integer(&[("a", zero), ("b", literal), ("premise_0_rank", top + 1)]),
        rank: Some(top + 2),
    });
    vlean_refcheck::check(&cert).unwrap();
    let mut invalid = row.clone();
    invalid
        .fields
        .insert("b_whnf".into(), Field::Integer(literal));
    invalid.fields.remove("premise_4_rank");
    invalid
        .fields
        .insert("premise_1_rank".into(), Field::Integer(top + 2));
    invalid.rank = Some(top + 3);
    cert.rules.push(invalid);
    refused(&cert, "missing ranked premise 1 Red");
    let traces = m.traces(&cert);
    assert!(m.failing_airs(&traces).is_empty());
    assert_eq!(
        m.unbalanced_buses(&traces),
        BTreeSet::from([Bus::Red.index()])
    );
    reject_trace(&m.engine, &m.circuit, &traces, "operand by equality");
}
