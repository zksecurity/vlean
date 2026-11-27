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
    ("addOne", &["red-delta-nat-left", "stuck-fvar"]),
    (
        "powSucc",
        &["red-delta-nat-right", "stuck-succ", "stuck-fvar"],
    ),
    ("axiomAdd", &["red-delta-nat-left", "stuck-const"]),
    ("recAdd", &["red-delta-nat-left", "stuck-rec", "stuck-fvar"]),
    (
        "projAdd",
        &["red-delta-nat-left", "stuck-proj", "stuck-fvar"],
    ),
    ("lengthCons", &[]),
    ("iotaSucc", &[]),
    ("smallGuard", &["red-nat-pow", "red-nat-add"]),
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

const COPIES: &str = include_str!("../../../../tests/lean/NatGuardCopies.ndjson");

/// Admit every declaration of `source`, then rename each copy `Nat.<op>X` to `Nat.<op>`.
/// The renamed slots have the genuine addresses, so K classifies them as the primitives.
pub(super) fn genuine(source: &str, copies: &[&str]) -> Certificate {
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
        .collect();
    let mut cert = emit(
        source,
        &names.iter().map(String::as_str).collect::<Vec<_>>(),
    );
    assert!(cert.imports.is_empty());
    for (old, new) in copy.decls.clone().into_iter().zip(genuine.decls.clone()) {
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

/// `Nat.add (Nat.pow 2 5000000000) 0 = Nat.pow 2 5000000000`, as a theorem and as a
/// definition's value. Lean refuses to evaluate the power. The honest certificate of the copy
/// unfolds the addition by `red-delta`, which the genuine `Nat.add` does not allow.
#[test]
fn unfolding_a_pinned_primitive_past_a_guard_is_rejected() {
    let m = Mutations::new();
    let cert = genuine(COPIES, &["add", "mul", "pow"]);
    refused(
        &cert,
        "a pinned Nat primitive unfolds only through red-delta-nat",
    );
    let traces = m.traces(&cert);
    m.reject(&traces, nested::Expect::Bus(Bus::NatOp), "red-delta");
    assert_eq!(
        m.unbalanced_buses(&traces),
        BTreeSet::from([Bus::NatOp.index()])
    );
    assert!(m.failing_airs(&traces).is_empty());
}
