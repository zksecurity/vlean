//! The `PrivateFamilyUse` accounting between a private family seal and the nested seal that
//! consumes it (`docs/rules.md` sections 9.2 and 9.3).
use super::*;
use nested::{Expect, Mutations};
use std::collections::BTreeSet;

const ROSE: &[&str] = &["Rose", "Rose.leaf", "Rose.node", "Rose.rec", "Rose.rec_1"];
const TWINS: &str = include_str!("../../../../../tests/lean/NestedTwins.ndjson");

fn rows_of(cert: &Certificate, rule: &str) -> Vec<usize> {
    (0..cert.rules.len())
        .filter(|&i| cert.rules[i].rule == rule)
        .collect()
}

fn only_private_family_use(m: &Mutations, traces: &Traces) -> bool {
    m.failing_airs(traces).is_empty()
        && m.unbalanced_buses(traces)
            == BTreeSet::from([vlean_circuit::air::Bus::PrivateFamilyUse.index()])
}

/// Two AIRs touch the bus, each with one interaction of weight one.
#[test]
fn private_family_use_has_one_provider_and_one_consumer() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let mut users = Vec::new();
    for (i, air) in vk.inner.per_air.iter().enumerate() {
        for x in &air.symbolic_constraints.interactions {
            if x.bus_index == vlean_circuit::air::Bus::PrivateFamilyUse.index() {
                assert_eq!((x.message.len(), x.count_weight), (2, 1));
                users.push(circuit.air_name(i).unwrap());
            }
        }
    }
    assert_eq!(users, ["group-admission", "group-nested-seal"]);
    for (rule, group) in [
        ("adm-family-block", "group-admission"),
        ("adm-nested-block", "group-nested-seal"),
    ] {
        let (air, _) = circuit.locate(rule).unwrap();
        assert_eq!(circuit.air_name(air), Some(group));
    }
}

/// Several nested blocks in one batch: two of the same shape, one whose container is not a
/// nested occurrence, and one nesting through a nested type of the same batch. Each nested
/// seal consumes a private family of its own.
#[test]
fn nested_blocks_of_one_batch_use_separate_private_families() {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(TWINS)).unwrap();
    let roots = ["Rose", "TwinA", "TwinB", "Outer", "UsesRose"];
    let members = nested::nested_members(&importer, &roots);
    let names: Vec<&str> = members.iter().map(String::as_str).collect();
    assert!(names.contains(&"TwinB.rec_1") && names.contains(&"UsesRose.rec_2"));
    let cert = emit(TWINS, &names);
    let checked = vlean_refcheck::check(&cert).unwrap();
    assert_eq!(checked.exports.len(), names.len());
    let m = Mutations::new();
    m.honest(&cert);
    let provided: BTreeSet<_> = rows_of(&cert, "adm-family-block")
        .into_iter()
        .map(|i| (number(&cert.rules[i], "block"), cert.rules[i].rank.unwrap()))
        .collect();
    let consumed: BTreeSet<_> = rows_of(&cert, "adm-nested-block")
        .into_iter()
        .map(|i| {
            (
                number(&cert.rules[i], "shadows"),
                number(&cert.rules[i], "private_rank"),
            )
        })
        .collect();
    assert_eq!(consumed.len(), roots.len());
    assert_eq!(provided, consumed);
}

/// The message leaves the family seal exactly when the seal row is private, and the seal's
/// flag is the one its member rows read from the slot store.
#[test]
fn private_family_message_follows_the_seal_flag() {
    let m = Mutations::new();
    let rose = emit(nested::NESTED, ROSE);
    m.honest(&rose);
    let flag = |cert: &Certificate, value: F| {
        vlean_prove::kernel::witness::build_with(&m.circuit, cert, &m.vk, |rows, _, _| {
            for row in rows.get_mut("adm-family-block").unwrap() {
                row.insert("private".into(), value);
            }
        })
        .unwrap()
        .0
    };
    // A private family whose seal row claims to be public sends nothing.
    let silent = flag(&rose, F::ZERO);
    assert!(m.failing_airs(&silent).is_empty());
    for bus in [
        vlean_circuit::air::Bus::PrivateFamilyUse,
        vlean_circuit::air::Bus::FamilyGroup,
        vlean_circuit::air::Bus::FamilySeal,
    ] {
        m.reject(&silent, Expect::Bus(bus), "private seal marked public");
    }
    // A public family whose seal row claims to be private sends a message nobody consumes.
    let public = emit(
        INDUCTIVES,
        &["BranchPair", "BranchPair.node", "BranchPair.rec"],
    );
    m.honest(&public);
    let loud = flag(&public, F::ONE);
    assert!(m.failing_airs(&loud).is_empty());
    for bus in [
        vlean_circuit::air::Bus::PrivateFamilyUse,
        vlean_circuit::air::Bus::FamilyGroup,
    ] {
        m.reject(&loud, Expect::Bus(bus), "public seal marked private");
    }
}

/// Without its nested seal the private family is left over, and a second copy of the seal
/// row is one message too many.
#[test]
fn private_family_seal_and_nested_seal_are_paired() {
    let m = Mutations::new();
    let rose = emit(nested::NESTED, ROSE);
    let honest = m.honest(&rose);

    let mut unsealed = honest.clone();
    remove_rule_rows(&m.circuit, &mut unsealed, "adm-nested-block");
    m.reject(
        &unsealed,
        Expect::Bus(vlean_circuit::air::Bus::PrivateFamilyUse),
        "no nested seal",
    );

    let duplicate = |with_members: bool| {
        vlean_prove::kernel::witness::build_with(&m.circuit, &rose, &m.vk, |rows, _, _| {
            let seal = rows["adm-family-block"]
                .iter()
                .find(|row| row.get("private").copied() == Some(F::ONE))
                .unwrap()
                .clone();
            let block = seal["block"];
            rows.get_mut("adm-family-block").unwrap().push(seal);
            if with_members {
                let members: Vec<_> = rows["adm-family"]
                    .iter()
                    .filter(|row| row["block"] == block)
                    .cloned()
                    .collect();
                assert!(!members.is_empty());
                rows.get_mut("adm-family").unwrap().extend(members);
            }
        })
        .unwrap()
        .0
    };
    let seal_only = duplicate(false);
    m.reject(
        &seal_only,
        Expect::Bus(vlean_circuit::air::Bus::FamilyGroupChain),
        "second private seal",
    );
    m.reject(
        &seal_only,
        Expect::Bus(vlean_circuit::air::Bus::PrivateFamilyUse),
        "second private seal",
    );
    // With the member rows repeated as well, every constraint holds and every other bus
    // balances: this bus alone refuses a private family sealed twice for one nested seal.
    let family = duplicate(true);
    assert!(only_private_family_use(&m, &family));
    m.reject(
        &family,
        Expect::Bus(vlean_circuit::air::Bus::PrivateFamilyUse),
        "private family sealed twice",
    );
    // The reference checker refuses the repeated seal row on its own.
    let mut repeated = rose.clone();
    let seal = rows_of(&rose, "adm-family-block")[0];
    repeated.rules.push(rose.rules[seal].clone());
    let error = vlean_refcheck::check(&repeated).unwrap_err().to_string();
    assert!(error.contains("duplicate inductive completion"), "{error}");
}

/// The nested seal's key is the one its `NestedMaps` premise authenticates.
#[test]
fn nested_seal_cannot_name_another_private_family() {
    let m = Mutations::new();
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(TWINS)).unwrap();
    let members = nested::nested_members(&importer, &["TwinA", "TwinB"]);
    let names: Vec<&str> = members.iter().map(String::as_str).collect();
    let cert = emit(TWINS, &names);
    m.honest(&cert);
    let seals = rows_of(&cert, "adm-nested-block");
    assert_eq!(seals.len(), 2);
    let mut shared = cert.clone();
    for field in ["shadows", "private_rank"] {
        let value = number(&cert.rules[seals[0]], field);
        *shared.rules[seals[1]].fields.get_mut(field).unwrap() = Field::Integer(value);
    }
    let error = vlean_refcheck::check(&shared).unwrap_err().to_string();
    assert!(error.contains("NestedMaps"), "{error}");
    let traces = m.traces(&shared);
    for bus in [
        vlean_circuit::air::Bus::NestedMaps,
        vlean_circuit::air::Bus::PrivateFamilyUse,
    ] {
        m.reject(&traces, Expect::Bus(bus), "seal names the other family");
    }
}
