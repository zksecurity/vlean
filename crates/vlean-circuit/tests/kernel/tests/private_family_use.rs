//! The `PrivateFamilyUse` message of a private family seal (`docs/rules.md` section 9.2). The
//! nested seal that consumed it is removed, so no private family can be sealed.
use super::*;
use nested::{Expect, Mutations};
use std::collections::BTreeSet;

/// One AIR touches the bus, with one interaction of weight one: the family seal's provider.
#[test]
fn private_family_use_has_one_provider_and_no_consumer() {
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
    assert_eq!(users, ["group-admission"]);
    let (air, _) = circuit.locate("adm-family-block").unwrap();
    assert_eq!(circuit.air_name(air), Some("group-admission"));
}

/// A family seal row that claims to be private sends a message that nothing consumes (the
/// other buses are the seal's public group and interface messages that it no longer sends).
#[test]
fn a_private_family_seal_is_never_balanced() {
    let m = Mutations::new();
    let public = emit(
        INDUCTIVES,
        &["BranchPair", "BranchPair.node", "BranchPair.rec"],
    );
    m.honest(&public);
    let private =
        vlean_prove::kernel::witness::build_with(&m.circuit, &public, &m.vk, |rows, _, _| {
            for row in rows.get_mut("adm-family-block").unwrap() {
                row.insert("private".into(), F::ONE);
            }
        })
        .unwrap()
        .0;
    assert!(m.failing_airs(&private).is_empty());
    assert_eq!(
        m.unbalanced_buses(&private),
        BTreeSet::from([
            vlean_circuit::air::Bus::PrivateFamilyUse.index(),
            vlean_circuit::air::Bus::FamilyGroup.index(),
            vlean_circuit::air::Bus::FamilyGroupChain.index(),
            vlean_circuit::air::Bus::InterfaceAdmission.index(),
        ])
    );
    for bus in [
        vlean_circuit::air::Bus::PrivateFamilyUse,
        vlean_circuit::air::Bus::FamilyGroup,
    ] {
        m.reject(&private, Expect::Bus(bus), "public seal marked private");
    }
}
