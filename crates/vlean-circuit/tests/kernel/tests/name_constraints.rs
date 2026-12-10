//! Name freshness, reserved pins and private families.
use super::*;
use nested::{Expect, Mutations};
use std::collections::{BTreeMap, BTreeSet};
use vlean_cert::SlotRole;

const QUOTIENT: &str = include_str!("../../../../../tests/lean/QuotientCases.ndjson");
const NESTED_NAMES: &str = include_str!("../../../../../tests/lean/NestedNames.ndjson");

type SlotClass = (String, &'static str);

fn class(slot: &vlean_cert::Slot) -> SlotClass {
    let role = match slot.role {
        SlotRole::Imported => "imported",
        SlotRole::Admitted { .. } => "admitted",
        SlotRole::Private { .. } => "private",
    };
    (format!("{:?}", slot.kind), role)
}

/// The certificate with every admitted inductive, constructor and recursor slot marked private,
/// as a private family of an ordinary block, and those slots. Such a family is never balanced:
/// its seal's `PrivateFamilyUse` message has no consumer.
fn hide_block(cert: &Certificate) -> (Certificate, Vec<usize>) {
    let members: Vec<usize> = (0..cert.slots.rows.len())
        .filter(|&i| {
            let slot = &cert.slots.rows[i].node;
            matches!(slot.role, SlotRole::Admitted { .. })
                && matches!(
                    slot.kind,
                    SlotKind::Inductive | SlotKind::Constructor | SlotKind::Recursor
                )
        })
        .collect();
    let mut hidden = cert.clone();
    for &i in &members {
        let SlotRole::Admitted { rank } = hidden.slots.rows[i].node.role else {
            unreachable!()
        };
        hidden.slots.rows[i].node.role = SlotRole::Private { rank };
    }
    hidden.exports.retain(|e| !members.contains(&(*e as usize)));
    hidden.rules.retain(|row| row.rule != "digest");
    (hidden, members)
}

/// Give slot `b` the name of slot `a`, as a prover reusing a taken name would.
fn rename(cert: &Certificate, a: usize, b: usize) -> Certificate {
    let mut cert = cert.clone();
    let source = cert.slots.rows[a].node.clone();
    let target = &mut cert.slots.rows[b].node;
    target.name = source.name;
    target.name_components = source.name_components;
    cert.rules.retain(|row| row.rule != "digest");
    cert
}

fn names_reject(m: &Mutations, cert: &Certificate) -> Option<bool> {
    let traces = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        vlean_prove::kernel::witness::build(&m.circuit, cert, &m.vk)
    }));
    let Ok(Ok((traces, _))) = traces else {
        return None;
    };
    Some(m.failing_airs(&traces).contains("public-slot-names"))
}

/// The name AIR fails for public slot kind and role pairs in the fixtures.
#[test]
fn public_slot_kind_pairs_meet_the_name_order() {
    let m = Mutations::new();
    let sources: &[(&str, &[&str])] = &[
        (
            PHASE,
            &["polyId", "deltaId", "idProof", "useAxiom", "baseP"],
        ),
        (PHASE, &["throughDelta", "useAxiom"]),
        (
            INDUCTIVES,
            &[
                "SmallChoice",
                "SmallChoice.rec",
                "UniverseAlias",
                "computedValue",
            ],
        ),
        (NESTED, &["Rose.isBare", "Rose.node_nil_isBare"]),
        (NESTED, &["Rose.node_nil_isBare"]),
        // A mutual block (two admitted inductives and recursors) next to an admitted theorem
        // and definition. The pairs among these classes came from the nested `Rose` block.
        (
            INDUCTIVES,
            &[
                "LeftTree",
                "RightTree",
                "LeftTree.leaf",
                "LeftTree.branch",
                "RightTree.branch",
                "LeftTree.rec",
                "RightTree.rec",
                "UniverseAlias",
                "ProofPackage.witness",
            ],
        ),
        (
            QUOTIENT,
            &["quotIndMajor", "wrappedQuot", "quotLiftTail", "wrongQuot"],
        ),
        (
            QUOTIENT,
            &["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "wrappedQuot"],
        ),
        (NESTED_NAMES, &["NestedNameField.mk", "NestedNameSource"]),
        (NESTED_NAMES, &["NestedNameField.mk"]),
    ];
    let mut covered: BTreeMap<(SlotClass, SlotClass), bool> = BTreeMap::new();
    let mut unbuildable = 0;
    for (source, selected) in sources {
        let Ok(cert) = std::panic::catch_unwind(|| emit(source, selected)) else {
            eprintln!("could not emit {selected:?}");
            continue;
        };
        let public: Vec<usize> = (0..cert.slots.rows.len())
            .filter(|&i| !cert.slots.rows[i].node.role.is_private())
            .collect();
        for &a in &public {
            for &b in &public {
                if a == b {
                    continue;
                }
                let key = (
                    class(&cert.slots.rows[a].node),
                    class(&cert.slots.rows[b].node),
                );
                if covered.get(&key) == Some(&true) {
                    continue;
                }
                let mutated = rename(&cert, a, b);
                match names_reject(&m, &mutated) {
                    Some(rejected) => {
                        assert!(rejected, "{key:?} passed the name order");
                        assert!(vlean_refcheck::check(&mutated).is_err(), "{key:?}");
                        covered.insert(key, true);
                    }
                    None => unbuildable += 1,
                }
            }
        }
    }
    let kinds: BTreeSet<_> = covered.keys().map(|(a, _)| a.clone()).collect();
    eprintln!("classes: {kinds:?}");
    eprintln!(
        "pairs covered: {}, unbuildable mutations skipped: {unbuildable}",
        covered.len()
    );
    for a in &kinds {
        for b in &kinds {
            if !covered.contains_key(&(a.clone(), b.clone())) {
                eprintln!("not covered: {a:?} takes the name of {b:?}");
            }
        }
    }
    assert!(covered.len() >= 200, "lost kind-pair coverage");
}

fn names_rows(
    m: &Mutations,
    cert: &Certificate,
    edit: impl FnOnce(&mut Vec<vlean_prove::kernel::Inputs>, &mut Vec<vlean_prove::kernel::Inputs>),
) -> Traces {
    vlean_prove::kernel::witness::build_with(&m.circuit, cert, &m.vk, |rows, _, _| {
        let mut names = rows.remove("public-slot-names").unwrap_or_default();
        let mut slots = rows.remove("slot-store").unwrap();
        edit(&mut names, &mut slots);
        rows.insert("slot-store".into(), slots);
        if !names.is_empty() {
            rows.insert("public-slot-names".into(), names);
        }
    })
    .unwrap()
    .0
}

/// The prover's freedom in the name AIR and the slot store's private flag.
#[test]
fn name_rows_cannot_be_dropped_reordered_or_forged() {
    let m = Mutations::new();
    let cert = emit(PHASE, &["polyId", "deltaId", "useAxiom"]);
    m.honest(&cert);
    let count = cert.slots.rows.len();
    assert!(count >= 4);
    let honest = names_rows(&m, &cert, |names, _| assert_eq!(names.len(), count));
    assert!(m.failing_airs(&honest).is_empty() && m.unbalanced_buses(&honest).is_empty());

    let bus = || Expect::Bus(vlean_circuit::air::Bus::PublicSlotName);
    let air = || Expect::Air("public-slot-names");

    m.reject(
        &names_rows(&m, &cert, |n, _| drop(n.pop())),
        bus(),
        "omit the last name",
    );
    m.reject(
        &names_rows(&m, &cert, |n, _| drop(n.remove(0))),
        bus(),
        "omit the first name",
    );
    m.reject(
        &names_rows(&m, &cert, |n, _| n.clear()),
        bus(),
        "no name rows at all",
    );
    let range = || Expect::Bus(vlean_circuit::air::Bus::Range);
    m.reject(
        &names_rows(&m, &cert, |n, _| n.swap(0, 1)),
        range(),
        "names out of order",
    );
    m.reject(
        &names_rows(&m, &cert, |n, _| {
            let last = n.len() - 1;
            n.swap(0, last)
        }),
        range(),
        "first and last swapped",
    );
    // A row repeated: strictness fails and the bus is over-consumed.
    let repeated = names_rows(&m, &cert, |n, _| n.insert(1, n[1].clone()));
    m.reject(&repeated, air(), "a name consumed twice");
    m.reject(&repeated, bus(), "a name consumed twice");
    // A hole in the prefix: an invalid row followed by valid rows.
    let hole = names_rows(&m, &cert, |n, _| {
        n[1].insert("valid".into(), F::ZERO);
    });
    m.reject(&hole, air(), "valid row after an invalid row");
    m.reject(&hole, bus(), "valid row after an invalid row");
    // A digest other than the slot's, keeping the order.
    m.reject(
        &names_rows(&m, &cert, |n, _| {
            let last = n.len() - 1;
            let x = n[last]["name.7"];
            n[last].insert("name.7".into(), x + F::ONE);
        }),
        bus(),
        "a digest that is not the slot's name",
    );
    m.reject(
        &names_rows(&m, &cert, |n, _| {
            let a = n[0]["slot"];
            let b = n[1]["slot"];
            n[0].insert("slot".into(), b);
            n[1].insert("slot".into(), a);
        }),
        bus(),
        "names attached to other slots",
    );

    // The private flag on slots that are not admitted block members.
    for (i, row) in cert.slots.rows.iter().enumerate() {
        let traces = names_rows(&m, &cert, |n, s| {
            s[i].insert("private".into(), F::ONE);
            let id = s[i]["seq"];
            n.retain(|row| row["slot"] != id);
        });
        assert!(
            m.unbalanced_buses(&traces)
                .iter()
                .all(|&b| b != vlean_circuit::air::Bus::PublicSlotName.index()),
            "the name bus stays balanced once the row is dropped"
        );
        reject_trace(&m.engine, &m.circuit, &traces, "private flag");
        let buses = m.unbalanced_buses(&traces);
        let airs = m.failing_airs(&traces);
        eprintln!(
            "private flag on {:?}: airs {airs:?}, buses {buses:?}",
            class(&row.node)
        );
        assert!(
            airs.contains("slot-store")
                || buses.contains(&vlean_circuit::air::Bus::Range.index())
                || buses.contains(&vlean_circuit::air::Bus::Range12.index())
        );
    }
}

/// A clash the prover hides by sorting honestly: equal adjacent names.
#[test]
fn admitted_declaration_cannot_reuse_an_imported_dependency_name() {
    let m = Mutations::new();
    // deltaId's value refers to polyId: the second X := (first) X of the report.
    let cert = emit(PHASE, &["deltaId"]);
    m.honest(&cert);
    let find = |kind: SlotKind, imported: bool| {
        cert.slots
            .rows
            .iter()
            .position(|r| r.node.kind == kind && (r.node.role == SlotRole::Imported) == imported)
            .unwrap()
    };
    let (dependency, admitted) = (
        find(SlotKind::Definition, true),
        find(SlotKind::Definition, false),
    );
    let mut mutated = rename(&cert, dependency, admitted);
    assert_eq!(
        mutated.slots.rows[dependency].node.name,
        hash::to_u32s(&hash::name_str(&hash::name_anon(), "polyId").unwrap())
    );
    mutated.slots.rows[admitted].node.name_components =
        vec![vlean_cert::NameComponent::Str("polyId".into())];
    let error = vlean_refcheck::check(&mutated).unwrap_err().to_string();
    assert!(error.contains("duplicate public slot name"), "{error}");
    let traces = m.traces(&mutated);
    assert!(m.unbalanced_buses(&traces).is_empty());
    assert_eq!(
        m.failing_airs(&traces),
        ["public-slot-names".to_string()].into_iter().collect()
    );
    m.reject(&traces, Expect::Air("public-slot-names"), "X := X");
}

/// What a whole family marked private buys the prover.
#[test]
fn a_consistently_private_ordinary_family_is_refused() {
    let m = Mutations::new();
    let cert = emit(
        INDUCTIVES,
        &[
            "BranchPair",
            "BranchPair.node",
            "BranchPair.rec",
            "UniverseAlias",
        ],
    );
    m.honest(&cert);
    let (hidden, members) = hide_block(&cert);
    let ind = members
        .iter()
        .copied()
        .find(|&i| hidden.slots.rows[i].node.kind == SlotKind::Inductive)
        .unwrap();
    let def = (0..hidden.slots.rows.len())
        .find(|&i| {
            let slot = &hidden.slots.rows[i].node;
            slot.kind == SlotKind::Definition && matches!(slot.role, SlotRole::Admitted { .. })
        })
        .unwrap();
    let clash = rename(&hidden, ind, def);
    for cert in [&hidden, &clash] {
        let error = vlean_refcheck::check(cert).unwrap_err().to_string();
        assert!(
            error.contains("private family has no consuming nested admission"),
            "{error}"
        );
        let traces = m.traces(cert);
        assert!(m.failing_airs(&traces).is_empty());
        assert_eq!(
            m.unbalanced_buses(&traces),
            BTreeSet::from([vlean_circuit::air::Bus::PrivateFamilyUse.index()]),
        );
        m.reject(
            &traces,
            Expect::Bus(vlean_circuit::air::Bus::PrivateFamilyUse),
            "unconsumed private family",
        );
    }
}

/// A public declaration cannot refer to a block the prover marked private.
#[test]
fn public_declaration_cannot_use_a_private_block() {
    let m = Mutations::new();
    let cert = emit(
        INDUCTIVES,
        &["Ticket", "Ticket.issue", "Ticket.rec", "TicketType"],
    );
    m.honest(&cert);
    let mut hidden = cert.clone();
    let mut members = Vec::new();
    for (i, row) in hidden.slots.rows.iter_mut().enumerate() {
        if let SlotRole::Admitted { rank } = row.node.role {
            if matches!(
                row.node.kind,
                SlotKind::Inductive | SlotKind::Constructor | SlotKind::Recursor
            ) {
                row.node.role = SlotRole::Private { rank };
                members.push(i as u64);
            }
        }
    }
    assert_eq!(members.len(), 3);
    hidden.exports.retain(|e| !members.contains(e));
    hidden.rules.retain(|row| row.rule != "digest");
    let err = vlean_refcheck::check(&hidden).unwrap_err().to_string();
    assert!(
        err.contains("public expression mentions a private inductive member"),
        "{err}"
    );
    let traces = m.traces(&hidden);
    eprintln!(
        "public axiom over a private block: failing airs {:?}, unbalanced buses {:?}",
        m.failing_airs(&traces),
        m.unbalanced_buses(&traces)
    );
    m.reject(
        &traces,
        Expect::Bus(vlean_circuit::air::Bus::ExprPrivate),
        "public type mentions a private inductive",
    );
}

/// Size of the new AIR and of the AIRs the name payload widened.
#[test]
fn name_air_cost_and_bus_inventory() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    assert_eq!(vk.inner.per_air.len(), 238);
    eprintln!("K verifying key AIRs: {}", vk.inner.per_air.len());
    let mut total = (0, 0, 0);
    for (i, air) in vk.inner.per_air.iter().enumerate() {
        let name = circuit.air_name(i).unwrap();
        let width = air.params.width.total_width();
        let constraints = air.symbolic_constraints.constraints.constraint_idx.len();
        let interactions = air.symbolic_constraints.interactions.len();
        total = (
            total.0 + width,
            total.1 + constraints,
            total.2 + interactions,
        );
        if name == "public-slot-names"
            || name == "slot-store"
            || name.starts_with("import-opening-")
            || name.starts_with("interface-member-")
            || name.starts_with("group-")
        {
            eprintln!(
                "{name}: width {width}, constraints {constraints}, interactions {interactions}"
            );
        }
    }
    eprintln!(
        "total: width {}, constraints {}, interactions {}",
        total.0, total.1, total.2
    );
    let buses: BTreeSet<_> = vk
        .inner
        .per_air
        .iter()
        .flat_map(|air| {
            air.symbolic_constraints
                .interactions
                .iter()
                .map(|x| x.bus_index)
        })
        .collect();
    eprintln!("buses: {}", buses.len());
    // Who touches the new bus, and with which sign.
    for (i, air) in vk.inner.per_air.iter().enumerate() {
        for x in &air.symbolic_constraints.interactions {
            if x.bus_index == vlean_circuit::air::Bus::PublicSlotName.index() {
                eprintln!(
                    "PublicSlotName in {}: message of {} fields, count weight {}",
                    circuit.air_name(i).unwrap(),
                    x.message.len(),
                    x.count_weight
                );
            }
        }
    }
}

/// The stated residual: a batch imports only Y (deltaId, whose value refers to
/// polyId) and admits another declaration named polyId whose value uses Y.
/// No slot of the batch carries the first polyId, so the name order is satisfied.
#[test]
fn indirect_dependency_can_hide_a_reused_name() {
    let source = format!(
        "{PHASE}\n{}",
        r#"{"in":16,"str":{"pre":0,"str":"useBoth"}}
{"ie":23,"const":{"name":7,"us":[]}}
{"ie":24,"app":{"fn":23,"arg":4}}
{"ie":25,"const":{"name":8,"us":[]}}
{"ie":26,"app":{"fn":25,"arg":4}}
{"ie":27,"app":{"fn":26,"arg":3}}
{"ie":28,"app":{"fn":24,"arg":27}}
{"ie":29,"lam":{"binderInfo":"default","body":28,"name":6,"type":3}}
{"ie":30,"lam":{"binderInfo":"default","body":29,"name":5,"type":0}}
{"def":{"all":[16],"hints":{"regular":3},"levelParams":[],"name":16,"safety":"safe","type":9,"value":30}}"#
    );
    let m = Mutations::new();
    let cert = emit(&source, &["useBoth"]);
    m.honest(&cert);
    let poly = hash::to_u32s(&hash::name_str(&hash::name_anon(), "polyId").unwrap());
    let delta = hash::to_u32s(&hash::name_str(&hash::name_anon(), "deltaId").unwrap());
    // deltaId is imported, the polyId it refers to is not a slot of this batch.
    assert!(cert
        .slots
        .rows
        .iter()
        .any(|r| r.node.name == delta && r.node.role == SlotRole::Imported));
    assert!(cert.slots.rows.iter().all(|r| r.node.name != poly));
    let admitted = cert
        .slots
        .rows
        .iter()
        .position(|r| matches!(r.node.role, SlotRole::Admitted { .. }))
        .unwrap();
    let mut reused = cert.clone();
    reused.slots.rows[admitted].node.name = poly;
    reused.slots.rows[admitted].node.name_components =
        vec![vlean_cert::NameComponent::Str("polyId".into())];
    reused.rules.retain(|row| row.rule != "digest");
    let checked = vlean_refcheck::check(&reused).unwrap();
    let honest = vlean_refcheck::check(&emit(PHASE, &["polyId"])).unwrap();
    assert_ne!(checked.exports[0].address, honest.exports[0].address);
    let traces = m.traces(&reused);
    assert!(m.failing_airs(&traces).is_empty() && m.unbalanced_buses(&traces).is_empty());
    m.engine.debug(&m.circuit.airs(), &proving_ctx(&traces));
    eprintln!(
        "accepted: a second polyId at {:?}, built on deltaId, which is built on the first polyId at {:?}",
        checked.exports[0].address, honest.exports[0].address
    );
}

/// The reserved pin is a slot-store constraint for every kind, imported or admitted.
#[test]
fn reserved_pin_applies_to_every_exercised_slot_class() {
    let m = Mutations::new();
    let pin = hash::reserved::reserved_names()
        .iter()
        .find(|p| p.spelling == "Nat.add")
        .unwrap();
    let components = vec![
        vlean_cert::NameComponent::Str("Nat".into()),
        vlean_cert::NameComponent::Str("add".into()),
    ];
    let sources: &[(&str, &[&str])] = &[
        (
            PHASE,
            &["polyId", "deltaId", "idProof", "useAxiom", "baseP"],
        ),
        (PHASE, &["throughDelta", "useAxiom"]),
        (
            INDUCTIVES,
            &[
                "SmallChoice",
                "SmallChoice.rec",
                "UniverseAlias",
                "computedValue",
            ],
        ),
        (
            INDUCTIVES,
            &["BranchPair", "BranchPair.node", "BranchPair.rec"],
        ),
        (NESTED, &["Rose.isBare", "Rose.node_nil_isBare"]),
        (NESTED, &["Rose.node_nil_isBare"]),
        (
            QUOTIENT,
            &["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "wrappedQuot"],
        ),
        (QUOTIENT, &["quotIndMajor", "wrappedQuot"]),
        (NESTED_NAMES, &["NestedNameField.mk", "NestedNameSource"]),
        (NESTED_NAMES, &["NestedNameField.mk"]),
    ];
    let mut certs: Vec<Certificate> = sources
        .iter()
        .map(|(source, selected)| emit(source, selected))
        .collect();
    // The private classes, from an ordinary block marked private.
    certs.push(
        hide_block(&emit(
            INDUCTIVES,
            &["BranchPair", "BranchPair.node", "BranchPair.rec"],
        ))
        .0,
    );
    let mut seen = BTreeSet::new();
    for cert in certs {
        for i in 0..cert.slots.rows.len() {
            let class = class(&cert.slots.rows[i].node);
            if cert.slots.rows[i].node.name == hash::to_u32s(&pin.name)
                || !seen.insert(class.clone())
            {
                continue;
            }
            let mut c = cert.clone();
            c.slots.rows[i].node.name = hash::to_u32s(&pin.name);
            c.slots.rows[i].node.name_components = components.clone();
            c.rules.retain(|row| row.rule != "digest");
            assert!(vlean_refcheck::check(&c).is_err(), "{class:?}");
            let Some(traces) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                vlean_prove::kernel::witness::build(&m.circuit, &c, &m.vk)
            }))
            .ok()
            .and_then(Result::ok) else {
                eprintln!("{class:?}: witness not built");
                seen.remove(&class);
                continue;
            };
            let airs = m.failing_airs(&traces.0);
            eprintln!("{class:?} named Nat.add: failing airs {airs:?}");
            assert!(airs.contains("slot-store"), "{class:?}");
        }
    }
    assert!(seen.len() >= 23, "lost slot-class coverage: {seen:?}");
}

#[test]
fn only_the_canonical_axiom_can_be_named_quot_sound() {
    let m = Mutations::new();
    let canonical = emit(super::quotient::PACKAGE, &["Quot.sound"]);
    vlean_refcheck::check(&canonical).unwrap();
    m.honest(&canonical);
    let pin = hash::reserved::reserved_names()
        .iter()
        .find(|p| p.spelling == "Quot.sound")
        .unwrap();

    let mut cert = emit(PHASE, &["baseP"]);
    m.honest(&cert);
    let slot = &mut cert.slots.rows[cert.exports[0] as usize].node;
    slot.name = hash::to_u32s(&pin.name);
    slot.name_components = vec![
        vlean_cert::NameComponent::Str("Quot".into()),
        vlean_cert::NameComponent::Str("sound".into()),
    ];
    let prop = hash::expr_sort(&hash::level_zero());
    let spoof = hash::axiom(0, &pin.name, &prop).unwrap().address;
    let axioms = cert
        .stores
        .axiom_sets
        .iter_mut()
        .find(|s| s.id == slot.ax)
        .unwrap();
    axioms.addresses = Some(vec![hash::to_u32s(&spoof)]);
    axioms.digest = hash::to_u32s(&hash::axiom_set(&[spoof]).unwrap());
    assert!(vlean_refcheck::check(&cert)
        .unwrap_err()
        .to_string()
        .contains("reserved kernel name"));
    let traces = m.traces(&cert);
    assert_eq!(m.failing_airs(&traces), ["slot-store".to_owned()].into());
    assert_eq!(m.unbalanced_buses(&traces), BTreeSet::new());
    m.reject(
        &traces,
        Expect::Air("slot-store"),
        "noncanonical Quot.sound",
    );
}

#[test]
fn quot_sound_pin_rejects_a_changed_universe_count() {
    let m = Mutations::new();
    let mut cert = emit(super::quotient::PACKAGE, &["Quot.sound"]);
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let slot = &mut cert.slots.rows[cert.exports[0] as usize].node;
    assert_eq!(slot.kind, SlotKind::Axiom);
    slot.u += 1;
    assert!(vlean_refcheck::check(&cert).is_err());
    m.reject(
        &m.traces(&cert),
        Expect::Air("slot-store"),
        "Quot.sound universe count changes its pinned axiom address",
    );
}
