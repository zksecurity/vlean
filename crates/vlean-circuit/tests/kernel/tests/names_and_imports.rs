use super::*;
use nested::{Expect, Mutations};
use vlean_cert::{Import, Slot, SlotRole};

fn imported(cert: &Certificate, kind: SlotKind) -> (&Slot, &Import) {
    cert.imports
        .iter()
        .map(|import| (&cert.slots.rows[import.slot as usize].node, import))
        .find(|(slot, _)| slot.kind == kind)
        .unwrap_or_else(|| panic!("missing {kind:?} import"))
}

// Keep the leaf and its opening, but use a closed placeholder type: these
// imports are never used by a typing rule.
fn imports_only(entries: &[(&Slot, &Import)]) -> Certificate {
    let mut cert = emit(PHASE, &["baseP"]);
    let ty = cert.slots.rows[0].node.ty;
    cert.rules.clear();
    cert.exports.clear();
    cert.slots.rows.clear();
    cert.stores.axiom_sets.truncate(1);
    for &(slot, import) in entries {
        let id = cert.slots.rows.len() as u64;
        let ax = cert
            .stores
            .axiom_sets
            .iter()
            .find(|ax| ax.digest == import.axioms)
            .map_or_else(|| cert.stores.axiom_sets.len() as u64, |ax| ax.id);
        if ax as usize == cert.stores.axiom_sets.len() {
            cert.stores.axiom_sets.push(vlean_cert::AxiomSet {
                id: ax,
                digest: import.axioms,
                addresses: None,
            });
        }
        cert.slots.rows.push(Row {
            seq: id,
            tag: 0,
            node: Slot {
                ty,
                value: None,
                ax,
                ..slot.clone()
            },
        });
        cert.imports.push(Import {
            slot: id,
            bind_type: false,
            bind_value: false,
            ..import.clone()
        });
    }
    cert
}

fn replay_rejects(cert: &Certificate, reason: &str) {
    let error = vlean_refcheck::check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}

#[test]
fn two_developments_can_import_the_same_name_separately() {
    let m = Mutations::new();
    let other_source = PHASE
        .replace("\"polyId\"", "\"originalPolyId\"")
        .replace("\"propAlias\"", "\"polyId\"");
    let first = vlean_refcheck::check(&emit(PHASE, &["polyId"])).unwrap();
    let second = vlean_refcheck::check(&emit(&other_source, &["polyId"])).unwrap();
    assert_ne!(first.exports[0].address, second.exports[0].address);
    m.honest(&emit(PHASE, &["polyId"]));
    m.honest(&emit(&other_source, &["polyId"]));

    let a = emit(PHASE, &["deltaId"]);
    let b = emit(&other_source, &["throughDelta"]);
    let a = imported(&a, SlotKind::Definition);
    let b = imported(&b, SlotKind::Definition);
    assert_eq!(a.0.name, b.0.name);
    assert_eq!(a.1.address, first.exports[0].address);
    assert_eq!(b.1.address, second.exports[0].address);
    for entry in [a, b] {
        let cert = imports_only(&[entry]);
        vlean_refcheck::check(&cert).unwrap();
        m.honest(&cert);
    }

    let cert = imports_only(&[a, b]);
    replay_rejects(&cert, "duplicate public slot name");
    let traces = m.traces(&cert);
    assert!(m.unbalanced_buses(&traces).is_empty());
    m.reject(
        &traces,
        Expect::Air("public-slot-names"),
        "two imports with one name",
    );
    let (traces, _) =
        vlean_prove::kernel::witness::build_with(&m.circuit, &cert, &m.vk, |rows, _, _| {
            rows.get_mut("public-slot-names").unwrap().pop();
        })
        .unwrap();
    m.reject(
        &traces,
        Expect::Bus(vlean_circuit::air::Bus::PublicSlotName),
        "omit the clashing import from the name order",
    );
}

#[test]
fn admission_cannot_reuse_a_local_definition_or_constructor_name() {
    let m = Mutations::new();
    for (source, selected, kind) in [
        (PHASE, ["polyId", "deltaId"], SlotKind::Definition),
        (
            INDUCTIVES,
            ["SmallChoice.rec", "UniverseAlias"],
            SlotKind::Constructor,
        ),
    ] {
        let mut cert = emit(source, &selected);
        m.honest(&cert);
        let clash = cert
            .slots
            .rows
            .iter()
            .find(|row| row.node.kind == kind && matches!(row.node.role, SlotRole::Admitted { .. }))
            .unwrap()
            .node
            .clone();
        let target = cert.exports[1] as usize;
        assert_ne!(cert.slots.rows[target].node.name, clash.name);
        cert.slots.rows[target].node.name = clash.name;
        cert.slots.rows[target].node.name_components = clash.name_components;
        replay_rejects(&cert, "duplicate public slot name");
        let traces = m.traces(&cert);
        assert!(m.unbalanced_buses(&traces).is_empty());
        m.reject(&traces, Expect::Air("public-slot-names"), selected[1]);
    }
}

#[test]
fn a_definition_cannot_use_two_different_declarations_of_one_name() {
    // useBoth takes two definition addresses in its value.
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
    let mut cert = emit(&source, &["deltaId", "letId", "useBoth"]);
    let m = Mutations::new();
    m.honest(&cert);
    let find_slot = |name| {
        let n = hash::to_u32s(&hash::name_str(&hash::name_anon(), name).unwrap());
        cert.slots
            .rows
            .iter()
            .position(|r| r.node.name == n)
            .unwrap()
    };
    let (first, second) = (find_slot("deltaId"), find_slot("letId"));
    let first = cert.slots.rows[first].node.clone();
    let second = &mut cert.slots.rows[second].node;
    second.name = first.name;
    second.name_components = first.name_components;
    // These optional digest assertions describe the original expression
    // addresses. The typing rules still authenticate the mutated value.
    cert.rules.retain(|row| row.rule != "digest");
    replay_rejects(&cert, "duplicate public slot name");
    let traces = m.traces(&cert);
    assert!(m.unbalanced_buses(&traces).is_empty());
    m.reject(
        &traces,
        Expect::Air("public-slot-names"),
        "caller uses two definitions of one name",
    );
}

#[test]
fn imported_kernel_name_requires_the_pinned_address() {
    let m = Mutations::new();
    let source = emit(PHASE, &["deltaId"]);
    let mut cert = imports_only(&[imported(&source, SlotKind::Definition)]);
    let pin = hash::reserved::reserved_names()
        .iter()
        .find(|p| p.spelling == "Nat.add")
        .unwrap();
    cert.slots.rows[0].node.name = hash::to_u32s(&pin.name);
    let import = &mut cert.imports[0];
    let digest = |field| match import.info_fields[field] {
        Field::Digest(words) => hash::from_u32s(words),
        _ => unreachable!(),
    };
    let ai = hash::definition(
        cert.slots.rows[0].node.u,
        &pin.name,
        &digest("type"),
        &digest("value"),
    )
    .unwrap();
    assert_ne!(ai.address, pin.address);
    import.address = hash::to_u32s(&ai.address);
    replay_rejects(&cert, "reserved kernel name at another address");
    let traces = m.traces(&cert);
    assert!(m.unbalanced_buses(&traces).is_empty());
    assert_eq!(
        m.failing_airs(&traces),
        ["slot-store".into()].into_iter().collect()
    );
    m.reject(
        &traces,
        Expect::Air("slot-store"),
        "imported Nat.add lookalike",
    );
}

/// A declaration address commits to the scope, the scheme version and the Lean release.
#[test]
fn import_address_requires_the_declaration_prefix() {
    let m = Mutations::new();
    let source = emit(PHASE, &["deltaId"]);
    let (slot, import) = imported(&source, SlotKind::Definition);
    let honest = imports_only(&[(slot, import)]);
    m.honest(&honest);
    let digest = |field| match import.info_fields[field] {
        Field::Digest(words) => hash::from_u32s(words),
        _ => unreachable!(),
    };
    let payload = [hash::from_u32s(slot.name), digest("type"), digest("value")];
    let address =
        |fields: &[u64]| hash::hash_tagged(hash::tag::ADDR_DEF, fields, &payload).unwrap();
    let fields = hash::address_fields(&[slot.u]);
    assert_eq!(hash::to_u32s(&address(&fields)), import.address);

    let mut wrong = vec![
        vec![slot.u],
        [&[slot.u], &hash::ADDRESS_FIELDS[..]].concat(),
    ];
    for (word, delta) in [(0, 1), (1, 1), (2, 1), (3, 1), (3, 1 << 8), (3, 1 << 24)] {
        let mut fields = fields.clone();
        fields[word] += delta;
        wrong.push(fields);
    }
    for fields in wrong {
        let mut cert = honest.clone();
        cert.imports[0].address = hash::to_u32s(&address(&fields));
        let traces = m.traces(&cert);
        assert_eq!(
            m.failing_airs(&traces),
            ["import-opening-1".into()].into_iter().collect(),
            "{fields:?}"
        );
        m.reject(
            &traces,
            Expect::Air("import-opening-1"),
            "address header without the declaration prefix",
        );
    }
}

#[test]
fn names_open_from_opaque_and_inductive_infos() {
    let m = Mutations::new();
    let opaque = emit(
        include_str!("../../../../../tests/lean/NestedNames.ndjson"),
        &["NestedNameField.mk"],
    );
    let inductive = emit(INDUCTIVES, &["computedValue"]);
    let nested = emit(NESTED, &["Rose.node_nil_isBare"]);
    let aux_name = hash::name_str(
        &hash::name_str(&hash::name_anon(), "Rose").unwrap(),
        "rec_1",
    )
    .unwrap();
    let aux = nested
        .imports
        .iter()
        .find_map(|import| {
            let slot = &nested.slots.rows[import.slot as usize].node;
            (slot.name == hash::to_u32s(&aux_name)).then_some((slot, import))
        })
        .unwrap();
    for (slot, import) in [
        imported(&opaque, SlotKind::Opaque),
        imported(&inductive, SlotKind::Inductive),
        imported(&inductive, SlotKind::Constructor),
        imported(&inductive, SlotKind::Recursor),
        aux,
    ] {
        let mut cert = imports_only(&[(slot, import)]);
        m.honest(&cert);
        vlean_refcheck::check(&cert).unwrap();
        let name = hash::name_str(&hash::name_anon(), "differentName").unwrap();
        cert.slots.rows[0].node.name = hash::to_u32s(&name);
        replay_rejects(&cert, "import info digest mismatch");
        let traces = m.traces(&cert);
        let air = format!(
            "import-opening-{}",
            vlean_prove::kernel::normalize::slot_kind(&slot.kind)
        );
        assert_eq!(
            m.failing_airs(&traces),
            [air].into_iter().collect(),
            "{:?}",
            slot.kind
        );
        reject_trace(&m.engine, &m.circuit, &traces, "relabeled import info");
    }
}
