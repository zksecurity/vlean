//! Retain each arithmetic witness and rebuild the application with the other
//! primitive's real head, slot, type, and lower-rank constant premise.
use super::*;
use nested::Mutations;
use std::collections::BTreeSet;
use vlean_prove::KernelTraces;

fn rule(cert: &Certificate, name: &str) -> RuleInstance {
    cert.rules
        .iter()
        .find(|r| r.rule == name)
        .unwrap_or_else(|| panic!("missing {name}"))
        .clone()
}

fn transplant(target: &mut RuleInstance, donor: &RuleInstance, keys: &[&str]) {
    for &key in keys {
        if let Some(value) = donor.fields.get(key) {
            target.fields.insert(key.into(), value.clone());
        } else {
            target.fields.remove(key);
        }
    }
    target.rank = target.rank.max(donor.rank);
}

fn redirect(
    cert: &mut Certificate,
    r: &mut RuleInstance,
    app: &str,
    function: &str,
    argument: &str,
) {
    let store = &mut cert.stores.expressions;
    let mut copy = store
        .rows
        .iter()
        .find(|e| e.id(store.providers) == Some(number(r, app)))
        .unwrap()
        .clone();
    copy.seq = 1 + store
        .rows
        .iter()
        .filter(|e| e.tag == copy.tag)
        .map(|e| e.seq)
        .max()
        .unwrap();
    // Each new argument is a literal with the empty axiom set.
    copy.node.ax = store
        .rows
        .iter()
        .find(|e| e.id(store.providers) == Some(number(r, function)))
        .unwrap()
        .node
        .ax;
    copy.node.node = ExprNode::App {
        function: number(r, function),
        argument: number(r, argument),
    };
    r.fields.insert(
        app.into(),
        Field::Integer(copy.id(store.providers).unwrap()),
    );
    store.rows.push(copy);
}

fn binary_cases(mut check: impl FnMut(&Certificate, &str, &str)) {
    // Theorem literals below make each listed pair agree on the target operands.
    let terms = [
        (880007, 3),
        (919991, 3),
        (788871, 3),
        (1011127, 3),
        (222256, 0),
        (810991, 3),
        (821311, 3),
        (11, 0),
        (9, 0),
        (1660909568, 3),
        (1604, 3),
        (900003, 3),
        (420001, 2),
        (900001, 2),
        (480002, 1),
        (810003600003, 6),
        (560002100002, 3),
        (700001, 2),
        (800001, 1),
        (600001, 1),
        (211, 3),
        (7, 1),
        (18619893262512571, 3),
    ]
    .map(|(a, b): (u64, u32)| (a, b.into()));
    let source = arithmetic_fixture(&terms.iter().map(|(a, b)| (*a, b)).collect::<Vec<_>>());
    for (target, form, donor, other) in [
        ("literalLand", "land", "literalLor", "lor"),
        ("literalLor", "lor", "literalLand", "land"),
        ("literalXor", "xor", "literalSub", "sub"), // 3 xor 3 = 3 - 3
        ("literalSub", "sub", "pinDiv", "div"),     // 3 - 2 = 3 / 2
        ("literalDiv", "div", "literalMod", "mod"),
        ("literalMod", "mod", "literalDiv", "div"),
        (
            "literalShiftL",
            "shift-left",
            "literalShiftR",
            "shift-right",
        ),
        (
            "literalShiftR",
            "shift-right",
            "literalShiftL",
            "shift-left",
        ),
        ("pinGcdLeft", "gcd-left", "literalShiftL", "shift-left"), // gcd(3,0) = 3 << 0
        ("literalPow", "pow", "literalMul", "mul"),                // 3^1 = 3*1
        ("literalMul", "mul", "literalPow", "pow"),                // 2 * 2 = 2 ^ 2
        ("literalXor", "add", "literalLor", "lor"),
        ("pinBeqGreater", "ble-false", "literalBeqTrue", "beq-true"),
        ("literalBeqTrue", "beq-true", "pinBeqGreater", "ble-false"),
    ] {
        let mut source = source.clone();
        if form == "mul" {
            // 2 * 2 = 2 ^ 2.
            source = arithmetic_fixture(&[
                (900003, &2u32.into()),
                (900001, &2u32.into()),
                (810003600003, &4u32.into()),
            ]);
        }
        if form == "add" {
            // Use the exported Nat.add constant in the XOR theorem's application.
            // Disjoint operands make the same result literal valid for addition and OR.
            source = arithmetic_fixture(&[
                (880007, &1u32.into()),
                (919991, &2u32.into()),
                (222256, &3u32.into()),
                (1011127, &3u32.into()),
            ])
            .replace(r#""fn":12227},"ie":12228"#, r#""fn":569},"ie":12228"#);
        }
        if form.starts_with("ble") || other.starts_with("ble") {
            // Both predicates are false on (3,2) and true on equal operands.
            source = source.replace(r#""fn":396},"ie":12467"#, r#""fn":1166},"ie":12467"#);
        }
        let mut cert = emit(&source, &[target, donor]);
        let label = format!("red-nat-{form}");
        let mut r = rule(&cert, &label);
        let alt = rule(&cert, &format!("red-nat-{other}"));
        assert_ne!(number(&r, "c"), number(&alt, "c"));
        transplant(&mut r, &alt, &["op", "c", "t", "premise_2_rank"]);
        for (operand, literal, rank) in [("a", "A", "premise_0_rank"), ("b", "B", "premise_1_rank")]
        {
            r.fields.insert(operand.into(), r.fields[literal].clone());
            r.fields.remove(rank);
        }
        redirect(&mut cert, &mut r, "f", "op", "a");
        redirect(&mut cert, &mut r, "e", "f", "b");
        cert.rules.push(r);
        check(
            &cert,
            &label,
            "natural reduction needs the pinned operation",
        );
    }
}

fn other_cases(mut check: impl FnMut(&Certificate, &str, &str)) {
    let cert = emit(
        LITERALS,
        &[
            "literalZeroIndex",
            "literalSuccessorIndex",
            "literalBleFalse",
            "literalBleTrue",
            "StringIndex",
            "StringIndex.empty",
            "StringIndex.international",
            "StringIndex.rec",
        ],
    );
    for (target, donor) in [("nat", "string"), ("string", "nat")] {
        let typing = |form: &str| {
            cert.rules
                .iter()
                .find(|r| r.rule == format!("check-{form}") || r.rule == format!("infer-{form}"))
                .unwrap()
        };
        let mut r = typing(target).clone();
        transplant(
            &mut r,
            typing(donor),
            &["c", "t", "us", "T", "premise_0_rank"],
        );
        let label = r.rule.clone();
        let mut bad = cert.clone();
        bad.rules.push(r);
        check(&bad, &label, "incorrect primitive literal type");
    }
    for (target, donor) in [
        ("zero", "succ-lit"),
        ("succ-lit", "zero"),
        ("ble-true", "ble-false"),
        ("ble-false", "ble-true"),
    ] {
        let mut bad = cert.clone();
        let label = format!("red-nat-{target}");
        let mut r = rule(&cert, &label);
        let alt = rule(&cert, &format!("red-nat-{donor}"));
        let reason = if target.starts_with("ble") {
            transplant(
                &mut r,
                &alt,
                &["e_prime", "result_slot", "result_type", "premise_3_rank"],
            );
            "expected pinned Bool result"
        } else {
            transplant(&mut r, &alt, &["c", "t", "premise_0_rank"]);
            if target == "zero" {
                r.fields
                    .insert("e_prime".into(), alt.fields["head"].clone());
            } else {
                r.fields
                    .insert("head".into(), alt.fields["e_prime"].clone());
                r.fields.insert("a".into(), r.fields["pred"].clone());
                r.fields.remove("premise_1_rank");
                redirect(&mut bad, &mut r, "e", "head", "a");
            }
            "expected pinned Nat constructor"
        };
        bad.rules.push(r);
        check(&bad, &label, reason);
    }
}

#[test]
fn reference_checks_each_pinned_address() {
    let check = |cert: &Certificate, label: &str, reason: &str| {
        let err = vlean_refcheck::check(cert).unwrap_err().to_string();
        assert!(
            err.contains(&format!("({label}): {reason}")),
            "{label}: {err}"
        );
    };
    binary_cases(check);
    other_cases(check);
}

#[test]
fn circuit_checks_each_pinned_address() {
    let m = Mutations::new();
    let check = |cert: &Certificate, label: &str, _: &str| {
        let traces = m.traces(cert);
        assert!(m.failing_airs(&traces).is_empty(), "{label}");
        assert_eq!(
            m.unbalanced_buses(&traces),
            BTreeSet::from([vlean_circuit::air::Bus::Address.index()]),
            "{label}"
        );
        reject_trace(&m.engine, &m.circuit, &traces, label);
    };
    binary_cases(check);
    other_cases(check);
}

#[test]
fn kernel_names_require_the_init_address_at_admission() {
    let m = Mutations::new();
    let original = emit(PHASE, &["polyId"]);
    m.honest(&original);
    vlean_refcheck::check(&original).unwrap();
    for name in ["Nat.add", "outParam", "semiOutParam"] {
        let mut cert = original.clone();
        let pin = hash::reserved::reserved_names()
            .iter()
            .find(|p| p.spelling == name)
            .unwrap();
        let slot = cert
            .slots
            .rows
            .iter_mut()
            .find(|r| matches!(r.node.role, vlean_cert::SlotRole::Admitted { .. }))
            .unwrap();
        slot.node.name = hash::to_u32s(&pin.name);
        assert!(vlean_refcheck::check(&cert)
            .unwrap_err()
            .to_string()
            .contains("reserved kernel name"));
        m.reject(&m.traces(&cert), nested::Expect::Air("slot-store"), name);
    }
}

#[test]
fn defaulted_direct_field_publishes_the_lean_recursor() {
    let (cert, imported) = emit_with_importer(
        include_str!("../../../../../tests/lean/AnnotatedDirect.ndjson"),
        &["DefaultNat.rec"],
    );
    assert!(cert.rules.iter().any(|r| r.rule == "adm-family-block"));
    assert!(cert.rules.iter().any(|r| r.rule == "annotation-step"));
    let batch = vlean_refcheck::check(&cert).unwrap();
    let rec = imported
        .decls
        .iter()
        .find(|d| imported.name_string(d.name) == "DefaultNat.rec")
        .unwrap();
    assert_eq!(batch.exports[0].address, hash::to_u32s(&rec.address));
    assert_eq!(batch.exports[0].info, hash::to_u32s(&rec.info));
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
}

#[test]
fn imported_inductive_name_cannot_change_field_annotation_recognition() {
    let mut cert = emit(
        include_str!("../../../../../tests/lean/AnnotatedDirect.ndjson"),
        &["NatListField.rec"],
    );
    let m = Mutations::new();
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    let name = |n| hash::to_u32s(&hash::name_str(&hash::name_anon(), n).unwrap());
    let imported = cert
        .slots
        .rows
        .iter()
        .find(|s| s.node.name == name("List"))
        .unwrap();
    assert_eq!(imported.node.role, vlean_cert::SlotRole::Imported);
    let id = imported.id(cert.slots.providers).unwrap();
    let mut relabeled = cert.clone();
    relabeled.slots.rows[id as usize].node.name = name("outParam");
    let err = vlean_refcheck::check(&relabeled).unwrap_err().to_string();
    assert!(
        err.contains("reserved kernel name at another address"),
        "{err}"
    );
    m.reject(
        &m.traces(&relabeled),
        nested::Expect::Air("slot-store"),
        "List imported under the outParam name",
    );
    let mut step = cert
        .rules
        .iter()
        .find(|r| r.rule == "annotation-const" && number(r, "c") == id)
        .unwrap()
        .clone();
    let ExprNode::App { argument, .. } = cert.stores.expressions.rows[number(&step, "e") as usize]
        .node
        .node
    else {
        panic!("expected List Nat")
    };
    step.rule = "annotation-step".into();
    for field in ["inner", "out"] {
        step.fields.insert(field.into(), Field::Integer(argument));
    }
    cert.rules.push(step);
    assert!(vlean_refcheck::check(&cert)
        .unwrap_err()
        .to_string()
        .contains("invalid binder annotation"));
    m.reject(
        &m.traces(&cert),
        nested::Expect::Air("group-occurs"),
        "List address cannot enable an annotation step",
    );
    cert.rules.pop();
    cert.rules
        .retain(|r| !(r.rule == "annotation-const" && number(r, "c") == id));
    assert!(vlean_refcheck::check(&cert).is_err());
    m.reject(
        &m.traces(&cert),
        nested::Expect::Bus(vlean_circuit::air::Bus::Annotation),
        "missing annotation identity for a direct field",
    );
}

#[test]
fn wrapped_fields_and_empty_families_admit_only_their_nonreserved_controls() {
    let fixture = include_str!("../../../../../tests/lean/AnnotatedDirect.ndjson");
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (exports, name, reserved) in [
        (
            &["outParamX", "DirectWrapped.rec"][..],
            "outParamX",
            "outParam",
        ),
        (
            &["outParamX", "IndexedWrapped.rec"],
            "outParamX",
            "outParam",
        ),
        (&["EmptyWrapper.rec"], "EmptyWrapper", "outParam"),
        (&["Nat.addX"], "Nat.addX", "Nat.add"),
    ] {
        let (mut cert, mut source) = emit_with_importer(fixture, exports);
        vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        let id = source
            .decls
            .iter()
            .find(|d| source.name_string(d.name) == name)
            .unwrap()
            .name;
        let digest = hash::to_u32s(&source.name_digest(id));
        let pin = hash::reserved::reserved_names()
            .iter()
            .find(|p| p.spelling == reserved)
            .unwrap();
        let slot = cert
            .slots
            .rows
            .iter_mut()
            .find(|r| r.node.name == digest)
            .unwrap();
        assert!(matches!(
            slot.node.role,
            vlean_cert::SlotRole::Admitted { .. }
        ));
        slot.node.name = hash::to_u32s(&pin.name);
        assert!(vlean_refcheck::check(&cert).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, name);
    }
}

#[test]
fn admission_excludes_the_nested_root_component() {
    use vlean_cert::NameComponent;
    let source = include_str!("../../../../../tests/lean/NestedNames.ndjson");
    let names = [
        "NestedNameSource",
        "NestedNameField",
        "NestedNameField.mk",
        "NestedNameField.rec",
        "Allowed._nested.value",
    ];
    let cert = emit(source, &names);
    let m = Mutations::new();
    vlean_refcheck::check(&cert).unwrap();
    m.honest(&cert);
    for parts in [vec!["_nested"], vec!["_nested", "List_1"]] {
        let mut cert = cert.clone();
        let slot = &mut cert
            .slots
            .rows
            .iter_mut()
            .find(|r| r.node.name_components == [NameComponent::Str("NestedNameSource".into())])
            .unwrap()
            .node;
        slot.name_components = parts
            .iter()
            .map(|s| NameComponent::Str((*s).into()))
            .collect();
        slot.name = hash::to_u32s(
            &parts
                .iter()
                .fold(hash::name_anon(), |p, s| hash::name_str(&p, s).unwrap()),
        );
        cert.rules.retain(|r| r.rule != "digest");
        assert!(vlean_refcheck::check(&cert)
            .unwrap_err()
            .to_string()
            .contains("reserved _nested prefix"));
        m.reject(
            &m.traces(&cert),
            nested::Expect::Air("name-chunk"),
            "reserved root",
        );
    }
}

#[test]
fn macro_scoped_inductives_require_a_sort_as_the_declared_type() {
    use vlean_cert::NameComponent::{Num, Str};
    let source = include_str!("../../../../../tests/lean/NestedConstructorNames.ndjson");
    let original = emit(source, &["Box", "Box.mk", "Box.rec"]);
    let m = Mutations::new();
    // A scoped type can itself be declared by nesting through an unscoped container.
    let nested = source.replace(r#""pre":0,"str":"T""#, r#""pre":0,"str":"_hyg""#);
    let declared = emit(&nested, &["_hyg", "_hyg.node", "_hyg.rec", "_hyg.rec_1"]);
    vlean_refcheck::check(&declared).unwrap();
    m.honest(&declared);
    let empty = emit(INDUCTIVES, &["Empty", "Empty.rec"]);
    let namespace = |suffix: &[vlean_cert::NameComponent]| {
        let mut name = vec![Str("Box".into()), Str("_@".into()), Str("Module".into())];
        name.extend_from_slice(suffix);
        name
    };
    let long_numeral = Num("22300745198530623141535718272648361505980416".into());
    for (name, unscoped) in [
        (namespace(&[Str("_hyg".into())]), false),
        (
            namespace(&[Str("_hyg".into()), Num("1".into()), long_numeral.clone()]),
            false,
        ),
        (
            namespace(&[Str("_hyg".into()), Num("1".into()), Str("Container".into())]),
            true,
        ),
        (namespace(&[Str("_hyh".into()), long_numeral.clone()]), true),
        (vec![long_numeral], true),
    ] {
        for (source, owner, sort) in [(&original, "Box", false), (&empty, "Empty", true)] {
            let mut cert = source.clone();
            for row in &mut cert.slots.rows {
                let parts = &mut row.node.name_components;
                if parts.first() != Some(&Str(owner.into())) {
                    continue;
                }
                parts.splice(..1, name.clone());
                let hash = parts.iter().fold(hash::name_anon(), |p, part| match part {
                    Str(s) => hash::name_str(&p, s).unwrap(),
                    Num(n) => hash::name_num(&p, n).unwrap(),
                });
                row.node.name = hash::to_u32s(&hash);
            }
            cert.rules.retain(|r| r.rule != "digest");
            let mut cert = vlean_prove::repack_stores(cert).unwrap();
            let interface = {
                use vlean_cert::inductive::interfaces::{Input, Opening, Stores};
                use vlean_prove::kernel::hash_witness::{Hashes, Node};

                let hashes = Hashes::build(&cert).unwrap();
                assert_eq!(hashes.interfaces.len(), 1);
                let group = hashes.interfaces.values().next().unwrap();
                let stores = Stores::new(&cert).unwrap();
                let mut opening = Opening {
                    stores: &stores,
                    group,
                    expressions: Default::default(),
                };
                let mut input = |input| {
                    Ok::<_, eyre::Report>(
                        hashes.values[&match input {
                            Input::Expr(id) => Node::Expr(id),
                            Input::Levels(id) => Node::Levels(id),
                            Input::Address(id) => Node::Address(id),
                        }],
                    )
                };
                let items = group
                    .members
                    .iter()
                    .map(|(&member, item)| {
                        let mut info = opening.seed(member.role, item, &mut input).unwrap();
                        for &rule in item.rules.values() {
                            info = hash::compress(&info, &opening.rule(rule, &mut input).unwrap());
                        }
                        member.interface(info).unwrap()
                    })
                    .collect::<Vec<_>>();
                hash::inductive::interface_root(&items).unwrap()
            };
            let claim = cert
                .rules
                .iter_mut()
                .find(|r| r.rule == vlean_cert::inductive::interfaces::CLAIM)
                .unwrap();
            claim.fields.insert(
                "interfaces".into(),
                Field::Digest(hash::to_u32s(&interface)),
            );

            if unscoped || sort {
                vlean_refcheck::check(&cert).unwrap();
                m.honest(&cert);
            } else {
                assert!(vlean_refcheck::check(&cert)
                    .unwrap_err()
                    .to_string()
                    .contains("macro-scoped inductive name"));
                m.reject(
                    &m.traces(&cert),
                    nested::Expect::Air("slot-store"),
                    "macro-scoped inductive",
                );
            }
        }
    }
}
