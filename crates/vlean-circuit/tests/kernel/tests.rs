mod adversarial;
mod binary_expression;
mod bounded_maximum;
mod feed_forward_audit;
mod groups;
mod inductive_interfaces;
mod interface_binding;
mod judgment_boundary;
mod level_regressions;
mod levels;
mod mutation_sweep;
mod name_constraints;
mod names_and_imports;
mod nat_guard_review;
mod nat_guard_verify;
mod nat_guards;
mod natural_mutations;
mod negative_nat_certificates;
mod nested;
mod nested_shadow_capture;
mod premise_controls;
mod init_premise_sample;
mod primitive_pins;
mod private_family_use;
mod proving;
mod quotient;
mod record_reuse;
mod simplify;
mod string;

use std::{
    any::Any,
    collections::HashMap,
    io::Cursor,
    panic::{catch_unwind, resume_unwind, AssertUnwindSafe},
};
use vlean_prove::kernel::SpecWitness;
use vlean_prove::KernelTraces;

use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
use p3_field::PrimeCharacteristicRing;
use vlean_cert::{Certificate, ExprNode, Field, Level, LevelNode, Row, RuleInstance, SlotKind};
use vlean_circuit::Engine;
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR};
use vlean_hash as hash;
use vlean_hash::F;
use vlean_prove::{kernel::interactions::Traces, proving_ctx};
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

const PHASE: &str = include_str!("../../../../tests/lean/PhaseA.ndjson");
const INIT: &str = include_str!("../../../../tests/lean/InitSelected.ndjson");
const EXISTS_TRUE_LEFT: &str = include_str!("../../../../tests/lean/ExistsTrueLeft.ndjson");
const ETA_DOMAIN: &str = include_str!("../../../../tests/lean/EtaDomain.ndjson");
const INDUCTIVES: &str = include_str!("../../../../tests/lean/InductiveAdmission.ndjson");
const LITERALS: &str = include_str!("../../../../tests/lean/LiteralAdmission.ndjson");
const NESTED: &str = nested::NESTED;
const PHASE_EXPORTS: &[&str] = &[
    "baseP",
    "baseProof",
    "polyId",
    "deltaId",
    "letId",
    "idProof",
    "useAxiom",
    "propAlias",
    "throughDelta",
    "throughLet",
];
const BATCHES: &[(&str, &str, &[&str])] = &[
    ("PhaseA", PHASE, PHASE_EXPORTS),
    (
        "PhaseA with imports",
        PHASE,
        &["throughDelta", "throughLet"],
    ),
    (
        "InitSelected",
        INIT,
        &[
            "id",
            "Function.comp",
            "Function.const",
            "Eq.symm",
            "Eq.trans",
        ],
    ),
    ("ExistsTrueLeft", EXISTS_TRUE_LEFT, &["exists_true_left"]),
    ("EtaDomain", ETA_DOMAIN, &["witness"]),
    (
        "Constructor-free inductives",
        INDUCTIVES,
        &[
            "Empty",
            "Empty.rec",
            "PEmpty",
            "PEmpty.rec",
            "False",
            "False.rec",
            "eliminateEmpty",
        ],
    ),
    (
        "Direct inductives",
        INDUCTIVES,
        &[
            "Nat",
            "Nat.zero",
            "Nat.succ",
            "Nat.rec",
            "Bool",
            "Bool.false",
            "Bool.true",
            "Bool.rec",
            "True",
            "True.intro",
            "True.rec",
            "SmallChoice",
            "SmallChoice.left",
            "SmallChoice.right",
            "SmallChoice.rec",
            "Chain",
            "Chain.start",
            "Chain.left",
            "Chain.right",
            "Chain.rec",
            "PropCycle",
            "PropCycle.step",
            "PropCycle.rec",
            "NatBox",
            "NatBox.mk",
            "NatBox.rec",
            "UniverseBox",
            "UniverseBox.mk",
            "UniverseBox.rec",
        ],
    ),
    (
        "Indexed inductives and structures",
        INDUCTIVES,
        &["Eq", "Eq.refl", "Eq.rec", "Prod", "Prod.mk", "Prod.rec"],
    ),
    (
        "Proposition elimination",
        INDUCTIVES,
        &[
            "And",
            "And.intro",
            "And.rec",
            "Exists",
            "Exists.intro",
            "Exists.rec",
            "IndexedField",
            "IndexedField.intro",
            "IndexedField.rec",
        ],
    ),
    (
        "Higher-order recursive fields",
        INDUCTIVES,
        &[
            "Acc",
            "Acc.intro",
            "Acc.rec",
            "BranchPair",
            "BranchPair.node",
            "BranchPair.rec",
        ],
    ),
    (
        "Parameterized constructor lists",
        INDUCTIVES,
        &[
            "List",
            "List.nil",
            "List.cons",
            "List.rec",
            "Or",
            "Or.inl",
            "Or.inr",
            "Or.rec",
            "FamilyEmpty",
            "FamilyEmpty.rec",
            "VecLike",
            "VecLike.nil",
            "VecLike.cons",
            "VecLike.rec",
        ],
    ),
    (
        "Mutual inductive definitions",
        INDUCTIVES,
        &[
            "LeftTree",
            "RightTree",
            "LeftTree.leaf",
            "LeftTree.branch",
            "RightTree.branch",
            "LeftTree.rec",
            "RightTree.rec",
            "LeftIndex",
            "RightIndex",
            "LeftIndex.start",
            "LeftIndex.step",
            "RightIndex.step",
            "LeftIndex.rec",
            "RightIndex.rec",
            "LeftProp",
            "RightProp",
            "LeftProp.step",
            "RightProp.step",
            "LeftProp.rec",
            "RightProp.rec",
            "MaxLeft",
            "MaxRight",
            "MaxLeft.turn",
            "MaxRight.turn",
            "MaxLeft.rec",
            "MaxRight.rec",
        ],
    ),
    (
        "Converted inductive telescopes",
        INDUCTIVES,
        &[
            "ConvLeft",
            "ConvRight",
            "ConvLeft.turn",
            "ConvRight.turn",
            "ConvLeft.rec",
            "ConvRight.rec",
            "ReducedShape",
            "ReducedShape.mk",
            "ReducedShape.rec",
            "ReducedField",
            "ReducedField.next",
            "ReducedField.rec",
            "ErasedField",
            "ErasedField.mk",
            "ErasedField.rec",
        ],
    ),
    (
        "Inductive axiom dependencies",
        INDUCTIVES,
        &[
            "LeftDependency",
            "AxiomLeft",
            "AxiomRight",
            "AxiomLeft.step",
            "AxiomRight.step",
            "AxiomLeft.rec",
            "AxiomRight.rec",
        ],
    ),
    (
        "Inductive binder annotations",
        INDUCTIVES,
        &[
            "AnnotatedField",
            "AnnotatedField.mk",
            "AnnotatedField.rec",
            "AnnotatedRec",
            "AnnotatedRec.step",
            "AnnotatedRec.rec",
            "AnnotatedIndex",
            "AnnotatedIndex.mk",
            "AnnotatedIndex.rec",
        ],
    ),
    (
        "Iota through an imported recursor",
        INDUCTIVES,
        &[
            "computedValue",
            "ComputedIndex",
            "ComputedIndex.mk",
            "ComputedIndex.rec",
        ],
    ),
    (
        "Iota through an admitted recursor",
        INDUCTIVES,
        &[
            "Bool.rec",
            "List.rec",
            "computedValue",
            "ComputedIndex.rec",
            "computedListValue",
        ],
    ),
    (
        "K reduction at a proof variable",
        INDUCTIVES,
        &["computedTruth", "Eq.rec", "computedIdentity"],
    ),
    (
        "Equality of unit-like structures",
        INDUCTIVES,
        &["Ticket.rec", "convertedTicketValue"],
    ),
    (
        "Dependent projections and reduction",
        INDUCTIVES,
        &[
            "Package.rec",
            "Package.carrier",
            "Package.value",
            "packageValue",
            "computedProjection",
            "ProofPackage.witness",
            "ProofPackage.identity",
        ],
    ),
    (
        "Structure eta and recursor reduction",
        INDUCTIVES,
        &["Package.rec", "packageEta", "computedFromPackage"],
    ),
    (
        "Nested inductive with iota",
        NESTED,
        &[
            "Rose",
            "Rose.leaf",
            "Rose.node",
            "Rose.rec",
            "Rose.rec_1",
            "Rose.isLeaf",
            "Rose.isBare",
            "Rose.leaf_isLeaf",
            "Rose.node_nil_isBare",
        ],
    ),
    (
        "Literals in constructor indices",
        LITERALS,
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
        ],
    ),
];

fn emit(source: &str, names: &[&str]) -> Certificate {
    emit_with_importer(source, names).0
}

fn emit_with_importer(source: &str, names: &[&str]) -> (Certificate, vlean_import::Import) {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let cert = emit_selected(
        env,
        decls,
        boundary,
        &names.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
    )
    .unwrap();
    (cert, importer)
}

/// The simplifying instantiation (`docs/rules.md` section 3.10) that mirrors every pure universe
/// instantiation row of `cert` with its plain combination cases. Hand-built nested specializations
/// use it to obtain `LInstS` facts from the `LInst` facts an emitted certificate already has.
fn simplifying_mirror(cert: &Certificate) -> Vec<RuleInstance> {
    let mut rows = Vec::new();
    for row in &cert.rules {
        let Some((family, form)) = row.rule.split_once('-') else {
            continue;
        };
        let family = match family {
            "linst" => "linsts",
            "linstl" => "linstls",
            "linsta" => "linstas",
            _ => continue,
        };
        // `linstl-zero` is an instance of the skip shortcut: zero has no parameters.
        let form = if form == "zero" { "skip" } else { form };
        let mut mirrored = row.clone();
        mirrored.rule = format!("{family}-{form}");
        rows.push(mirrored);
        if family == "linstls" && matches!(form, "max" | "imax") {
            let combine = if form == "max" {
                "lmax-plain"
            } else {
                "limax-plain"
            };
            rows.push(RuleInstance {
                rule: combine.into(),
                fields: [("a", "a_prime"), ("b", "b_prime"), ("out", "l_prime")]
                    .into_iter()
                    .map(|(to, from)| (to.into(), row.fields[from].clone()))
                    .collect(),
                rank: None,
            });
        }
    }
    rows
}

fn engine() -> Engine {
    Engine::new(test_system_params_small(2, 17, 3))
}

fn expected_exports<'a>(
    cert: &Certificate,
    importer: &mut vlean_import::Import,
    names: &[&'a str],
) -> Vec<(&'a str, hash::Digest)> {
    assert_eq!(cert.exports.len(), names.len());
    let mut expected = HashMap::new();
    for &name in names {
        let index = importer
            .decls
            .iter()
            .position(|d| importer.name_string(d.name) == name)
            .unwrap();
        let key = hash::to_u32s(&importer.name_digest(importer.decls[index].name));
        assert!(expected
            .insert(key, (name, importer.core(index as u32)))
            .is_none());
    }
    cert.exports
        .iter()
        .map(|&slot| {
            let name = cert.slots.rows[slot as usize].node.name;
            expected.remove(&name).expect("selected export by name")
        })
        .collect()
}

#[test]
fn measured_shape_matches_full_traces() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let mut generated = [false; 4];
    for &(label, source, names) in BATCHES {
        let cert = emit(source, names);
        let traces = circuit.traces(&cert, &vk).unwrap();
        let mut cells = 0;
        let mut lifted = 0u64;
        for (i, (trace, key)) in traces.iter().zip(&vk.inner.per_air).enumerate() {
            let Some(trace) = trace else { continue };
            let m = &trace.matrix;
            cells += m.values.len() as u64;
            let h = m.values.len() / m.width;
            lifted += (h.max(1 << vk.inner.params.l_skip) * key.num_interactions()) as u64;
            for (seen, name) in generated.iter_mut().zip([
                "abstraction-scope",
                "axiom-union",
                "axiom-subset",
                "poseidon2",
            ]) {
                *seen |= circuit.air_name(i) == Some(name);
            }
        }
        assert_eq!(
            circuit.measure_shape_owned(cert, &vk).unwrap(),
            (cells, (lifted + 1).next_power_of_two()),
            "{label}",
        );
    }
    assert_eq!(generated, [true; 4], "exercise all generated table kinds");
}

#[test]
fn streamed_lookups_match_full_matrices() {
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    for &(label, source, names) in BATCHES {
        vlean_prove::kernel::witness::check_streamed_lookups(&circuit, emit(source, names), &vk)
            .unwrap_or_else(|e| panic!("{label}: {e}"));
    }
}

#[test]
fn emitted_certificates_match_replay_commitments() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for &(_, source, names) in BATCHES {
        let (cert, mut importer) = emit_with_importer(source, names);
        let reference = vlean_refcheck::check(&cert).unwrap();
        for (export, (name, core)) in
            reference
                .exports
                .iter()
                .zip(expected_exports(&cert, &mut importer, names))
        {
            let replayed = hash::core(
                &hash::from_u32s(export.address),
                &hash::from_u32s(export.info),
                &hash::from_u32s(export.axioms),
            );
            assert_eq!(replayed, core, "{name}");
        }
        let traces = circuit
            .traces(&cert, &vk)
            .unwrap_or_else(|e| panic!("{names:?}: {e:?}"));
        let ctx = proving_ctx(&traces);
        engine.debug(&circuit.airs(), &ctx);
        for (index, expected) in [
            (IMPORTS_AIR, reference.import_chain),
            (EXPORTS_AIR, reference.export_root),
        ] {
            assert_eq!(
                traces[index].as_ref().unwrap().public_values,
                hash::from_u32s(expected)
            );
        }
        eprintln!("{names:?}: {} active AIRs", traces.iter().flatten().count());
    }
}

#[test]
fn every_provable_catalog_row_has_its_own_air() {
    // Each provable rule is implemented by exactly one standalone AIR or exactly one member of
    // one selector group; AIR names are unique and no group is named after a rule.
    let circuit = KernelCircuit::new();
    let catalog = vlean_cert::schema::catalog();
    for rule in &catalog.rules {
        let implementations: usize = circuit
            .tables()
            .iter()
            .map(|table| match table {
                vlean_circuit::Table::Single(spec) => usize::from(spec.name == rule.rule),
                vlean_circuit::Table::Group(group) => group
                    .members()
                    .iter()
                    .filter(|member| member.name == rule.rule)
                    .count(),
            })
            .sum();
        assert_eq!(
            implementations,
            usize::from(!rule.reference_only),
            "{}",
            rule.rule
        );
    }
    let names: Vec<&str> = circuit
        .tables()
        .iter()
        .map(vlean_circuit::Table::name)
        .collect();
    let unique: std::collections::BTreeSet<&str> = names.iter().copied().collect();
    assert_eq!(unique.len(), names.len());
    for table in circuit.tables() {
        if let vlean_circuit::Table::Group(group) = table {
            assert!(catalog.rule(&group.name).is_none(), "{}", group.name);
        }
    }
}

fn number(row: &RuleInstance, key: &str) -> u64 {
    let Field::Integer(n) = row.fields[key] else {
        unreachable!()
    };
    n
}

fn panic_message(payload: &(dyn Any + Send)) -> &str {
    payload
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or_default()
}

/// The AIR implementing `rule` and the rows of `rule` in it: every row of a standalone AIR with
/// `valid = 1`, or every row of a selector group whose selector for `rule` is set.
fn rule_rows(circuit: &KernelCircuit, traces: &Traces, rule: &str) -> (usize, Vec<usize>) {
    let (air, member) = circuit.locate(rule).unwrap();
    let matrix = &traces[air].as_ref().unwrap().matrix;
    let column = member.unwrap_or(0);
    let rows = matrix
        .values
        .chunks(matrix.width)
        .enumerate()
        .filter(|(_, row)| row[column] == F::ONE)
        .map(|(i, _)| i)
        .collect();
    (air, rows)
}

fn witness_column(circuit: &KernelCircuit, rule: &str, name: &str) -> usize {
    let (air, member) = circuit.locate(rule).unwrap();
    match &circuit.tables()[air - IMPORTS_AIR] {
        vlean_circuit::Table::Single(spec) => spec.input_column(name).unwrap(),
        vlean_circuit::Table::Group(group) => {
            let member = member.unwrap();
            group.member_columns(member)[group.members()[member].input_column(name).unwrap()]
        }
    }
}

fn remove_rule_rows(circuit: &KernelCircuit, traces: &mut Traces, rule: &str) {
    let (air, rows) = rule_rows(circuit, traces, rule);
    match circuit.locate(rule).unwrap().1 {
        None => traces[air] = None,
        Some(_) => {
            let matrix = &mut traces[air].as_mut().unwrap().matrix;
            let width = matrix.width;
            for row in rows {
                matrix.values[row * width..(row + 1) * width].fill(F::ZERO);
            }
        }
    }
}

fn reject_trace(engine: &Engine, circuit: &KernelCircuit, traces: &Traces, label: &str) {
    let payload = catch_unwind(AssertUnwindSafe(|| {
        engine.debug(&circuit.airs(), &proving_ctx(traces));
    }))
    .expect_err(label);
    let message = panic_message(&*payload);
    if message != "LogUp multiset equality check failed."
        && !message.contains("constraints had nonzero value on air ")
        && !message.contains("values didn't match on air ")
    {
        resume_unwind(payload);
    }
}

#[test]
fn trace_generation_checks_certificate_shape() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    let mut missing_field = emit(ETA_DOMAIN, &["witness"]);
    let eta = missing_field
        .rules
        .iter_mut()
        .find(|r| r.rule == "defeq-eta")
        .unwrap();
    assert!(eta.fields.remove("premise_2_rank").is_some());
    let error = circuit
        .traces(&missing_field, &vk)
        .map(drop)
        .expect_err("missing rank");
    assert!(
        error.to_string().contains("missing field premise_2_rank"),
        "{error:#}"
    );

    let mut interleaved = emit(PHASE, &["baseP"]);
    let expected = circuit.traces(&interleaved, &vk).unwrap();
    let levels = &mut interleaved.stores.levels;
    assert_eq!(levels.providers, 1);
    levels.providers = 2;
    for row in &mut levels.rows {
        row.tag = (row.seq % 2) as u32;
        row.seq /= 2;
    }
    let next = levels.rows.len() as u64;
    let extra = |id| Row {
        seq: id / 2,
        tag: (id % 2) as u32,
        node: Level {
            node: LevelNode::Zero,
            lpb: 0,
        },
    };
    levels.rows.extend([extra(next + 1), extra(next)]);
    let traces = circuit.traces(&interleaved, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    assert_eq!(
        traces[EXPORTS_AIR].as_ref().unwrap().public_values,
        expected[EXPORTS_AIR].as_ref().unwrap().public_values,
    );
    interleaved.stores.levels.rows.push(extra(next));
    let error = circuit
        .traces(&interleaved, &vk)
        .map(drop)
        .expect_err("duplicate sequence");
    assert!(
        error
            .to_string()
            .contains("sequence does not increase within provider"),
        "{error:#}"
    );
}

#[test]
fn boundary_air_checks_lazy_import_bindings() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    // Keep the baseP axiom import, and give it a local type expression whose
    // digest differs from the one in the opening. The batch uses neither type.
    let mut cert = emit(PHASE, &["baseProof"]);
    assert_eq!(cert.imports.len(), 1);
    let slot = cert.imports[0].slot;
    let different_type = cert
        .stores
        .expressions
        .rows
        .iter()
        .find(|r| matches!(r.node.node, ExprNode::Const { slot: id, .. } if id == slot))
        .unwrap()
        .id(cert.stores.expressions.providers)
        .unwrap();
    let providers = cert.slots.providers;
    cert.slots.rows.retain(|r| r.id(providers) == Some(slot));
    let axiom = &mut cert.slots.rows[0].node;
    assert_eq!(axiom.kind, SlotKind::Axiom);
    assert_ne!(axiom.ty, different_type);
    axiom.ty = different_type;
    cert.rules.clear();
    cert.exports.clear();
    cert.imports[0].bind_type = false;

    let mut traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    let remaining = witness_column(&circuit, "imports", "remaining");
    let row = &mut traces[IMPORTS_AIR].as_mut().unwrap().matrix.values;
    row[remaining] += F::ONE;
    reject_trace(&engine, &circuit, &traces, "extra live import in the count");
    traces[IMPORTS_AIR].as_mut().unwrap().matrix.values[remaining] -= F::ONE;

    // A wire certificate cannot set this flag for a non-definition. Change
    // the opening trace directly to exercise the AIR's independent guard.
    let (opening, spec) = circuit
        .tables()
        .iter()
        .enumerate()
        .find_map(|(i, table)| match table {
            vlean_circuit::Table::Single(spec)
                if spec.name == format!("import-opening-{}", vlean_circuit::store::AXIOM) =>
            {
                Some((i, spec))
            }
            _ => None,
        })
        .unwrap();
    let column = spec.input_column("bind-value").unwrap();
    traces[opening + 2].as_mut().unwrap().matrix.values[column] = F::ONE;
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "a value binding on an axiom import",
    );

    cert.imports[0].bind_type = true;
    let (traces, missing) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    assert!(missing
        .keys()
        .any(|(bus, _)| *bus == vlean_circuit::air::Bus::ExprHash.index()));
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "an imported type binding with the wrong digest",
    );
}

#[test]
fn delta_premises_must_agree_on_rank() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    let mut cert = emit(PHASE, PHASE_EXPORTS);
    let delta = cert
        .rules
        .iter_mut()
        .find(|row| row.rule == "red-delta" && number(row, "premise_0_rank") > 0)
        .unwrap();
    assert_eq!(
        number(delta, "premise_0_rank"),
        number(delta, "premise_1_rank")
    );
    delta
        .fields
        .insert("premise_1_rank".into(), Field::Integer(0));
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "delta premises at different ranks",
    );
}

#[test]
fn check_lambda_rejects_a_local_variable_left_by_abs_keep() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(PHASE, &["polyId"]);

    let mut lam = cert
        .rules
        .iter()
        .find(|rule| {
            if rule.rule != "check-lam" {
                return false;
            }
            let x = number(rule, "x");
            let ty = &cert.stores.expressions.rows[number(rule, "B_prime") as usize].node;
            matches!(ty.node, ExprNode::Pi { domain, body } if domain == x && body == x)
        })
        .unwrap()
        .clone();
    let (x, d, args, opened_type) = (
        number(&lam, "x"),
        number(&lam, "d"),
        number(&lam, "args"),
        number(&lam, "B_prime"),
    );
    let ExprNode::Fvar { level, ty } = cert.stores.expressions.rows[x as usize].node.node else {
        unreachable!()
    };

    // Abs permits keeping the local variable. Witness the identity on both
    // children of the body type, and then on the whole pi.
    for k in [0, 1] {
        cert.rules.push(RuleInstance {
            rule: "abs-keep".into(),
            fields: [
                ("e", x),
                ("A", ty),
                ("s", args),
                ("d", d),
                ("k", k),
                ("fv_level", level),
            ]
            .into_iter()
            .map(|(name, value)| (name.into(), Field::Integer(value)))
            .collect(),
            rank: None,
        });
    }
    cert.rules.push(RuleInstance {
        rule: "abs-pi".into(),
        fields: [
            ("e", opened_type),
            ("e_prime", opened_type),
            ("A", x),
            ("A_prime", x),
            ("b", x),
            ("b_prime", x),
            ("s", args),
            ("d", d),
            ("k", 0),
        ]
        .into_iter()
        .map(|(name, value)| (name.into(), Field::Integer(value)))
        .collect(),
        rank: None,
    });
    let rows = &mut cert.stores.expressions.rows;
    let mut ty = rows[number(&lam, "P") as usize].node.clone();
    ty.node = ExprNode::Pi {
        domain: number(&lam, "A"),
        body: opened_type,
    };
    ty.fvb = rows[opened_type as usize].node.fvb;
    assert!(ty.fvb > d);
    let seq = rows.len() as u64;
    rows.push(Row {
        seq,
        tag: 0,
        node: ty,
    });
    lam.fields.insert("P".into(), Field::Integer(seq));
    lam.fields.insert("B".into(), Field::Integer(opened_type));
    cert.rules.push(lam);

    let (traces, missing) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    assert!(
        !missing.is_empty()
            && missing
                .keys()
                .all(|(bus, _)| *bus == vlean_circuit::air::Bus::Range12.index())
    );
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "a check-lam result containing its local variable",
    );
}

#[test]
fn occurrence_evidence_uses_the_actual_expression_and_block_members() {
    use vlean_cert::{ArrayNode, ExpressionArray};

    let mut cert = emit(INDUCTIVES, &["Empty.rec"]);
    let expr = |id: u64| &cert.stores.expressions.rows[id as usize].node.node;
    let rec_slot = &cert.slots.rows[cert.exports[0] as usize].node;
    let ExprNode::Pi { domain: motive, .. } = *expr(rec_slot.ty) else {
        panic!("expected motive binder");
    };
    let ExprNode::Pi {
        domain: ind,
        body: sort,
    } = *expr(motive)
    else {
        panic!("expected motive");
    };
    let ExprNode::Const { slot, .. } = *expr(ind) else {
        panic!("expected the inductive constant");
    };
    let arrays = &mut cert.stores.expression_arrays;
    let nil = arrays
        .rows
        .iter()
        .find(|row| row.node.node == ArrayNode::Nil)
        .unwrap();
    let nil = nil.id(arrays.providers).unwrap();
    let block = arrays.rows.len() as u64;
    assert_eq!(arrays.providers, 1);
    arrays.rows.push(Row {
        seq: block,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc {
                prefix: nil,
                entry: ind,
            },
            len: 1,
            lbr: 0,
            fvb: 0,
        },
    });
    let row = |rule: &str, fields: &[(&str, u64)]| RuleInstance {
        rule: rule.to_owned(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.to_owned(), Field::Integer(v)))
            .collect(),
        rank: None,
    };
    cert.rules.extend([
        row("ind-member-nil", &[("block", nil), ("c", slot)]),
        row(
            "ind-member-snoc",
            &[
                ("block", block),
                ("p", nil),
                ("entry", ind),
                ("c", slot),
                ("t", slot),
                ("inner", 0),
                ("bit", 1),
            ],
        ),
        row(
            "occurs-const",
            &[("e", ind), ("block", block), ("c", slot), ("bit", 1)],
        ),
        row("occurs-leaf", &[("e", sort), ("block", block)]),
        row(
            "occurs-pi",
            &[
                ("e", motive),
                ("block", block),
                ("a", ind),
                ("b", sort),
                ("left", 1),
                ("right", 0),
                ("bit", 1),
            ],
        ),
    ]);

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    for (name, field, number) in [
        ("ind-member-snoc", "bit", 0),
        ("ind-member-snoc", "inner", 1),
        ("occurs-pi", "bit", 0),
        ("occurs-leaf", "e", ind),
    ] {
        let mut changed = cert.clone();
        changed
            .rules
            .iter_mut()
            .find(|row| row.rule == name)
            .unwrap()
            .fields
            .insert(field.into(), Field::Integer(number));
        assert!(vlean_refcheck::check(&changed).is_err(), "{name} {field}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &changed, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, &format!("{name} {field}"));
    }
}

#[test]
fn constructor_free_admission_checks_member_metadata() {
    use vlean_cert::{AxiomSet, Expression, SlotRole};

    let cert = emit(INDUCTIVES, &["Empty", "Empty.rec"]);
    let [ind, rec] = cert.exports.as_slice() else {
        panic!("expected the inductive and its recursor");
    };
    let (ind, rec) = (*ind as usize, *rec as usize);
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    let mut wrong_arity = cert.clone();
    wrong_arity.slots.rows[rec].node.u += 1;

    let mut wrong_rank = cert.clone();
    let SlotRole::Admitted { rank } = wrong_rank.slots.rows[rec].node.role else {
        panic!("expected an admitted recursor");
    };
    wrong_rank.slots.rows[rec].node.role = SlotRole::Admitted { rank: rank + 1 };

    let mut with_value = cert.clone();
    let member = &mut with_value.slots.rows[rec].node;
    member.value = Some(member.ty);

    let mut with_axioms = cert.clone();
    let ax = with_axioms.stores.axiom_sets.len() as u64;
    let address = hash::from_u32s([7; 8]);
    with_axioms.stores.axiom_sets.push(AxiomSet {
        id: ax,
        digest: hash::to_u32s(&hash::axiom_set(&[address]).unwrap()),
        addresses: Some(vec![hash::to_u32s(&address)]),
    });
    with_axioms.slots.rows[rec].node.ax = ax;

    let rec_type = cert.slots.rows[rec].node.ty;
    let expr = |id: u64| &cert.stores.expressions.rows[id as usize].node.node;
    let ExprNode::Pi {
        domain: motive,
        body: result,
    } = *expr(rec_type)
    else {
        panic!("expected recursor telescope");
    };
    let ExprNode::Pi {
        body: motive_sort, ..
    } = *expr(motive)
    else {
        panic!("expected motive telescope");
    };
    let ExprNode::Pi {
        body: motive_app, ..
    } = *expr(result)
    else {
        panic!("expected major premise binder");
    };
    let ExprNode::App { function, argument } = *expr(motive_app) else {
        panic!("expected motive application");
    };
    // Recompute the recursor's digest from the changed store through the
    // admission AIR. A stale explicit digest assertion would also reject.
    let omit_rec_digest = |cert: &mut Certificate| {
        cert.rules
            .retain(|r| r.rule != "digest" || number(r, "e") != rec_type);
    };
    let mut wrong_motive_sort = cert.clone();
    let zero = wrong_motive_sort
        .stores
        .levels
        .rows
        .iter()
        .find(|row| row.node.node == LevelNode::Zero)
        .unwrap()
        .seq;
    wrong_motive_sort.stores.expressions.rows[motive_sort as usize]
        .node
        .node = ExprNode::Sort { level: zero };
    for id in [motive_sort, motive, rec_type] {
        wrong_motive_sort.stores.expressions.rows[id as usize]
            .node
            .lpb = 0;
    }
    omit_rec_digest(&mut wrong_motive_sort);

    let mut swapped_indices = cert.clone();
    swapped_indices.stores.expressions.rows[motive_app as usize]
        .node
        .node = ExprNode::App {
        function: argument,
        argument: function,
    };
    omit_rec_digest(&mut swapped_indices);

    let mut not_sort = cert;
    let sort = not_sort.slots.rows[ind].node.ty;
    let exprs = &mut not_sort.stores.expressions;
    let seq = exprs.rows.len() as u64;
    assert_eq!(exprs.providers, 1);
    exprs.rows.push(Row {
        seq,
        tag: 0,
        node: Expression {
            node: ExprNode::Pi {
                domain: sort,
                body: sort,
            },
            ..exprs.rows[sort as usize].node
        },
    });
    not_sort.slots.rows[ind].node.ty = seq;

    for (label, witness) in [
        ("wrong recursor universe arity", wrong_arity),
        ("different member ranks", wrong_rank),
        ("recursor with a value", with_value),
        ("recursor with a nonempty axiom set", with_axioms),
        ("inductive type is not a sort", not_sort),
        (
            "motive sort does not use the elimination universe",
            wrong_motive_sort,
        ),
        ("swapped motive and major premise indices", swapped_indices),
    ] {
        assert!(vlean_refcheck::check(&witness).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &witness, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn direct_admission_checks_constructor_names_and_rule_order() {
    use vlean_cert::ArrayNode;

    let cert = emit(INDUCTIVES, &["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]);
    let [_, zero, succ, _] = cert.exports.as_slice() else {
        panic!("expected Nat and its members");
    };
    let block = cert.rules.iter().find(|r| r.rule == "adm-direct").unwrap();
    let rules = number(block, "rules") as usize;

    let mut duplicate = cert.clone();
    duplicate.slots.rows[*succ as usize].node.name = duplicate.slots.rows[*zero as usize].node.name;
    // Allow the altered name to flow into all block and member commitments.
    duplicate.rules.retain(|r| r.rule != "digest");

    let mut swapped = cert.clone();
    let arrays = &mut swapped.stores.expression_arrays.rows;
    let ArrayNode::Snoc {
        prefix,
        entry: rhs1,
    } = arrays[rules].node.node
    else {
        panic!("expected two constructor rules");
    };
    let ArrayNode::Snoc {
        prefix: nil,
        entry: rhs0,
    } = arrays[prefix as usize].node.node
    else {
        panic!("expected a rule prefix");
    };
    arrays[rules].node.node = ArrayNode::Snoc {
        prefix,
        entry: rhs0,
    };
    arrays[prefix as usize].node.node = ArrayNode::Snoc {
        prefix: nil,
        entry: rhs1,
    };

    let mut missing_positive = cert;
    missing_positive.rules.retain(|r| r.rule != "lp-succ");

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (label, witness) in [
        ("duplicate constructor name", duplicate),
        ("swapped recursor rules", swapped),
        ("missing large elimination evidence", missing_positive),
    ] {
        assert!(vlean_refcheck::check(&witness).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &witness, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn recursor_and_level_prefixes_require_their_complete_headers() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (name, expected) in [("True.rec", F::ONE), ("SmallChoice.rec", F::ZERO)] {
        let cert = emit(INDUCTIVES, &[name]);
        let mut traces = circuit.traces(&cert, &vk).unwrap();
        let (air, rows) = rule_rows(&circuit, &traces, "direct-start");
        let k = witness_column(&circuit, "direct-start", "hash-k");
        let matrix = &mut traces[air].as_mut().unwrap().matrix;
        let index = rows[0] * matrix.width + k;
        assert_eq!(matrix.values[index], expected);
        matrix.values[index] = F::ONE - expected;
        reject_trace(&engine, &circuit, &traces, name);
    }

    let cert = emit(PHASE, PHASE_EXPORTS);
    let mut traces = circuit.traces(&cert, &vk).unwrap();
    let (air, rows) = rule_rows(&circuit, &traces, "digest-level-list");
    let total = witness_column(&circuit, "digest-level-list", "total");
    let id = witness_column(&circuit, "digest-level-list", "id");
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let row = rows
        .into_iter()
        .find(|r| {
            matrix.values[r * matrix.width + id] == F::ZERO
                && matrix.values[r * matrix.width + total] != F::ZERO
        })
        .expect("a nonempty list uses the empty prefix");
    // Keep the state for the original length while advertising a different length.
    matrix.values[row * matrix.width + total] += F::ONE;
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "level prefix from another total",
    );
}

#[test]
fn direct_proposition_admission_requires_the_appropriate_elimination() {
    let mut wrong_mode = emit(INDUCTIVES, &["True.rec"]);
    let block = wrong_mode
        .rules
        .iter_mut()
        .find(|r| r.rule == "adm-direct-prop")
        .unwrap();
    block.rule = "adm-direct".into();

    let mut excessive_elimination = emit(INDUCTIVES, &["SmallChoice.rec"]);
    let rec = excessive_elimination.exports[0] as usize;
    excessive_elimination.slots.rows[rec].node.u += 1;

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (label, witness) in [
        ("positive-sort admission for a proposition", wrong_mode),
        (
            "large elimination for a proposition with two constructors",
            excessive_elimination,
        ),
    ] {
        assert!(vlean_refcheck::check(&witness).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &witness, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn external_constructor_domains_use_earlier_ranks_and_shifted_universes() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    let mut reordered = emit(INDUCTIVES, &["Nat", "NatBox.rec"]);
    let before = vlean_refcheck::check(&reordered).unwrap();
    reordered.rules.reverse();
    assert_eq!(vlean_refcheck::check(&reordered).unwrap(), before);
    let traces = circuit.traces(&reordered, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    let mut same_rank = reordered;
    let head = same_rank
        .rules
        .iter()
        .find(|r| r.rule == "ctor-field")
        .unwrap();
    let inductive = number(head, "c");
    let rank = same_rank
        .rules
        .iter()
        .find(|r| r.rule == "adm-direct" && number(r, "c") == inductive)
        .unwrap()
        .rank;
    same_rank
        .rules
        .iter_mut()
        .find(|r| r.rule == "ctor-field")
        .unwrap()
        .rank = rank;

    let mut unshifted = emit(INDUCTIVES, &["UniverseBox.rec"]);
    let old = unshifted.rules.len();
    unshifted.rules.retain(|r| r.rule != "linst-sort");
    assert!(unshifted.rules.len() < old);

    for (label, witness) in [
        ("field check at the block's admission rank", same_rank),
        ("missing universe shift for external field", unshifted),
    ] {
        assert!(vlean_refcheck::check(&witness).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &witness, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn telescope_opening_binds_the_prefix_and_substituted_result() {
    // A spare copy of an honest `open-tele-snoc` row provides a fact nothing consumes, so a
    // mutated copy is rejected by the row's own checks alone.
    let honest = emit(INDUCTIVES, &["Acc.rec"]);
    let step = honest
        .rules
        .iter()
        .filter(|row| row.rule == "open-tele-snoc")
        .find(|row| number(row, "result") != number(row, "t"))
        .expect("a telescope step with a substituted result")
        .clone();
    let rank = step.rank.unwrap();
    let mut spare = honest.clone();
    spare.rules.push(step.clone());

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&spare).unwrap();
    let traces = circuit.traces(&spare, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    for (field, value) in [
        ("result", number(&step, "t")),
        ("xs", number(&step, "p")),
        ("premise_0_rank", rank),
    ] {
        let mut mutated = spare.clone();
        mutated
            .rules
            .last_mut()
            .unwrap()
            .fields
            .insert(field.into(), Field::Integer(value));
        assert!(vlean_refcheck::check(&mutated).is_err(), "{field}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &mutated, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, field);
    }
}

#[test]
fn block_relative_hash_uses_the_first_slot_position_and_preserves_external_addresses() {
    use vlean_cert::{ArrayNode, ExpressionArray};

    let (mut cert, importer) = emit_with_importer(INDUCTIVES, &["Nat", "NatBox.mk"]);
    let ctor = &cert.slots.rows[cert.exports[1] as usize].node;
    let e = ctor.ty;
    let ExprNode::Pi { domain, body } = cert.stores.expressions.rows[e as usize].node.node else {
        panic!("expected unary constructor type");
    };
    let arrays = &mut cert.stores.expression_arrays;
    let nil = arrays
        .rows
        .iter()
        .find(|r| r.node.node == ArrayNode::Nil)
        .unwrap()
        .seq;
    assert_eq!(arrays.providers, 1);
    let mut snoc = |prefix, entry, len| {
        let id = arrays.rows.len() as u64;
        arrays.rows.push(Row {
            seq: id,
            tag: 0,
            node: ExpressionArray {
                node: ArrayNode::Snoc { prefix, entry },
                len,
                lbr: 0,
                fvb: 0,
            },
        });
        id
    };
    let singleton = snoc(nil, body, 1);
    let two_members = snoc(singleton, domain, 2);
    let repeated = snoc(two_members, domain, 3);

    let levels = hash::level_list(&[]).unwrap();
    let first = hash::expr_self(0, &levels).unwrap();
    let second = hash::expr_self(1, &levels).unwrap();
    let nat_addr = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "Nat")
        .unwrap()
        .address;
    let external = hash::expr_const(&nat_addr, &levels);
    for (block, digest) in [
        (singleton, hash::expr_pi(&external, &first)),
        (two_members, hash::expr_pi(&second, &first)),
        (repeated, hash::expr_pi(&second, &first)),
    ] {
        cert.rules.push(RuleInstance {
            rule: "bldigest".into(),
            fields: [
                ("e".into(), Field::Integer(e)),
                ("block".into(), Field::Integer(block)),
                ("D".into(), Field::Digest(hash::to_u32s(&digest))),
            ]
            .into_iter()
            .collect(),
            rank: None,
        });
    }

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    let mut legacy = cert.clone();
    let header = hash::header(hash::tag::EXPR_PI, &[]).unwrap();
    let legacy_digest = hash::compress(&header, &hash::compress(&second, &first));
    legacy
        .rules
        .last_mut()
        .unwrap()
        .fields
        .insert("D".into(), Field::Digest(hash::to_u32s(&legacy_digest)));
    assert!(vlean_refcheck::check(&legacy).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &legacy, &vk).unwrap();
    reject_trace(&engine, &circuit, &traces, "header-last Pi expression");
    let third = hash::expr_self(2, &levels).unwrap();
    cert.rules.last_mut().unwrap().fields.insert(
        "D".into(),
        Field::Digest(hash::to_u32s(&hash::expr_pi(&third, &first))),
    );
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "later duplicate of a block slot",
    );
}

#[test]
fn inductive_application_checks_the_member_prefix_and_index_evidence() {
    use vlean_cert::{ArrayNode, ExpressionArray};

    let mut cert = emit(INDUCTIVES, &["Nat", "NatBox.mk"]);
    let field = cert.rules.iter().find(|r| r.rule == "ctor-field").unwrap();
    let (head, argument, block) = (
        number(field, "self"),
        number(field, "A"),
        number(field, "block"),
    );
    let ExprNode::Const { slot, levels } = cert.stores.expressions.rows[head as usize].node.node
    else {
        panic!("expected inductive constant");
    };
    let ctor_type = cert.slots.rows[cert.exports[1] as usize].node.ty;
    let expressions = &mut cert.stores.expressions;
    let e = expressions.rows.len() as u64;
    assert_eq!(expressions.providers, 1);
    let mut application = expressions.rows[head as usize].node.clone();
    application.node = ExprNode::App {
        function: head,
        argument,
    };
    expressions.rows.push(Row {
        seq: e,
        tag: 0,
        node: application,
    });

    let local_id = expressions.rows.len() as u64;
    let mut local = expressions.rows[argument as usize].node.clone();
    local.node = ExprNode::Fvar {
        level: 0,
        ty: argument,
    };
    local.fvb = 1;
    expressions.rows.push(Row {
        seq: local_id,
        tag: 0,
        node: local,
    });
    let arrays = &mut cert.stores.expression_arrays;
    let ArrayNode::Snoc { prefix: nil, .. } = arrays.rows[block as usize].node.node else {
        panic!("expected one-member occurrence context");
    };
    let args = arrays.rows.len() as u64;
    assert_eq!(arrays.providers, 1);
    arrays.rows.push(Row {
        seq: args,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc {
                prefix: nil,
                entry: argument,
            },
            len: 1,
            lbr: 0,
            fvb: 0,
        },
    });
    let local_args = arrays.rows.len() as u64;
    arrays.rows.push(Row {
        seq: local_args,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc {
                prefix: nil,
                entry: local_id,
            },
            len: 1,
            lbr: 0,
            fvb: 1,
        },
    });
    let row = |rule: &str, fields: &[(&str, u64)]| RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(k, v)| (k.into(), Field::Integer(v)))
            .collect(),
        rank: None,
    };
    cert.rules.extend([
        row("spine-head", &[("e", head), ("as", nil)]),
        row(
            "spine-app",
            &[
                ("e", e),
                ("f", head),
                ("h", head),
                ("a", argument),
                ("as", nil),
                ("as_prime", args),
            ],
        ),
        row(
            "get-last",
            &[("a", block), ("p", nil), ("i", 0), ("e", head)],
        ),
        row("ind-args-base", &[("params", nil), ("block", block)]),
        row(
            "ind-args-snoc",
            &[
                ("args", args),
                ("p", nil),
                ("x", argument),
                ("params", nil),
                ("block", block),
            ],
        ),
        row(
            "ind-app",
            &[
                ("e", e),
                ("head", head),
                ("args", args),
                ("params", nil),
                ("block", block),
                ("c", slot),
                ("i", 0),
                ("member", head),
                ("levels", levels),
                ("nidx", 1),
            ],
        ),
    ]);

    cert.rules.extend([
        row("ind-member-nil", &[("block", nil), ("c", slot)]),
        row(
            "ind-member-snoc",
            &[
                ("block", block),
                ("p", nil),
                ("entry", head),
                ("t", slot),
                ("c", slot),
                ("inner", 0),
                ("bit", 1),
            ],
        ),
        row(
            "occurs-const",
            &[("e", head), ("block", block), ("c", slot), ("bit", 1)],
        ),
        row(
            "occurs-pi",
            &[
                ("e", ctor_type),
                ("block", block),
                ("a", argument),
                ("b", head),
                ("left", 0),
                ("right", 1),
                ("bit", 1),
            ],
        ),
        row(
            "ind-app",
            &[
                ("e", head),
                ("head", head),
                ("args", nil),
                ("params", nil),
                ("block", block),
                ("c", slot),
                ("i", 0),
                ("member", head),
                ("levels", levels),
                ("nidx", 0),
            ],
        ),
        row("inst-skip", &[("e", head), ("s", local_args), ("k", 0)]),
    ]);
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    for (field, value) in [("nidx", 0), ("params", args), ("member", argument)] {
        let mut changed = cert.clone();
        changed
            .rules
            .iter_mut()
            .find(|r| r.rule == "ind-app" && number(r, "e") == e)
            .unwrap()
            .fields
            .insert(field.into(), Field::Integer(value));
        assert!(vlean_refcheck::check(&changed).is_err(), "{field}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &changed, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, field);
    }
}

#[test]
fn higher_order_recursive_fields_need_block_free_domains_and_an_inductive_target() {
    // `LeftTree.branch : (Nat → RightTree) → LeftTree`. `FamilyHyps` is the only check of
    // strict positivity: the opened field ends in `IndApp` of a block member, and the domains
    // of its argument telescope have no block occurrence.
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["LeftTree.rec", "RightTree.rec"]);
    vlean_refcheck::check(&honest).unwrap();
    let traces = circuit.traces(&honest, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let field = honest
        .rules
        .iter()
        .filter(|r| r.rule == "family-hyps-rec")
        .find(|r| {
            honest.stores.expression_arrays.rows[number(r, "argument_domains") as usize]
                .node
                .len
                > 0
        })
        .expect("a higher-order recursive field");
    let (terminal, domains) = (number(field, "terminal"), number(field, "argument_domains"));
    for (label, evidence) in [
        (
            "recursive field without an inductive target",
            Box::new(move |r: &RuleInstance| r.rule == "ind-app" && number(r, "e") == terminal)
                as Box<dyn Fn(&RuleInstance) -> bool>,
        ),
        (
            "recursive field without block-free argument domains",
            Box::new(move |r: &RuleInstance| {
                r.rule == "array-occurs-snoc" && number(r, "xs") == domains
            }),
        ),
    ] {
        let mut cert = honest.clone();
        let len = cert.rules.len();
        cert.rules.retain(|r| !evidence(r));
        assert!(cert.rules.len() < len, "{label}");
        assert!(vlean_refcheck::check(&cert).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn admission_intervals_cannot_interleave() {
    let mut cert = emit(INDUCTIVES, &["Empty.rec", "Nat.rec", "NatBox.rec"]);
    // The last row is the `NatBox` admission, which closes the batch's last interval.
    let last_rank = cert.rules.iter().filter_map(|row| row.rank).max().unwrap();
    assert!(cert
        .rules
        .iter()
        .any(|row| row.rule == "adm-direct" && row.rank == Some(last_rank)));
    let owner = number(
        cert.rules.iter().find(|r| r.rule == "ctor-field").unwrap(),
        "block",
    );
    let row = |first, last| RuleInstance {
        rule: "admission-span".into(),
        fields: [
            ("first".into(), Field::Integer(first)),
            ("last".into(), Field::Integer(last)),
            ("owner".into(), Field::Integer(owner)),
        ]
        .into_iter()
        .collect(),
        rank: None,
    };
    cert.rules.push(row(last_rank + 1, last_rank + 8));
    cert.rules.push(row(last_rank + 9, last_rank + 10));

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    for interval in [
        (last_rank, last_rank + 1),
        (last_rank + 4, last_rank + 7),
        (0, 1),
    ] {
        let mut changed = cert.clone();
        changed.rules.push(row(interval.0, interval.1));
        assert!(vlean_refcheck::check(&changed).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &changed, &vk).unwrap();
        reject_trace(
            &engine,
            &circuit,
            &traces,
            "overlapping or invalid admission interval",
        );
    }
}

#[test]
fn staged_families_require_completion_and_exact_recursor_construction() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let eq = emit(INDUCTIVES, &["Eq.rec"]);
    let prod = emit(INDUCTIVES, &["Prod.rec"]);
    let exists = emit(INDUCTIVES, &["Exists.rec"]);
    assert!(eq.imports.is_empty());
    assert!(prod.imports.is_empty());

    let mut traces = circuit.traces(&eq, &vk).unwrap();
    let remaining = witness_column(&circuit, "imports", "remaining");
    traces[IMPORTS_AIR].as_mut().unwrap().matrix.values[remaining] = F::ONE;
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "nonzero count on an empty import fold",
    );

    let without_rule = |mut cert: Certificate, rule: &str| {
        let before = cert.rules.len();
        cert.rules.retain(|row| row.rule != rule);
        assert!(cert.rules.len() < before, "{rule}");
        cert
    };
    let mut different_stage = eq.clone();
    let type_stage = different_stage
        .rules
        .iter_mut()
        .find(|row| row.rule == "adm-family-type")
        .unwrap();
    let last = number(type_stage, "last");
    type_stage
        .fields
        .insert("last".into(), Field::Integer(last + 1));

    let mut wrong_rhs = eq.clone();
    let rec_ty = wrong_rhs.slots.rows[wrong_rhs.exports[0] as usize].node.ty;
    let header = wrong_rhs
        .rules
        .iter_mut()
        .find(|row| row.rule == "family-ctor")
        .unwrap();
    header.fields.insert("rhs".into(), Field::Integer(rec_ty));

    let mut invalid_k = prod.clone();
    invalid_k
        .rules
        .iter_mut()
        .find(|row| row.rule == "adm-family")
        .unwrap()
        .fields
        .insert("has_k".into(), Field::Integer(1));

    let mut omitted_k = eq.clone();
    omitted_k
        .rules
        .iter_mut()
        .find(|r| r.rule == "adm-family")
        .unwrap()
        .fields
        .insert("has_k".into(), Field::Integer(0));
    let mut fake_erasure = exists.clone();
    fake_erasure
        .rules
        .iter_mut()
        .find(|r| r.rule == "family-fields-prop")
        .unwrap()
        .fields
        .insert("visible".into(), Field::Integer(1));

    for (label, cert) in [
        (
            "missing reserved admission interval",
            without_rule(eq.clone(), "admission-span"),
        ),
        (
            "missing staged type fact",
            without_rule(eq, "adm-family-type"),
        ),
        ("different completion endpoint", different_stage),
        (
            "missing constructor field check",
            without_rule(prod, "family-fields-snoc"),
        ),
        ("recursor rule without its binders", wrong_rhs),
        ("K claimed for a field-bearing type", invalid_k),
        ("K omitted for equality", omitted_k),
        ("a hidden witness claimed as a result index", fake_erasure),
    ] {
        assert!(vlean_refcheck::check(&cert).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn higher_order_fields_bind_positivity_and_the_recursive_call() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["Acc.rec"]);
    assert!(honest.imports.is_empty());
    let expected = vlean_refcheck::check(&honest).unwrap();
    let mut reordered = honest.clone();
    reordered.rules.reverse();
    assert_eq!(vlean_refcheck::check(&reordered).unwrap(), expected);
    let traces = circuit.traces(&reordered, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    for (field, from) in [
        ("argument_domains", "args"),
        ("call_body", "hyp_body"),
        ("rec_at_ix", "rec_applied"),
        ("previous_fields", "fields"),
    ] {
        let mut cert = honest.clone();
        let row = cert
            .rules
            .iter_mut()
            .find(|r| r.rule == "family-hyps-rec")
            .unwrap();
        let value = number(row, from);
        assert_ne!(number(row, field), value);
        row.fields.insert(field.into(), Field::Integer(value));
        assert!(vlean_refcheck::check(&cert).is_err(), "{field}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, field);
    }
}

#[test]
fn inductive_telescope_requires_the_checked_annotation_payload() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(INDUCTIVES, &["AnnotatedField.rec"]);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    let row = cert
        .rules
        .iter_mut()
        .find(|row| row.rule == "annotation-step")
        .unwrap();
    row.fields
        .insert("out".into(), Field::Integer(number(row, "e")));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "annotation payload replaces itself",
    );
}

#[test]
fn iota_requires_the_authenticated_rule_at_its_position() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for declarations in [&["computedValue"][..], &["Bool.rec", "computedValue"][..]] {
        let mut cert = emit(INDUCTIVES, declarations);
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        let row = cert
            .rules
            .iter_mut()
            .find(|r| r.rule == "red-iota")
            .unwrap();
        assert_eq!(number(row, "j"), 0);
        row.fields.insert("j".into(), Field::Integer(1));
        assert!(vlean_refcheck::check(&cert).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(
            &engine,
            &circuit,
            &traces,
            "recursor rule at a different position",
        );
    }
}

#[test]
fn imported_rule_chain_rejects_an_unused_branch() {
    use vlean_circuit::air::Bus;
    use vlean_prove::kernel::interactions::collect_lookups;
    use vlean_prove::kernel::witness::assign_multiplicities;

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["computedValue"]);
    let mut traces = circuit.traces(&honest, &vk).unwrap();
    let rule = format!("import-opening-{}", vlean_circuit::store::REC);
    let (opening, rows) = rule_rows(&circuit, &traces, &rule);
    let row = rows[0];
    for name in ["k", "num_rules"] {
        let col = witness_column(&circuit, &rule, name);
        let mut bad = traces.clone();
        let matrix = &mut bad[opening].as_mut().unwrap().matrix;
        let input = &mut matrix.values[row * matrix.width + col];
        *input = if name == "k" {
            F::ONE - *input
        } else {
            *input + F::ONE
        };
        reject_trace(&engine, &circuit, &bad, name);
    }
    let air = (0..traces.len())
        .find(|&i| circuit.air_name(i) == Some("recursor-rule-chain"))
        .unwrap();
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let width = matrix.width;
    let duplicate = matrix.values[width..2 * width].to_vec();
    matrix.values.extend(duplicate);
    let height = (matrix.values.len() / width).next_power_of_two();
    matrix.values.resize(width * height, F::ZERO);
    let mut counts = collect_lookups(&vk, &traces);
    assign_multiplicities(&circuit, &vk, &mut traces, &mut counts);
    counts.retain(|_, count| *count != F::ZERO);
    assert!(!counts.is_empty());
    assert!(counts.keys().all(|(bus, _)| *bus == Bus::RecChain.index()));
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "unused imported recursor rule chain branch",
    );
}

#[test]
fn k_reduction_requires_proof_equality_at_an_earlier_rank() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(INDUCTIVES, &["Eq.rec", "computedIdentity"]);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "red-iota-k")
        .unwrap();
    assert_ne!(number(row, "major"), number(row, "major_reduced"));
    row.fields
        .insert("premise_4_rank".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "K reduction without checked proof equality",
    );
}

#[test]
fn k_reduction_requires_the_recursors_inductive() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["Eq.rec", "computedIdentity"]);
    let row = honest
        .rules
        .iter()
        .find(|r| r.rule == "red-iota-k")
        .unwrap();
    let (k, family, head) = (
        number(row, "k"),
        number(row, "family_slot"),
        number(row, "family_head"),
    );
    let parent = |r: &RuleInstance| {
        r.rule == "ctor-parent" && number(r, "k") == k && number(r, "c") == family
    };
    assert!(honest.rules.iter().any(parent));

    // Without the constructor's parent row, nothing provides the K row's `CtorOf` lookup.
    let mut missing = honest.clone();
    missing.rules.retain(|r| !parent(r));
    assert!(vlean_refcheck::check(&missing).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &missing, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "K reduction without its parent row",
    );

    // Name another inductive, with a matching `const` head, as the major type's inductive.
    let mut other = honest;
    let slots = other.slots.providers;
    let substitute = other
        .slots
        .rows
        .iter()
        .filter(|s| s.node.kind == SlotKind::Inductive)
        .map(|s| s.id(slots).unwrap())
        .find(|&id| id != family)
        .unwrap();
    let exprs = &mut other.stores.expressions;
    assert_eq!(exprs.providers, 1);
    let mut replacement = exprs.rows[head as usize].clone();
    let ExprNode::Const { slot, .. } = &mut replacement.node.node else {
        panic!("K family head is not a constant");
    };
    *slot = substitute;
    replacement.seq = exprs.rows.len() as u64;
    exprs.rows.push(replacement);
    let new_head = exprs.rows.len() as u64 - 1;
    let row = other
        .rules
        .iter_mut()
        .find(|r| r.rule == "red-iota-k")
        .unwrap();
    row.fields
        .insert("family_slot".into(), Field::Integer(substitute));
    row.fields
        .insert("family_head".into(), Field::Integer(new_head));
    assert!(vlean_refcheck::check(&other).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &other, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "K reduction on another inductive's proof",
    );
}

#[test]
fn unit_equality_requires_constructor_membership() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(INDUCTIVES, &["convertedTicketValue"]);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "ctor-parent")
        .unwrap();
    row.fields.insert("i".into(), Field::Integer(1));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "unit constructor from a different member position",
    );
}

fn mutual_member_opening() -> (Certificate, vlean_import::BlockStats) {
    let members = ["LeftIndex", "RightIndex"];
    let (mut cert, mut importer) = emit_with_importer(INDUCTIVES, &members);
    let first = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == members[0])
        .unwrap();
    let block = importer.blocks[first.block.unwrap() as usize].clone();
    for (i, name) in members.into_iter().enumerate() {
        let name = importer
            .decls
            .iter()
            .find(|d| importer.name_string(d.name) == name)
            .unwrap()
            .name;
        let digest = hash::to_u32s(&importer.name_digest(name));
        let slot = cert
            .slots
            .rows
            .iter()
            .find(|r| r.node.name == digest)
            .unwrap();
        let fields = [
            ("c", slot.seq),
            ("u", block.universes),
            ("params", block.params),
            ("count", block.types as u64),
            ("i", i as u64),
        ];
        cert.rules.push(RuleInstance {
            rule: "block-type".into(),
            fields: fields
                .map(|(key, value)| (key.into(), Field::Integer(value)))
                .into_iter()
                .chain([
                    (
                        "specs".into(),
                        Field::Digests(block.member_specs.iter().map(hash::to_u32s).collect()),
                    ),
                    (
                        "interfaces".into(),
                        Field::Digest(hash::to_u32s(&block.interfaces)),
                    ),
                ])
                .collect(),
            rank: None,
        });
    }
    (cert, block)
}

#[test]
fn mutual_member_opening_authenticates_its_header_and_position() {
    let (cert, _) = mutual_member_opening();
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let mut wrong_specs = cert.clone();
    let Field::Digests(specs) = wrong_specs
        .rules
        .last_mut()
        .unwrap()
        .fields
        .get_mut("specs")
        .unwrap()
    else {
        unreachable!()
    };
    specs.swap(0, 1);
    assert!(vlean_refcheck::check(&wrong_specs).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &wrong_specs, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "member specifications in the wrong order",
    );
    for n in [1, 3] {
        let mut bad = cert.clone();
        let Field::Digests(specs) = bad
            .rules
            .last_mut()
            .unwrap()
            .fields
            .get_mut("specs")
            .unwrap()
        else {
            unreachable!()
        };
        specs.resize(n, [0; 8]);
        assert!(vlean_refcheck::check(&bad).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(
            &engine,
            &circuit,
            &traces,
            "incorrect number of member specs",
        );
    }
    for (key, value) in [("i", 0), ("count", 3), ("params", 0), ("u", 0)] {
        let mut bad = cert.clone();
        let row = bad.rules.last_mut().unwrap();
        assert_ne!(number(row, key), value);
        row.fields.insert(key.into(), Field::Integer(value));
        assert!(vlean_refcheck::check(&bad).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, key);
    }
}

#[test]
fn nested_specialization_uses_the_source_telescope_and_universes() {
    let (mut cert, block) = mutual_member_opening();
    let c = number(cert.rules.last().unwrap(), "c");
    let source = cert
        .rules
        .iter()
        .find(|r| r.rule == "adm-family" && number(r, "c") == c)
        .unwrap();
    let rank = source.rank.unwrap();
    let ty = cert.slots.rows[c as usize].node.ty;
    let shifted = number(source, "t_shifted");
    let universes = number(source, "shifted");
    let args = number(source, "params");
    let open = cert
        .rules
        .iter()
        .find(|r| {
            r.rule == "open-tele-snoc"
                && number(r, "t") == shifted
                && number(r, "args") == args
                && number(r, "pi") == shifted
        })
        .unwrap();
    let tail = number(open, "body");
    let instance = number(open, "result");
    let nil = number(open, "nil");
    let x = number(open, "x");
    let row = |rule: &str, scalars: &[(&str, u64)], rank| RuleInstance {
        rule: rule.into(),
        fields: scalars
            .iter()
            .map(|&(key, value)| (key.into(), Field::Integer(value)))
            .collect(),
        rank,
    };
    cert.rules.extend([
        row("pi-tail-nil", &[("t", tail)], None),
        row(
            "pi-tail-step",
            &[("t", shifted), ("body", tail), ("tail", tail), ("n", 1)],
            None,
        ),
        row("locals-after-nil", &[("xs", nil), ("d", 0)], None),
        row("close-pi-nil", &[("e", instance), ("xs", nil)], None),
        row("reverse-nil", &[("xs", nil)], None),
        row("concat-nil", &[("a", args), ("b", nil)], None),
        row(
            "reverse-snoc",
            &[
                ("xs", args),
                ("p", nil),
                ("x", x),
                ("prev", nil),
                ("nil", nil),
                ("args", args),
                ("out", args),
            ],
            None,
        ),
    ]);
    let mut copy = row(
        "nested-copy-type",
        &[
            ("c", c),
            ("u", block.universes),
            ("np", block.params),
            ("count", block.types as u64),
            ("i", 1),
            ("t", ty),
            ("us", universes),
            ("args", args),
            ("reversed", args),
            ("params", nil),
            ("shifted", shifted),
            ("tail", tail),
            ("instance", instance),
            ("out", instance),
            ("premise_0_rank", rank),
        ],
        Some(rank + 1),
    );
    copy.fields
        .insert("root".into(), Field::Digest(hash::to_u32s(&block.address)));
    let mirror = simplifying_mirror(&cert);
    cert.rules.extend(mirror);
    cert.rules.push(copy);
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    for (key, value) in [
        ("args", nil),
        ("shifted", ty),
        ("tail", shifted),
        ("out", shifted),
        ("premise_0_rank", rank + 1),
    ] {
        let mut bad = cert.clone();
        let row = bad.rules.last_mut().unwrap();
        assert_ne!(number(row, key), value);
        row.fields.insert(key.into(), Field::Integer(value));
        assert!(vlean_refcheck::check(&bad).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, key);
    }
}

#[test]
fn nested_site_discovers_and_reuses_its_container_template() {
    use vlean_cert::{ArrayNode, ExpressionArray};

    let (mut cert, mut importer) = emit_with_importer(INDUCTIVES, &["ComputedList"]);
    let list_decl = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "List")
        .unwrap();
    let source_block = importer.blocks[list_decl.block.unwrap() as usize].clone();
    let root = hash::to_u32s(&source_block.address);
    let name = hash::to_u32s(&importer.name_digest(list_decl.name));
    let list = cert
        .slots
        .rows
        .iter()
        .find(|s| s.node.name == name)
        .unwrap()
        .seq;
    let imp = cert.imports.iter().find(|imp| imp.slot == list).unwrap();
    let meta = ["num_params", "num_indices", "num_ctors", "is_rec"].map(|key| {
        let Field::Integer(value) = imp.info_fields[key] else {
            panic!("expected an inductive scalar")
        };
        value
    });
    let [np, ni, nctors, is_rec] = meta;
    let expressions = &cert.stores.expressions.rows;
    let (e, head, nat) = expressions
        .iter()
        .find_map(|row| {
            let ExprNode::App { function, argument } = row.node.node else {
                return None;
            };
            matches!(expressions[function as usize].node.node, ExprNode::Const { slot, .. } if slot == list)
                .then_some((row.seq, function, argument))
        })
        .unwrap();
    let ExprNode::Const {
        slot: nat_slot,
        levels: nat_levels,
    } = expressions[nat as usize].node.node
    else {
        panic!("expected Nat as the container parameter")
    };
    let ExprNode::Const {
        levels: list_levels,
        ..
    } = expressions[head as usize].node.node
    else {
        unreachable!()
    };
    let constant_digest = |slot, levels: &[hash::Digest]| {
        let address = cert
            .imports
            .iter()
            .find(|imp| imp.slot == slot)
            .unwrap()
            .address;
        hash::expr_const(
            &hash::from_u32s(address),
            &hash::level_list(levels).unwrap(),
        )
    };
    let template_digest = hash::to_u32s(&hash::expr_app(
        &constant_digest(list, &[hash::level_zero()]),
        &constant_digest(nat_slot, &[]),
    ));
    let arrays = &mut cert.stores.expression_arrays;
    let nil = arrays
        .rows
        .iter()
        .find(|row| row.node.node == ArrayNode::Nil)
        .unwrap()
        .seq;
    let block = arrays.rows.len() as u64;
    arrays.rows.push(Row {
        seq: block,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc {
                prefix: nil,
                entry: nat,
            },
            len: 1,
            lbr: 0,
            fvb: 0,
        },
    });
    let row = |rule: &str, fields: &[(&str, u64)], rank| RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(key, value)| (key.into(), Field::Integer(value)))
            .collect(),
        rank,
    };
    cert.rules
        .push(row("spine-head", &[("e", head), ("as", nil)], None));
    cert.rules.push(row(
        "spine-app",
        &[
            ("e", e),
            ("f", head),
            ("a", nat),
            ("h", head),
            ("as", nil),
            ("as_prime", block),
        ],
        None,
    ));
    for (slot, bit) in [(nat_slot, 1), (list, 0)] {
        cert.rules
            .push(row("ind-member-nil", &[("c", slot), ("block", nil)], None));
        cert.rules.push(row(
            "ind-member-snoc",
            &[
                ("c", slot),
                ("block", block),
                ("p", nil),
                ("entry", nat),
                ("t", nat_slot),
                ("inner", 0),
                ("bit", bit),
            ],
            None,
        ));
    }
    cert.rules.extend([
        row(
            "occurs-const",
            &[("c", nat_slot), ("block", block), ("e", nat), ("bit", 1)],
            None,
        ),
        row("array-occurs-nil", &[("xs", nil), ("block", block)], None),
        row(
            "array-occurs-snoc",
            &[
                ("xs", block),
                ("block", block),
                ("p", nil),
                ("e", nat),
                ("head", 1),
                ("inner", 0),
                ("bit", 1),
            ],
            None,
        ),
        row("concat-nil", &[("a", block), ("b", nil)], None),
        row(
            "nested-site-replace",
            &[
                ("e", e),
                ("head", head),
                ("all", block),
                ("block", block),
                ("c", list),
                ("np", np),
                ("ni", ni),
                ("nctors", nctors),
                ("is_rec", is_rec),
                ("params", block),
                ("indices", nil),
                ("premise_0_rank", 0),
            ],
            Some(1),
        ),
    ]);

    let site_index = cert.rules.len() - 1;
    let mut append_array = |prefix, entry, len| {
        let seq = arrays.rows.len() as u64;
        arrays.rows.push(Row {
            seq,
            tag: 0,
            node: ExpressionArray {
                node: ArrayNode::Snoc { prefix, entry },
                len,
                lbr: 0,
                fvb: 0,
            },
        });
        seq
    };
    let templates = append_array(nil, e, 1);
    let shadows = append_array(block, nat, 2);
    cert.rules.extend([
        row(
            "get-last",
            &[("a", templates), ("p", nil), ("e", e), ("i", 0)],
            None,
        ),
        row(
            "get-last",
            &[("a", shadows), ("p", block), ("e", nat), ("i", 1)],
            None,
        ),
        row("reverse-nil", &[("xs", nil)], None),
        row(
            "reverse-snoc",
            &[
                ("xs", block),
                ("p", nil),
                ("x", nat),
                ("prev", nil),
                ("nil", nil),
                ("args", block),
                ("out", block),
            ],
            None,
        ),
        row("apps-nil", &[("f", head), ("xs", nil)], None),
        row("apps-nil", &[("f", nat), ("xs", nil)], None),
        row(
            "apps-snoc",
            &[
                ("f", head),
                ("xs", block),
                ("p", nil),
                ("x", nat),
                ("g", head),
                ("out", e),
            ],
            None,
        ),
        row("lam-tail-nil", &[("t", e)], None),
    ]);
    let mut reuse = row(
        "nested-expand-reuse",
        &[
            ("e", e),
            ("out", nat),
            ("before", 1),
            ("after", 1),
            ("block", block),
            ("shadows", shadows),
            ("templates", templates),
            ("params", nil),
            ("levels", nat_levels),
            ("i", 0),
            ("probe", e),
            ("matched", e),
            ("head", head),
            ("app", e),
            ("abstracted", e),
            ("recipe", e),
            ("entry", nat),
            ("target", nat_slot),
            ("target_head", nat),
            ("applied", nat),
            ("c", list),
            ("us", list_levels),
            ("args", block),
            ("indices", nil),
            ("premise_0_rank", 1),
        ],
        Some(2),
    );
    reuse
        .fields
        .insert("D".into(), Field::Digest(template_digest));

    let shifted = cert
        .rules
        .iter()
        .find(|r| r.rule == "check-const" && number(r, "e") == head)
        .map(|r| number(r, "T"))
        .unwrap();
    let ExprNode::Pi { body: tail, .. } = expressions[shifted as usize].node.node else {
        panic!("expected List's parameter binder")
    };
    assert_eq!(tail, cert.slots.rows[nat_slot as usize].node.ty);
    cert.rules.extend([
        row("pi-tail-nil", &[("t", tail)], None),
        row(
            "pi-tail-step",
            &[("t", shifted), ("body", tail), ("tail", tail), ("n", 1)],
            None,
        ),
        row("inst-skip", &[("e", tail), ("s", block), ("k", 0)], None),
        row("locals-after-nil", &[("xs", nil), ("d", 0)], None),
        row("close-pi-nil", &[("e", tail), ("xs", nil)], None),
        row("close-lam-nil", &[("e", e), ("xs", nil)], None),
    ]);
    let mut opening = row(
        "block-type",
        &[("c", list), ("u", 1), ("params", 1), ("count", 1), ("i", 0)],
        None,
    );
    opening.fields.insert(
        "specs".into(),
        Field::Digests(
            source_block
                .member_specs
                .iter()
                .map(hash::to_u32s)
                .collect(),
        ),
    );
    opening.fields.insert(
        "interfaces".into(),
        Field::Digest(hash::to_u32s(&source_block.interfaces)),
    );
    cert.rules.push(opening);
    let mirror = simplifying_mirror(&cert);
    cert.rules.extend(mirror);
    let mut copy = row(
        "nested-copy-type",
        &[
            ("c", list),
            ("u", 1),
            ("np", 1),
            ("count", 1),
            ("i", 0),
            ("t", cert.slots.rows[list as usize].node.ty),
            ("us", list_levels),
            ("args", block),
            ("params", nil),
            ("reversed", block),
            ("shifted", shifted),
            ("tail", tail),
            ("instance", tail),
            ("out", tail),
            ("premise_0_rank", 0),
        ],
        Some(1),
    );
    copy.fields.insert("root".into(), Field::Digest(root));
    cert.rules.push(copy);

    let mut group = row(
        "nested-group-nil",
        &[
            ("block", block),
            ("shadows", shadows),
            ("templates", templates),
            ("params", nil),
            ("args", block),
            ("us", list_levels),
            ("start", 0),
            ("u", 1),
            ("np", 1),
            ("count", 1),
        ],
        Some(1),
    );
    group.fields.insert("root".into(), Field::Digest(root));
    cert.rules.push(group.clone());
    group.rule = "nested-group-step".into();
    group.rank = Some(2);
    group.fields.extend(
        [
            ("i", 0),
            ("source", list),
            ("out", tail),
            ("target", nat_slot),
            ("entry", nat),
            ("head", head),
            ("app", e),
            ("recipe", e),
            ("premise_0_rank", 1),
            ("premise_1_rank", 1),
        ]
        .map(|(key, value)| (key.into(), Field::Integer(value))),
    );
    cert.rules.push(group);

    let mut absent = row(
        "template-absent-nil",
        &[("templates", templates), ("nparams", 0)],
        None,
    );
    absent
        .fields
        .insert("D".into(), Field::Digest(template_digest));
    cert.rules.push(absent);
    let mut fresh = reuse.clone();
    fresh.rule = "nested-expand-new".into();
    fresh.rank = Some(3);
    fresh.fields.insert("root".into(), Field::Digest(root));
    fresh.fields.extend(
        [
            ("before", 0),
            ("position", 0),
            ("count", 1),
            ("u", 1),
            ("np", 1),
            ("premise_1_rank", 2),
        ]
        .map(|(key, value)| (key.into(), Field::Integer(value))),
    );
    let discovery = cert.rules.len();
    cert.rules.extend([fresh, reuse]);
    let reuse_index = cert.rules.len() - 1;

    cert.rules.extend([
        row(
            "get-last",
            &[("a", block), ("p", nil), ("e", nat), ("i", 0)],
            None,
        ),
        row("spine-head", &[("e", nat), ("as", nil)], None),
        row("concat-nil", &[("a", nil), ("b", nil)], None),
        row("linst-skip", &[("e", e), ("us", nat_levels)], None),
        row("inst-skip", &[("e", e), ("s", nil), ("k", 0)], None),
        row("apps-nil", &[("f", e), ("xs", nil)], None),
        row(
            "nested-restore-type",
            &[
                ("e", nat),
                ("out", e),
                ("aliases", nil),
                ("targets", nil),
                ("aux_types", block),
                ("templates", templates),
                ("aux_ctors", nil),
                ("ctor_sources", nil),
                ("ctor_recipes", nil),
                ("shifted", nat_levels),
                ("params", nil),
                ("reversed", nil),
                ("i", 0),
                ("aux", nat_slot),
                ("head", nat),
                ("entry", nat),
                ("recipe", e),
                ("instantiated", e),
                ("tail", e),
                ("app", e),
                ("all", nil),
                ("leading", nil),
                ("rest", nil),
            ],
            Some(1),
        ),
    ]);

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let mut unbound = cert.clone();
    unbound
        .imports
        .iter_mut()
        .find(|entry| entry.slot == nat_slot)
        .unwrap()
        .bind_type = false;
    assert!(vlean_refcheck::check(&unbound).is_err());
    // The group itself does not read the target's type: a sealed nested admission only uses
    // private targets, whose types the private family's admission checks.
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &unbound, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "nested container parameter without a bound type",
    );
    let mut skipped = cert.clone();
    skipped.rules[site_index].rule = "nested-site-clear".into();
    assert!(vlean_refcheck::check(&skipped).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &skipped, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "skipped nested container parameter",
    );
    let mut incomplete = cert.clone();
    incomplete.rules[discovery]
        .fields
        .insert("after".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&incomplete).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &incomplete, &vk).unwrap();
    reject_trace(&engine, &circuit, &traces, "incomplete nested discovery");
    let mut early = cert.clone();
    early.rules[reuse_index]
        .fields
        .insert("before".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&early).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &early, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "reuse before template discovery",
    );
    cert.rules
        .last_mut()
        .unwrap()
        .fields
        .insert("out".into(), Field::Integer(nat));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "restored application differs from template",
    );
}

#[test]
fn nested_constructor_list_requires_every_source_constructor() {
    use vlean_cert::{ArrayNode, ExpressionArray};

    let (mut cert, importer) = emit_with_importer(INDUCTIVES, &["Nat", "Nat.zero", "Nat.succ"]);
    let (c, entries) = (cert.exports[0], [cert.exports[1], cert.exports[2]]);
    let nat = importer
        .decls
        .iter()
        .find(|d| importer.name_string(d.name) == "Nat")
        .unwrap();
    let source = &importer.blocks[nat.block.unwrap() as usize];
    let root = hash::to_u32s(&source.address);
    let seq = |slot| {
        let row = cert
            .stores
            .expressions
            .rows
            .iter()
            .find(|e| matches!(e.node.node, ExprNode::Const { slot: id, .. } if id == slot))
            .unwrap();
        let ExprNode::Const { levels, .. } = row.node.node else {
            unreachable!()
        };
        (row.seq, levels)
    };
    let (head, us) = seq(c);
    let entries = entries.map(|k| (k, seq(k).0, cert.slots.rows[k as usize].node.ty));
    let admission = cert
        .rules
        .iter()
        .find(|r| r.rule == "adm-direct")
        .unwrap()
        .rank
        .unwrap();
    let arrays = &mut cert.stores.expression_arrays.rows;
    let nil = arrays
        .iter()
        .find(|row| row.node.node == ArrayNode::Nil)
        .unwrap()
        .seq;
    let mut snoc = |prefix, entry, len| {
        let seq = arrays.len() as u64;
        arrays.push(Row {
            seq,
            tag: 0,
            node: ExpressionArray {
                node: ArrayNode::Snoc { prefix, entry },
                len,
                lbr: 0,
                fvb: 0,
            },
        });
        seq
    };
    let row = |rule: &str, fields: &[(&str, u64)], rank| RuleInstance {
        rule: rule.into(),
        fields: fields
            .iter()
            .map(|&(key, val)| (key.into(), Field::Integer(val)))
            .collect(),
        rank,
    };
    let raw_first = snoc(nil, entries[0].2, 1);
    let ctor_first = snoc(nil, entries[0].1, 1);
    let raw = snoc(raw_first, entries[1].2, 2);
    let ctors = snoc(ctor_first, entries[1].1, 2);
    let with_digest = |mut row: RuleInstance, key: &str, value| {
        row.fields.insert(key.into(), Field::Digest(value));
        row
    };
    let ctx = [
        ("c", c),
        ("us", us),
        ("args", nil),
        ("params", nil),
        ("raw", raw),
        ("ctors", ctors),
    ];
    cert.rules.extend([
        {
            let mut opening = row(
                "block-type",
                &[("c", c), ("u", 0), ("i", 0), ("params", 0), ("count", 1)],
                None,
            );
            opening.fields.insert(
                "specs".into(),
                Field::Digests(source.member_specs.iter().map(hash::to_u32s).collect()),
            );
            opening.fields.insert(
                "interfaces".into(),
                Field::Digest(hash::to_u32s(&source.interfaces)),
            );
            opening
        },
        row("nested-ctors-nil", &ctx, Some(admission)),
        row("locals-after-nil", &[("xs", nil), ("d", 0)], None),
        row("apps-nil", &[("f", head), ("xs", nil)], None),
        row("reverse-nil", &[("xs", nil)], None),
        row("close-lam-nil", &[("e", head), ("xs", nil)], None),
    ]);
    let mut previous = admission;
    for (j, (k, entry, ty)) in entries.into_iter().enumerate() {
        let j = j as u64;
        cert.rules.extend([
            with_digest(
                row(
                    "ctor-parent",
                    &[("c", c), ("k", k), ("i", 0), ("j", j)],
                    None,
                ),
                "root",
                hash::to_u32s(&hash::inductive::bind_block(
                    source.address,
                    source.interfaces,
                )),
            ),
            row("pi-tail-nil", &[("t", ty)], None),
            row("linsts-skip", &[("e", ty), ("us", us)], None),
            row("inst-skip", &[("e", ty), ("s", nil), ("k", 0)], None),
            row("close-pi-nil", &[("e", ty), ("xs", nil)], None),
            with_digest(
                row(
                    "nested-copy-ctor",
                    &[
                        ("c", c),
                        ("k", k),
                        ("j", j),
                        ("u", 0),
                        ("np", 0),
                        ("count", 1),
                        ("i", 0),
                        ("t", ty),
                        ("us", us),
                        ("args", nil),
                        ("params", nil),
                        ("reversed", nil),
                        ("shifted", ty),
                        ("tail", ty),
                        ("instance", ty),
                        ("out", ty),
                        ("premise_0_rank", admission),
                    ],
                    Some(admission + 1),
                ),
                "root",
                root,
            ),
        ]);
        let copy = cert.rules.last_mut().unwrap();
        copy.fields.insert(
            "specs".into(),
            Field::Digests(source.member_specs.iter().map(hash::to_u32s).collect()),
        );
        copy.fields.insert(
            "member".into(),
            Field::Digests(source.specifications[0].opening()),
        );
        for (array, prefix, e) in [(raw, raw_first, ty), (ctors, ctor_first, entry)] {
            if j == 0 {
                cert.rules.push(row(
                    "get-last",
                    &[("a", prefix), ("p", nil), ("e", e), ("i", j)],
                    None,
                ));
                cert.rules.push(row(
                    "get-prev",
                    &[
                        ("a", array),
                        ("p", prefix),
                        ("e", e),
                        ("i", j),
                        (
                            "tail",
                            if array == raw {
                                entries[1].2
                            } else {
                                entries[1].1
                            },
                        ),
                    ],
                    None,
                ));
            } else {
                cert.rules.push(row(
                    "get-last",
                    &[("a", array), ("p", prefix), ("e", e), ("i", j)],
                    None,
                ));
            }
        }
        let mut fields = ctx.to_vec();
        fields.extend([
            ("j", j),
            ("k", k),
            ("entry", entry),
            ("ty", ty),
            ("premise_0_rank", previous),
            ("premise_1_rank", admission + 1),
        ]);
        previous = admission + 2 + j;
        cert.rules
            .push(row("nested-ctors-step", &fields, Some(previous)));
    }
    let mut fields = ctx.to_vec();
    fields.extend([
        ("recipe", head),
        ("head", head),
        ("app", head),
        ("np", 0),
        ("ni", 0),
        ("nctors", 2),
        ("is_rec", 1),
        ("premise_0_rank", admission),
        ("premise_1_rank", previous),
    ]);
    cert.rules
        .push(row("nested-ctors-seal", &fields, Some(previous + 1)));

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    cert.rules.remove(cert.rules.len() - 2);
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "missing nested constructor copy",
    );
}

#[test]
fn strengthened_rule_premises_replay_in_the_circuit() {
    let source = include_str!("../../../vlean-trace/tests/inputs/conversions.ndjson");
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (input, name, rule, fields) in [
        (
            source,
            "universeIota",
            "iota-certificate",
            &["premise_0_rank", "premise_2_rank"][..],
        ),
        (
            source,
            "parameterConversion",
            "parameter-pairs-snoc",
            &["premise_1_rank"],
        ),
        (
            source,
            "fieldConversion",
            "peel-checked",
            &["premise_2_rank"],
        ),
        (
            source,
            "indexConversion",
            "iota-certificate-indexed",
            &["premise_5_rank"],
        ),
        (
            source,
            "universeEta",
            "defeq-struct",
            &["premise_8_rank", "premise_9_rank", "premise_10_rank"],
        ),
        (
            source,
            "lambdaConversion",
            "defeq-lam",
            &["premise_2_rank", "premise_3_rank", "premise_4_rank"],
        ),
        (
            source,
            "etaConversion",
            "defeq-eta",
            &["premise_5_rank", "premise_6_rank"],
        ),
        (
            source,
            "quotientConversion",
            "red-quot-lift",
            &["premise_6_rank", "premise_7_rank"],
        ),
        (
            INDUCTIVES,
            "computedProjection",
            "red-proj",
            &["premise_2_rank"],
        ),
        (
            INDUCTIVES,
            "computedValue",
            "red-iota",
            &["premise_2_rank", "premise_3_rank", "premise_4_rank"],
        ),
        (
            INDUCTIVES,
            "Package.carrier",
            "check-proj",
            &["premise_6_rank", "premise_7_rank"],
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "field-prefix-proof",
            &["premise_0_rank", "premise_1_rank"],
        ),
        (
            INDUCTIVES,
            "ProofPackage.identity",
            "projection-guard-fields",
            &["premise_0_rank", "premise_1_rank"],
        ),
        (
            string::SOURCE,
            "stringEmptyEq",
            "check-string",
            &[
                "premise_1_rank",
                "premise_2_rank",
                "premise_3_rank",
                "premise_4_rank",
                "premise_5_rank",
                "premise_6_rank",
            ],
        ),
        (
            include_str!("../../../../tests/lean/NatGuardResidual.ndjson"),
            "revOld",
            "red-nat-succ-lit",
            &["premise_3_rank"],
        ),
    ] {
        let cert = emit(input, &[name]);
        vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        for &field in fields {
            let mut bad = cert.clone();
            let row = bad
                .rules
                .iter_mut()
                .find(|r| r.rule == rule && r.fields.contains_key(field))
                .unwrap();
            let changed = u64::from(number(row, field) == 0);
            row.fields.insert(field.into(), Field::Integer(changed));
            assert!(vlean_refcheck::check(&bad).is_err());
            let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
            reject_trace(&engine, &circuit, &traces, &format!("{rule} {field}"));
        }
    }
}

#[test]
fn projection_checks_the_dependent_prefix_and_the_reduced_field() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(
        INDUCTIVES,
        &[
            "Package.value",
            "computedProjection",
            "ProofPackage.identity",
        ],
    );
    assert!(honest.rules.iter().any(|r| r.rule == "proj-cursor-proof"));
    let traces = circuit.traces(&honest, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    for (rule, name, from) in [
        ("proj-cursor-field", "arg", "x"),
        ("red-proj", "e_prime", "head"),
    ] {
        let mut cert = honest.clone();
        let row = cert.rules.iter_mut().find(|r| r.rule == rule).unwrap();
        let wrong = number(row, from);
        assert_ne!(number(row, name), wrong);
        row.fields.insert(name.into(), Field::Integer(wrong));
        assert!(vlean_refcheck::check(&cert).is_err(), "{rule}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, rule);
    }
    let mut bypass = honest;
    let row = bypass
        .rules
        .iter_mut()
        .find(|r| r.rule == "proj-cursor-proof")
        .unwrap();
    row.rule = "proj-cursor-field".into();
    for field in ["S", "sort", "l", "premise_1_rank", "premise_2_rank"] {
        row.fields.remove(field);
    }
    assert!(vlean_refcheck::check(&bypass).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bypass, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "dependent projection without proof of its sort",
    );
}

#[test]
fn structure_eta_binds_projections_in_order() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["packageEta", "computedFromPackage"]);
    assert!(honest.rules.iter().any(|r| r.rule == "defeq-struct"));
    let traces = circuit.traces(&honest, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    let mut cert = honest.clone();
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "red-iota-eta")
        .unwrap();
    row.fields
        .insert("premise_2_rank".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "missing structure eta expansion",
    );

    let mut cert = honest;
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "eta-fields-snoc" && number(r, "exact") == 1)
        .unwrap();
    row.fields
        .insert("proj".into(), Field::Integer(number(row, "a")));
    row.fields
        .insert("premise_1_rank".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "eta field with a different projection",
    );
}

#[test]
fn natural_literal_indices_bind_all_their_digits() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(LITERALS, &["LiteralIndex.rec"]);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    // Preserve the chunk data while supplying a different absorbed header.
    let (air, rows) = rule_rows(&circuit, &traces, "literal-chunk");
    let start = witness_column(&circuit, "literal-chunk", "start");
    let header = witness_column(&circuit, "literal-chunk", "initial.2");
    let mut bad = traces.clone();
    let matrix = &mut bad[air].as_mut().unwrap().matrix;
    let row = rows
        .into_iter()
        .find(|r| matrix.values[r * matrix.width + start] == F::from_usize(hash::INLINE))
        .unwrap();
    matrix.values[row * matrix.width + header] += F::ONE;
    reject_trace(
        &engine,
        &circuit,
        &bad,
        "literal prefix under a different inline digit",
    );
    let digits = cert
        .stores
        .expressions
        .rows
        .iter_mut()
        .find_map(|r| match &mut r.node.node {
            ExprNode::Nat { digits } if digits.len() > 14 => Some(digits),
            _ => None,
        })
        .expect("fixture contains more than one literal payload chunk");
    digits[14] ^= 1;
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "changed natural literal payload",
    );
}

fn literal_successor_certificate() -> Certificate {
    let mut cert = emit(LITERALS, &["literalZeroIndex", "literalSuccessorIndex"]);
    let forward = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-succ-lit")
        .unwrap()
        .clone();
    // Opening the computed literal back to its constructor reuses the same carry chain.
    let mut reverse = forward.clone();
    reverse.rule = "red-nat-succ".into();
    for field in [
        "a",
        "a_whnf",
        "nat_zero",
        "premise_1_rank",
        "premise_2_rank",
        "premise_3_rank",
    ] {
        reverse.fields.remove(field);
    }
    reverse
        .fields
        .insert("e".into(), forward.fields["e_prime"].clone());
    let expressions = &mut cert.stores.expressions;
    let mut ctor = expressions
        .rows
        .iter()
        .find(|r| r.id(expressions.providers) == Some(number(&forward, "e")))
        .unwrap()
        .clone();
    ctor.seq = 1 + expressions
        .rows
        .iter()
        .filter(|r| r.tag == ctor.tag)
        .map(|r| r.seq)
        .max()
        .unwrap();
    ctor.node.node = ExprNode::App {
        function: number(&forward, "head"),
        argument: number(&forward, "pred"),
    };
    reverse.fields.insert(
        "e_prime".into(),
        Field::Integer(ctor.id(expressions.providers).unwrap()),
    );
    expressions.rows.push(ctor);
    cert.rules.push(reverse);
    cert
}

#[test]
fn natural_literal_successor_binds_both_reduction_directions() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let cert = literal_successor_certificate();
    let forward = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-succ-lit")
        .unwrap();
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let zero = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-zero")
        .unwrap();
    let succ = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-succ")
        .unwrap();
    // Mutate an unused copy so downstream equality premises cannot cause rejection.
    for (row, field, replacement) in [
        (zero, "e", number(succ, "e")),
        (succ, "one", number(zero, "e")),
        (succ, "pred", number(succ, "one")),
        (succ, "c", number(zero, "c")),
        (forward, "e_prime", number(zero, "e")),
        (forward, "c", number(zero, "c")),
        (forward, "one", number(zero, "e")),
    ] {
        let mut bad = cert.clone();
        let mut extra = row.clone();
        extra
            .fields
            .insert(field.into(), Field::Integer(replacement));
        bad.rules.push(extra);
        assert!(vlean_refcheck::check(&bad).is_err(), "{field}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, field);
    }
}

const NAT_ARITHMETIC: &str = include_str!("../../../../tests/lean/NatArithmetic.ndjson");

fn natural_operands() -> Vec<num_bigint::BigUint> {
    use num_bigint::BigUint;
    let base = BigUint::from(1u32 << 24);
    let mut cases = vec![
        0u32.into(),
        1u32.into(),
        &base - 1u32,
        base.clone(),
        &base * &base,
        base.pow(5) + 7u32,
    ];
    let mut seed = 0x91e10da5u32;
    for limbs in [2, 7, 31, 64] {
        let bytes: Vec<_> = (0..3 * limbs)
            .map(|_| {
                seed ^= seed << 13;
                seed ^= seed >> 17;
                seed ^= seed << 5;
                seed as u8
            })
            .collect();
        cases.push(BigUint::from_bytes_le(&bytes));
    }
    cases
}

#[test]
fn literal_successor_matches_big_integer_addition() {
    use num_bigint::BigUint;
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for pred in natural_operands() {
        let expected = &pred + 1u32;
        let fixture = LITERALS
            .replace(
                r#""natVal":"16777216""#,
                &format!(r#""natVal":"{expected}""#),
            )
            .replace(r#""natVal":"16777215""#, &format!(r#""natVal":"{pred}""#));
        let cert = emit(&fixture, &["literalSuccessorIndex"]);
        let row = cert
            .rules
            .iter()
            .find(|r| r.rule == "red-nat-succ-lit")
            .unwrap();
        let expressions = &cert.stores.expressions;
        let result = expressions
            .rows
            .iter()
            .find(|r| r.id(expressions.providers) == Some(number(row, "e_prime")))
            .unwrap();
        let ExprNode::Nat { digits } = &result.node.node else {
            panic!("expected literal")
        };
        let value = digits
            .iter()
            .rev()
            .fold(BigUint::default(), |n, d| (n << 24) + *d);
        assert_eq!(value, expected);
        vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
    }
}

#[test]
fn equality_and_truncated_subtraction_match_big_integers() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (i, x) in natural_operands().into_iter().enumerate() {
        let y = &x + (if i % 2 == 0 { 1 } else { 0x1000000u32 });
        let gap = &y - &x;
        let fixture = NAT_ARITHMETIC
            .replace(r#""natVal":"900001""#, &format!(r#""natVal":"{x}""#))
            .replace(r#""natVal":"420001""#, &format!(r#""natVal":"{x}""#))
            .replace(r#""natVal":"900003""#, &format!(r#""natVal":"{y}""#))
            .replace(r#""natVal":"480002""#, &format!(r#""natVal":"{gap}""#));
        let cert = emit(
            &fixture,
            &[
                "literalBeqTrue",
                "literalBeqFalse",
                "literalSub",
                "literalSubTrunc",
            ],
        );
        for rule in [
            "red-nat-sub",
            "red-nat-sub-trunc",
            "red-nat-beq-true",
            "red-nat-beq-less",
        ] {
            assert!(cert.rules.iter().any(|r| r.rule == rule), "{rule}");
        }
        vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        if i == 3 {
            for (rule, field, replacement) in [
                ("red-nat-sub", "e_prime", "A"),
                ("red-nat-sub-trunc", "e_prime", "B"),
                ("red-nat-beq-true", "c", "result_slot"),
                ("red-nat-beq-less", "gap", "B"),
            ] {
                let mut bad = cert.clone();
                let mut extra = cert.rules.iter().find(|r| r.rule == rule).unwrap().clone();
                extra
                    .fields
                    .insert(field.into(), extra.fields[replacement].clone());
                bad.rules.push(extra);
                assert!(vlean_refcheck::check(&bad).is_err(), "{rule}");
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, rule);
            }
        }
    }
}

#[test]
fn schoolbook_products_match_big_integers() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (i, x) in natural_operands().into_iter().enumerate() {
        let y = if i % 2 == 0 { 3u32.into() } else { &x + 1u32 };
        let expected = &x * &y;
        let fixture = NAT_ARITHMETIC
            .replace(r#""natVal":"900003""#, &format!(r#""natVal":"{x}""#))
            .replace(r#""natVal":"900001""#, &format!(r#""natVal":"{y}""#))
            .replace(
                r#""natVal":"810003600003""#,
                &format!(r#""natVal":"{expected}""#),
            );
        let cert = emit(&fixture, &["literalMul"]);
        assert!(cert.rules.iter().any(|r| r.rule == "red-nat-mul"));
        vlean_refcheck::check(&cert).unwrap();
        let traces = circuit.traces(&cert, &vk).unwrap();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        if i == 5 {
            for (rule, field) in [
                ("nat-product-inner-step", "next"),
                ("nat-product-inner-step", "bridge"),
                ("nat-product-step", "da"),
                ("red-nat-mul", "e_prime"),
            ] {
                let mut bad = cert.clone();
                let extra = bad.rules.iter_mut().find(|r| r.rule == rule).unwrap();
                let val = if field == "e_prime" {
                    number(extra, "A")
                } else {
                    number(extra, field) ^ 1
                };
                extra.fields.insert(field.into(), Field::Integer(val));
                assert!(vlean_refcheck::check(&bad).is_err());
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, field);
            }
        }
    }
}

#[test]
fn euclidean_division_matches_big_integers() {
    use num_bigint::BigUint;
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let cases = natural_operands();
    for (i, x) in cases.iter().enumerate() {
        let b = &cases[if i == 1 {
            0
        } else {
            (i + cases.len() - 2) % cases.len()
        }];
        let zero = b == &BigUint::default();
        let (q, rem) = if zero {
            (BigUint::default(), x.clone())
        } else {
            (x / b, x % b)
        };
        let fixture = NAT_ARITHMETIC
            .replace(r#""natVal":"560002100002""#, &format!(r#""natVal":"{x}""#))
            .replace(r#""natVal":"700001""#, &format!(r#""natVal":"{b}""#))
            .replace(r#""natVal":"800001""#, &format!(r#""natVal":"{q}""#))
            .replace(r#""natVal":"600001""#, &format!(r#""natVal":"{rem}""#));
        let cert = emit(&fixture, &["literalDiv", "literalMod"]);
        for name in ["div", "mod"] {
            let rule = format!("red-nat-{name}{}", if zero { "-zero" } else { "" });
            assert!(cert.rules.iter().any(|r| r.rule == rule));
        }
        vlean_refcheck::check(&cert).unwrap();
        engine.debug(
            &circuit.airs(),
            &proving_ctx(&circuit.traces(&cert, &vk).unwrap()),
        );
        if i == 5 {
            for (rule, key, replacement) in [
                ("red-nat-div", "rem", "B"),
                ("red-nat-mod", "rem", "A"),
                ("red-nat-div", "e_prime", "B"),
                ("red-nat-mod", "e_prime", "B"),
            ] {
                let mut bad = cert.clone();
                let mut extra = cert.rules.iter().find(|r| r.rule == rule).unwrap().clone();
                extra
                    .fields
                    .insert(key.into(), extra.fields[replacement].clone());
                bad.rules.push(extra);
                assert!(vlean_refcheck::check(&bad).is_err(), "{rule} {key}");
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, key);
            }
        }
    }
}

fn arithmetic_fixture(terms: &[(u64, &num_bigint::BigUint)]) -> String {
    // Replace original export tokens once. A generated number may itself equal a placeholder.
    NAT_ARITHMETIC
        .lines()
        .map(|line| {
            if let Some((head, tail)) = line.split_once("\"natVal\":\"") {
                if let Some((_, value)) = terms.iter().find(|(token, _)| {
                    tail.strip_suffix("\"}").and_then(|s| s.parse::<u64>().ok()) == Some(*token)
                }) {
                    return format!("{head}\"natVal\":\"{value}\"}}\n");
                }
            }
            format!("{line}\n")
        })
        .collect()
}

#[test]
fn bezout_certificates_determine_the_gcd() {
    use num_bigint::BigUint;
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let cases = natural_operands();
    // Include (0,0), (nonzero,0) and (0,nonzero) explicitly.
    for (i, a) in cases.iter().chain([&cases[0]]).enumerate() {
        let b = if i == cases.len() {
            cases[3].clone()
        } else if i == 0 || i == 3 {
            BigUint::default()
        } else if i == 1 {
            cases[0].clone()
        } else {
            &cases[i - 1] + 3u32
        };
        let (mut g, mut rem) = (a.clone(), b.clone());
        while rem.bits() != 0 {
            (g, rem) = (rem.clone(), &g % &rem);
        }
        let cert = emit(
            &arithmetic_fixture(&[(1800018, a), (2700027, &b), (900009, &g)]),
            &["literalGcd"],
        );
        let row = cert
            .rules
            .iter()
            .find(|r| r.rule.starts_with("red-nat-gcd-"))
            .unwrap();
        vlean_refcheck::check(&cert).unwrap();
        engine.debug(
            &circuit.airs(),
            &proving_ctx(&circuit.traces(&cert, &vk).unwrap()),
        );
        if i == 5 {
            for (key, src) in [("u", "A"), ("e_prime", "B")] {
                let mut extra = row.clone();
                extra.fields.insert(key.into(), row.fields[src].clone());
                let mut bad = cert.clone();
                bad.rules.push(extra);
                assert!(vlean_refcheck::check(&bad).is_err());
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, key);
            }
        }
    }
}

#[test]
fn bitwise_relations_match_big_integers() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let cases = natural_operands();
    for (i, a) in cases.iter().enumerate() {
        let b = &cases[if i == 0 { 0 } else { i - 1 }];
        let fixture = arithmetic_fixture(&[
            (880007, a),
            (919991, b),
            (788871, &(a & b)),
            (1011127, &(a | b)),
            (222256, &(a ^ b)),
        ]);
        let cert = emit(&fixture, &["literalLand", "literalLor", "literalXor"]);
        vlean_refcheck::check(&cert).unwrap();
        engine.debug(
            &circuit.airs(),
            &proving_ctx(&circuit.traces(&cert, &vk).unwrap()),
        );
        for (kind, op) in ["land", "lor", "xor"].into_iter().enumerate() {
            let rule = format!("red-nat-{op}");
            assert!(cert.rules.iter().any(|r| r.rule == rule));
            if i == 5 {
                let mut bad = cert.clone();
                let row = bad
                    .rules
                    .iter_mut()
                    .find(|r| r.rule == "nat-logic-step" && number(r, "kind") == kind as u64)
                    .unwrap();
                row.fields
                    .insert("dv".into(), Field::Integer(number(row, "dv") ^ 1));
                assert!(vlean_refcheck::check(&bad).is_err());
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, &rule);
            }
        }
    }
}

#[test]
fn square_and_multiply_matches_big_integer_powers() {
    use num_bigint::BigUint;
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (i, base) in natural_operands().into_iter().enumerate() {
        let exp = if i < 2 { u32::MAX } else { [0, 1, 2, 3][i % 4] };
        let result = base.pow(exp);
        let source = arithmetic_fixture(&[
            (211, &base),
            (7, &BigUint::from(exp)),
            (18619893262512571, &result),
        ]);
        let cert = emit(&source, &["literalPow"]);
        let rule = if i < 2 {
            "red-nat-pow-base"
        } else {
            "red-nat-pow"
        };
        assert!(cert.rules.iter().any(|r| r.rule == rule));
        vlean_refcheck::check(&cert).unwrap();
        engine.debug(
            &circuit.airs(),
            &proving_ctx(&circuit.traces(&cert, &vk).unwrap()),
        );
        if i == 3 {
            for (rule, field) in [("nat-power-odd", "carry"), ("red-nat-pow", "hi")] {
                let mut bad = cert.clone();
                let row = bad.rules.iter_mut().find(|r| r.rule == rule).unwrap();
                row.fields
                    .insert(field.into(), Field::Integer(number(row, field) ^ 1));
                assert!(vlean_refcheck::check(&bad).is_err());
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, field);
            }
        }
    }
}

#[test]
fn shifts_match_big_integer_bit_offsets() {
    use num_bigint::BigUint;
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let cases = natural_operands();
    for (i, a) in cases.iter().enumerate() {
        let k: usize = [0, 1, 23, 24, 25, 47, 48, 71, 96, 127][i];
        let huge = BigUint::from(1u32) << 200;
        let offset = BigUint::from(k as u32);
        let left = if i == 0 { &huge } else { &offset };
        let right = if i % 3 == 0 { &huge } else { &offset };
        let l = a << k;
        let r = if right == &huge {
            BigUint::default()
        } else {
            a >> k
        };
        let fixture = arithmetic_fixture(&[
            (810991, a),
            (11, left),
            (1660909568, &l),
            (821311, a),
            (9, right),
            (1604, &r),
        ]);
        let cert = emit(&fixture, &["literalShiftL", "literalShiftR"]);
        for op in ["left", "right"] {
            assert!(cert
                .rules
                .iter()
                .any(|r| r.rule.starts_with(&format!("red-nat-shift-{op}"))));
        }
        vlean_refcheck::check(&cert).unwrap();
        engine.debug(
            &circuit.airs(),
            &proving_ctx(&circuit.traces(&cert, &vk).unwrap()),
        );
        if i == 8 {
            for (rule, field) in [
                ("nat-shift-left", "dv"),
                ("nat-shift-right", "bl"),
                ("red-nat-shift-left", "q"),
                ("red-nat-shift-right", "s"),
            ] {
                let mut bad = cert.clone();
                let row = bad.rules.iter_mut().find(|r| r.rule == rule).unwrap();
                row.fields
                    .insert(field.into(), Field::Integer(number(row, field) ^ 1));
                assert!(vlean_refcheck::check(&bad).is_err());
                let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
                reject_trace(&engine, &circuit, &traces, field);
            }
        }
    }
}

#[test]
fn power_of_two_reuses_certified_doublings() {
    let cert = emit(LITERALS, &["literalPower"]);
    // A row bound catches re-expansion of the same addend at each doubling.
    assert!(cert.rules.len() < 50_000);
    vlean_refcheck::check(&cert).unwrap();
}

#[test]
fn natural_comparison_checks_the_ordered_difference() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let cert = emit(LITERALS, &["literalBleTrue", "literalBleFalse"]);
    vlean_refcheck::check(&cert).unwrap();
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    for rule in ["red-nat-ble-true", "red-nat-ble-false"] {
        let mut bad = cert.clone();
        let mut extra = cert.rules.iter().find(|r| r.rule == rule).unwrap().clone();
        extra
            .fields
            .insert("gap".into(), Field::Integer(number(&extra, "A")));
        bad.rules.push(extra);
        assert!(vlean_refcheck::check(&bad).is_err(), "{rule}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, rule);
    }
}

#[test]
fn equal_literals_require_the_true_comparison_result() {
    let cert = emit(LITERALS, &["literalBleEqual", "literalBleFalse"]);
    let equal = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-ble-true")
        .unwrap();
    assert_eq!(number(equal, "A"), number(equal, "B"));
    let negative = cert
        .rules
        .iter()
        .find(|r| r.rule == "red-nat-ble-false")
        .unwrap();
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    // Both copies carry the valid addition A + 0 = A. The first claims the
    // wrong Bool constructor, and the second claims a strict difference of zero.
    for rule in ["red-nat-ble-true", "red-nat-ble-false"] {
        let mut extra = equal.clone();
        extra.rule = rule.into();
        for key in ["e_prime", "result_slot", "result_type", "premise_3_rank"] {
            extra
                .fields
                .insert(key.into(), negative.fields[key].clone());
        }
        let mut bad = cert.clone();
        bad.rules.push(extra);
        assert!(vlean_refcheck::check(&bad).is_err(), "{rule}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &bad, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, rule);
    }
}

#[test]
fn natural_addition_checks_carry_between_digits() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(LITERALS, &["computedLiteralIndex"]);
    let traces = circuit.traces(&cert, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    let row = cert
        .rules
        .iter_mut()
        .find(|r| r.rule == "nat-add-snoc" && number(r, "next") == 1)
        .unwrap();
    row.fields.insert("next".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "natural addition with missing carry",
    );
}

#[test]
fn constructor_fold_requires_every_bound_position() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["List.rec"]);
    let mut detached = honest.clone();
    detached
        .rules
        .iter_mut()
        .find(|r| r.rule == "family-ctor" && number(r, "j") == 1)
        .unwrap()
        .fields
        .insert("rhses".into(), Field::Integer(0));
    assert!(vlean_refcheck::check(&detached).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &detached, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "constructor with an unrelated rule array",
    );

    let mut missing = honest.clone();
    missing
        .rules
        .retain(|r| r.rule != "family-ctor" || number(r, "j") != 1);
    assert!(vlean_refcheck::check(&missing).is_err());

    let mut traces = circuit.traces(&honest, &vk).unwrap();
    remove_rule_rows(&circuit, &mut traces, "family-ctor");
    reject_trace(&engine, &circuit, &traces, "missing constructor chain");
}

#[test]
fn mutual_blocks_require_the_complete_ordered_group_and_exact_targets() {
    use vlean_circuit::air::Bus;
    use vlean_prove::kernel::interactions::collect_lookups;
    use vlean_prove::kernel::witness::assign_multiplicities;

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let honest = emit(INDUCTIVES, &["RightIndex.rec"]);
    let expected = vlean_refcheck::check(&honest).unwrap();
    let mut reordered = honest.clone();
    reordered.rules.reverse();
    assert_eq!(vlean_refcheck::check(&reordered).unwrap(), expected);
    let traces = circuit.traces(&reordered, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));

    for (rule, discriminator, field) in [
        ("adm-family", "i", "offset"),
        ("family-hyps-rec", "nidx", "target"),
    ] {
        let mut cert = honest.clone();
        let row = cert
            .rules
            .iter_mut()
            .find(|r| r.rule == rule && number(r, discriminator) == 1)
            .unwrap();
        let changed = number(row, field) + 1;
        row.fields.insert(field.into(), Field::Integer(changed));
        assert!(vlean_refcheck::check(&cert).is_err(), "{field}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, field);
    }

    // Duplicate a valid member row and rebalance all ordinary lookups.
    // The duplicate has no matching predecessor or successor on the group chain.
    let mut traces = circuit.traces(&honest, &vk).unwrap();
    let (air, rows) = rule_rows(&circuit, &traces, "adm-family");
    let matrix = &mut traces[air].as_mut().unwrap().matrix;
    let width = matrix.width;
    let duplicate = matrix.values[rows[0] * width..(rows[0] + 1) * width].to_vec();
    matrix.values.extend(duplicate);
    let height = (matrix.values.len() / width).next_power_of_two();
    matrix.values.resize(width * height, F::ZERO);
    let mut counts = collect_lookups(&vk, &traces);
    assign_multiplicities(&circuit, &vk, &mut traces, &mut counts);
    counts.retain(|_, count| *count != F::ZERO);
    assert!(!counts.is_empty());
    let buses: std::collections::BTreeSet<_> = counts.keys().map(|(bus, _)| *bus).collect();
    assert_eq!(
        buses,
        [Bus::FamilyGroupChain.index(), Bus::InterfaceFields.index()].into()
    );
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "extra mutual member outside the completed chain",
    );
}

#[test]
fn mutual_universe_equivalence_needs_equal_normal_forms() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    // `Type (max u v)` and `Type (max v u)` have one normal form; their spellings differ.
    let mut cert = emit(INDUCTIVES, &["MaxRight.rec"]);
    let member = cert
        .rules
        .iter_mut()
        .find(|row| row.rule == "adm-family" && number(row, "result_level") != number(row, "l"))
        .unwrap();
    assert_ne!(number(member, "n"), number(member, "result_level"));
    let spelled = number(member, "result_level");
    member.fields.insert("n".into(), Field::Integer(spelled));
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("missing structural premise LNorm"),
        "{error}"
    );
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    let m = nested::Mutations::new();
    m.reject(
        &traces,
        nested::Expect::Bus(vlean_circuit::air::Bus::LNorm),
        "mutual universe spelling",
    );
    reject_trace(&engine, &circuit, &traces, "mutual universe spelling");
}

#[test]
fn family_telescope_conversion_is_limited_to_shared_parameters_and_head_reduction() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut reduced = emit(INDUCTIVES, &["ReducedShape.rec"]);
    let step = reduced
        .rules
        .iter_mut()
        .find(|row| row.rule == "open-tele-snoc" && number(row, "cursor") != number(row, "pi"))
        .unwrap();
    step.fields.insert("raw".into(), Field::Integer(1));
    let mut converted = emit(INDUCTIVES, &["ConvRight.rec"]);
    let step = converted
        .rules
        .iter_mut()
        .find(|row| row.rule == "open-tele-snoc" && number(row, "A") != number(row, "X"))
        .unwrap();
    step.fields.insert("shared".into(), Field::Integer(0));
    for cert in [reduced, converted] {
        assert!(vlean_refcheck::check(&cert).is_err());
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(
            &engine,
            &circuit,
            &traces,
            "incorrect telescope conversion mode",
        );
    }
}

#[test]
fn recursive_field_checks_preserve_occurrences_erased_by_reduction() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut hidden = emit(INDUCTIVES, &["ReducedField.rec"]);
    assert!(hidden.rules.iter().any(|r| r.rule == "uniform-target"));
    hidden.rules.retain(|r| r.rule != "uniform-target");
    let mut erased = emit(INDUCTIVES, &["ErasedField"]);
    assert!(erased.rules.iter().any(|r| r.rule == "family-hyps-erased"));
    let constructor = erased
        .rules
        .iter_mut()
        .find(|r| r.rule == "family-ctor")
        .unwrap();
    assert_eq!(number(constructor, "is_rec"), 1);
    constructor
        .fields
        .insert("is_rec".into(), Field::Integer(0));
    for (label, cert) in [
        ("missing uniform recursive application", hidden),
        ("erased occurrence flagged as syntactically absent", erased),
    ] {
        assert!(vlean_refcheck::check(&cert).is_err(), "{label}");
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
        reject_trace(&engine, &circuit, &traces, label);
    }
}

#[test]
fn inductive_axiom_sets_cover_every_member_of_the_block() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let mut cert = emit(INDUCTIVES, &["AxiomLeft", "AxiomRight.rec"]);
    let reference = vlean_refcheck::check(&cert).unwrap();
    assert_eq!(reference.exports[0].axioms, reference.exports[1].axioms);
    let mut legacy = cert.clone();
    let complete = legacy
        .stores
        .axiom_sets
        .iter_mut()
        .find(|s| s.digest == reference.exports[0].axioms)
        .unwrap();
    let addresses = complete.addresses.as_ref().unwrap();
    assert_eq!(addresses.len(), 2);
    let pair = hash::compress(
        &hash::from_u32s(addresses[0]),
        &hash::from_u32s(addresses[1]),
    );
    complete.digest = hash::to_u32s(&hash::compress(
        &hash::header(hash::tag::AXSET, &[2]).unwrap(),
        &pair,
    ));
    assert!(vlean_refcheck::check(&legacy).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &legacy, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "header-last two-address axiom set",
    );
    let mut sets: Vec<_> = cert
        .imports
        .iter()
        .filter_map(|import| {
            cert.stores
                .axiom_sets
                .iter()
                .find(|set| set.digest == import.axioms)
        })
        .collect();
    sets.sort_unstable_by_key(|set| set.id);
    sets.dedup_by_key(|set| set.id);
    assert_eq!(sets.len(), 2);
    assert_ne!(reference.exports[0].axioms, sets[0].digest);
    assert_ne!(reference.exports[0].axioms, sets[1].digest);
    let partial = sets[0].id;
    cert.rules
        .iter_mut()
        .find(|r| r.rule == "adm-family-block")
        .unwrap()
        .fields
        .insert("ax".into(), Field::Integer(partial));
    assert!(vlean_refcheck::check(&cert).is_err());
    let (traces, _) = vlean_prove::kernel::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "axiom dependency omitted at the block seal",
    );
}

#[test]
fn certificate_identifier_widths_agree_before_repacking() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let reject = |cert: &Certificate, expected: &str| {
        assert_eq!(
            vlean_refcheck::check(cert).unwrap_err().to_string(),
            expected
        );
        assert_eq!(
            circuit.traces(cert, &vk).map(drop).unwrap_err().to_string(),
            expected
        );
    };
    let fixture = Certificate::read(
        include_bytes!("../../../../docs/reports/eq-axiom-set-id-certificate.json").as_slice(),
        vlean_cert::Format::Json,
        1 << 20,
    )
    .unwrap();
    let reason = "certificate identifier exceeds 30 bits";
    reject(&fixture, reason);

    let cert = emit(PHASE, &["baseP"]);
    const LIMIT: u64 = vlean_cert::width::ID_LIMIT;
    for change in [
        |c: &mut Certificate| c.stores.expressions.rows[0].seq = LIMIT,
        |c: &mut Certificate| c.stores.levels.rows[0].seq = LIMIT,
        |c: &mut Certificate| c.stores.expression_arrays.rows[0].seq = LIMIT,
        |c: &mut Certificate| c.stores.level_arrays.rows[0].seq = LIMIT,
        |c: &mut Certificate| c.slots.rows[0].seq = LIMIT,
    ] {
        let mut bad = cert.clone();
        change(&mut bad);
        reject(&bad, reason);
    }
    // Only references to the axiom set move. Other fields with the same numeric value keep
    // their IDs.
    let with_set_id = |id| {
        let mut sparse = emit(INDUCTIVES, &["Eq"]);
        assert_eq!(sparse.stores.axiom_sets.len(), 1);
        let prior = sparse.stores.axiom_sets[0].id;
        sparse.stores.axiom_sets[0].id = id;
        for r in &mut sparse.stores.expressions.rows {
            assert_eq!(r.node.ax, prior);
            r.node.ax = id;
        }
        for r in &mut sparse.slots.rows {
            assert_eq!(r.node.ax, prior);
            r.node.ax = id;
        }
        for r in &mut sparse.rules {
            let schema = vlean_cert::schema::catalog().rule(&r.rule).unwrap();
            for (key, kind) in &schema.fields {
                if *kind == vlean_cert::schema::FieldType::AxiomSet {
                    assert_eq!(r.fields[key], Field::Integer(prior));
                    r.fields.insert(key.clone(), Field::Integer(id));
                }
            }
        }
        sparse
    };
    reject(&with_set_id(LIMIT), reason);
    let sparse = with_set_id(LIMIT - 1);
    let checked = vlean_refcheck::check(&sparse).unwrap();
    let traces = circuit.traces(&sparse, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    assert_eq!(
        checked.export_root,
        hash::to_u32s(
            &traces[EXPORTS_AIR].as_ref().unwrap().public_values[..]
                .try_into()
                .unwrap()
        )
    );

    let mut numeric = sparse.clone();
    let field = numeric
        .rules
        .iter_mut()
        .find_map(|row| {
            let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
            let (key, _) = schema
                .fields
                .iter()
                .find(|(_, ty)| **ty == vlean_cert::schema::FieldType::Natural)?;
            row.fields.get_mut(key)
        })
        .unwrap();
    *field = Field::Integer(vlean_circuit::INTEGER_LIMIT.into());
    reject(&numeric, "certificate natural exceeds 28 bits");
    let mut admission = cert.clone();
    admission.slots.rows[0].node.role = vlean_cert::SlotRole::Admitted {
        rank: vlean_circuit::INTEGER_LIMIT.into(),
    };
    reject(&admission, "admission rank out of range");
    let mut bad = cert.clone();
    bad.exports[0] = LIMIT;
    reject(&bad, reason);
    let mut bad = cert;
    bad.rules
        .iter_mut()
        .find(|r| r.rank.is_some())
        .unwrap()
        .rank = Some(vlean_circuit::INTEGER_LIMIT.into());
    reject(&bad, "conclusion rank out of range");
}

#[test]
fn standalone_padding_leaves_the_lookup_count_for_its_live_provider() {
    use p3_matrix::dense::RowMajorMatrix;
    use vlean_prove::kernel::interactions::Trace;

    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let (padding, None) = circuit.locate("linstls-skip").unwrap() else {
        panic!("expected standalone substitution table")
    };
    let (live, None) = circuit.locate("linstls-param").unwrap() else {
        panic!("expected standalone substitution table")
    };
    assert!(padding < live);
    let mut traces = vec![None; vk.inner.per_air.len()];
    for (i, valid) in [(padding, F::ZERO), (live, F::ONE)] {
        let width = vk.inner.per_air[i].params.width.common_main;
        let mut values = vec![F::ZERO; width];
        values[0] = valid;
        traces[i] = Some(Trace {
            matrix: RowMajorMatrix::new(values, width),
            public_values: vec![],
        });
    }
    // Both rows encode LInstLS(0, 0) = 0, but only the second is active.
    let count = F::from_u32(9);
    let mut requests = [(
        (vlean_circuit::air::Bus::LInstLS.index(), vec![F::ZERO; 3]),
        count,
    )]
    .into_iter()
    .collect();
    vlean_prove::kernel::witness::assign_multiplicities(&circuit, &vk, &mut traces, &mut requests);
    assert!(requests.is_empty());
    assert!(traces[padding]
        .as_ref()
        .unwrap()
        .matrix
        .values
        .iter()
        .all(|x| *x == F::ZERO));
    assert!(traces[live]
        .as_ref()
        .unwrap()
        .matrix
        .values
        .contains(&count));
}

#[test]
fn only_the_terminal_level_list_row_receives_the_hash_count() {
    use p3_matrix::dense::RowMajorMatrix;
    use vlean_circuit::air::Bus;
    use vlean_prove::kernel::interactions::Trace;
    use vlean_prove::kernel::{Inputs, Records};

    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let (i, None) = circuit.locate("digest-level-list").unwrap() else {
        panic!("expected standalone list hash table")
    };
    let vlean_circuit::Table::Single(spec) = &circuit.tables()[i - 2] else {
        unreachable!()
    };
    let mut rows = Vec::new();
    for total in [1, 0] {
        let input = Inputs::from_iter([
            ("valid".into(), F::ONE),
            ("total".into(), F::from_u32(total)),
        ]);
        // With a zero-length array, only total=0 enables LevelsHash.
        rows.extend(spec.witness(&input, &Inputs::default(), &Records::default(), &[], false));
    }
    let width = spec.width();
    let mut traces = vec![None; vk.inner.per_air.len()];
    traces[i] = Some(Trace {
        matrix: RowMajorMatrix::new(rows, width),
        public_values: vec![],
    });
    let count = F::from_u32(9);
    let mut requests = [((Bus::LevelsHash.index(), vec![F::ZERO; 9]), count)]
        .into_iter()
        .collect();
    vlean_prove::kernel::witness::assign_multiplicities(&circuit, &vk, &mut traces, &mut requests);
    assert!(requests.is_empty());
    let rows = &traces[i].as_ref().unwrap().matrix.values;
    assert!(!rows[..width].contains(&count));
    assert!(rows[width..].contains(&count));
}

#[test]
fn judgment_boundary_kernel_intake() {
    use vlean_cert::{ExportEntry, ImportEntry, MixedBoundary};
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine());
    let mut cert = emit(PHASE, &["throughDelta"]);
    let old = circuit.traces(&cert, &vk).unwrap();
    cert.boundary = Some(MixedBoundary {
        imports: std::mem::take(&mut cert.imports)
            .into_iter()
            .map(ImportEntry::Declaration)
            .collect(),
        exports: std::mem::take(&mut cert.exports)
            .into_iter()
            .map(ExportEntry::Declaration)
            .collect(),
    });
    let new = circuit.traces(&cert, &vk).unwrap();
    for air in [IMPORTS_AIR, EXPORTS_AIR] {
        assert_eq!(
            old[air].as_ref().unwrap().public_values,
            new[air].as_ref().unwrap().public_values
        );
    }
}

#[test]
fn application_congruence_cannot_compare_past_the_power_evaluation_guard() {
    // `Nat.pow 2 4294967296 = Nat.pow 2 (Nat.succ 4294967295) := rfl`: Lean v4.36.0 evaluates
    // the closed power before it compares the arguments, and refuses the 2^32 exponent.
    let source = include_str!("../../../../tests/lean/PowGuard.ndjson");
    let export = source.replace("\"str\":\"powX\"", "\"str\":\"pow\"");
    let mut genuine = vlean_import::Import::new();
    genuine.read(Cursor::new(&export)).unwrap();
    let pow = genuine
        .decls
        .iter()
        .position(|d| genuine.name_string(d.name) == "Nat.pow")
        .unwrap();
    assert_eq!(genuine.decls[pow].address, hash::nat_pow_address());
    let cert = nat_guards::genuine(source, &["pow"], &[]);
    assert!(cert.rules.iter().any(|r| r.rule == "defeq-app"));
    // Plain congruence relates only `Shape` terms, and the shape row of the power fails: it
    // is a primitive application, which `reduce_nat` evaluates.
    let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
    assert!(
        error.contains("shape head is not normal under whnf_core or is a primitive application"),
        "{error}"
    );
    let m = nested::Mutations::new();
    let traces = m.traces(&cert);
    assert_eq!(
        m.failing_airs(&traces),
        std::collections::BTreeSet::from(["group-shape".to_string()])
    );
    m.reject(&traces, nested::Expect::Air("group-shape"), "powGuard");
}
