use std::io::Cursor;

use crate::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, PRIMS_AIR};
use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
use p3_field::PrimeCharacteristicRing;
use vlean_cert::{Certificate, ExprNode, Field, Fields, Row, RuleInstance, SlotKind};
use vlean_hash as hash;
use vlean_spike::{interactions::Traces, kernel::circuit::proving_ctx, Engine, F};
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

const PHASE: &str = include_str!("../../../tests/lean/PhaseA.ndjson");
const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
const EXISTS_TRUE_LEFT: &str = include_str!("../../../tests/lean/ExistsTrueLeft.ndjson");
const ETA_DOMAIN: &str = include_str!("../../../tests/lean/EtaDomain.ndjson");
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

fn emit(source: &str, names: &[&str]) -> Certificate {
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(source)).unwrap();
    let (env, decls) = env::load(Cursor::new(source)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    emit_selected(
        env,
        decls,
        boundary,
        &names.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
        [7; 8],
    )
    .unwrap()
}

fn engine() -> Engine {
    Engine::new(test_system_params_small(2, 17, 3))
}

#[test]
fn emitted_certificates_match_replay_commitments() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    for (source, names) in [
        (PHASE, PHASE_EXPORTS),
        (PHASE, &["throughDelta", "throughLet"][..]),
        (
            INIT,
            &[
                "id",
                "Function.comp",
                "Function.const",
                "Eq.symm",
                "Eq.trans",
            ][..],
        ),
        (EXISTS_TRUE_LEFT, &["exists_true_left"][..]),
        (ETA_DOMAIN, &["witness"][..]),
    ] {
        let cert = emit(source, names);
        let reference = vlean_refcheck::check(&cert).unwrap();
        let traces = circuit
            .traces(&cert, &vk)
            .unwrap_or_else(|e| panic!("{names:?}: {e:?}"));
        let ctx = proving_ctx(&traces);
        engine.debug(&circuit.airs(), &ctx);
        for (index, expected) in [
            (IMPORTS_AIR, reference.import_chain),
            (EXPORTS_AIR, reference.export_root),
            (PRIMS_AIR, reference.prims),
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
fn every_catalog_row_has_its_own_air() {
    let circuit = KernelCircuit::new();
    for rule in &vlean_cert::schema::catalog().rules {
        assert_eq!(
            circuit
                .specs
                .iter()
                .filter(|air| air.name == rule.rule)
                .count(),
            1,
            "{}",
            rule.rule
        );
    }
}

fn number(row: &RuleInstance, key: &str) -> u64 {
    let Field::Integer(n) = row.fields[key] else {
        unreachable!()
    };
    n
}

fn reject_trace(engine: &Engine, circuit: &KernelCircuit, traces: &Traces, label: &str) {
    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        engine.debug(&circuit.airs(), &proving_ctx(traces));
    }));
    assert!(bad.is_err(), "AIRs accepted {label}");
}

#[test]
fn malformed_witnesses_are_rejected_by_the_air_constraints() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let reject = |label: &str, cert: &Certificate| {
        // Build even when some messages have no provider, so the engine itself
        // exercises the violated constraint or interaction.
        let (traces, _) = crate::witness::build(&circuit, cert, &vk)
            .unwrap_or_else(|e| panic!("{label} failed before AIR debug: {e:?}"));
        reject_trace(&engine, &circuit, &traces, label);
    };
    let honest = emit(PHASE, PHASE_EXPORTS);
    let check_sort = honest
        .rules
        .iter()
        .find(|r| r.rule == "check-sort")
        .unwrap()
        .clone();

    let mut wrong_type = honest.clone();
    let mut unused = check_sort.clone();
    unused
        .fields
        .insert("T".into(), Field::Integer(number(&unused, "e")));
    wrong_type.rules.push(unused);
    reject("wrong type even on an unused judgment row", &wrong_type);

    let mut no_premise = honest.clone();
    let adm = no_premise
        .rules
        .iter()
        .find(|r| r.rule == "adm-axiom")
        .unwrap();
    let (ty, sort, rank) = (
        number(adm, "t"),
        number(adm, "S"),
        number(adm, "premise_0_rank"),
    );
    no_premise.rules.retain(|r| {
        !(r.rule == "check-sort"
            && r.rank == Some(rank)
            && number(r, "e") == ty
            && number(r, "T") == sort)
    });
    reject("missing ranked premise", &no_premise);

    let a = number(&check_sort, "e");
    let mut cycle = honest.clone();
    cycle.rules.push(RuleInstance {
        rule: "defeq-symm".into(),
        fields: Fields::from([
            ("a".into(), Field::Integer(a)),
            ("b".into(), Field::Integer(a)),
            ("premise_0_rank".into(), Field::Integer(1)),
        ]),
        rank: Some(1),
    });
    reject("a cyclic premise", &cycle);

    let mut rank = honest.clone();
    let mut unused = check_sort;
    unused.rank = Some(u64::from(crate::INTEGER_LIMIT));
    rank.rules.push(unused);
    reject("an out-of-range conclusion rank", &rank);

    let mut unordered_axioms = honest.clone();
    let set = unordered_axioms
        .stores
        .axiom_sets
        .iter_mut()
        .find(|set| {
            set.addresses
                .as_ref()
                .is_some_and(|addresses| addresses.len() > 1)
        })
        .expect("Phase A has a multi-axiom export");
    let addresses = set.addresses.as_mut().unwrap();
    addresses.reverse();
    let payload: Vec<_> = addresses.iter().copied().map(hash::from_u32s).collect();
    set.digest = hash::to_u32s(
        &hash::hash_tagged(hash::tag::AXSET, &[payload.len() as u64], &payload).unwrap(),
    );
    reject(
        "an unsorted but correctly hashed axiom set",
        &unordered_axioms,
    );

    let mut bad_digest = emit(PHASE, &["throughDelta", "throughLet"]);
    bad_digest.imports[0].info[0] ^= 1;
    reject("an incorrect import digest", &bad_digest);

    let mut nonfresh = emit(EXISTS_TRUE_LEFT, &["exists_true_left"]);
    let eta = nonfresh
        .rules
        .iter_mut()
        .find(|r| r.rule == "defeq-eta")
        .unwrap();
    assert_eq!(number(eta, "d"), 1);
    eta.fields.insert("d".into(), Field::Integer(0));
    let roadmap_mutation = nonfresh.clone();
    reject(
        "the original exists_true_left eta mutation",
        &roadmap_mutation,
    );
    let eta = nonfresh
        .rules
        .iter()
        .find(|row| row.rule == "defeq-eta")
        .unwrap();
    let (z, opened, args) = (
        number(eta, "z"),
        number(eta, "s_prime"),
        number(eta, "args"),
    );
    let vlean_cert::ExprNode::Fvar { level, .. } =
        &mut nonfresh.stores.expressions.rows[z as usize].node.node
    else {
        unreachable!()
    };
    *level = 0;
    nonfresh.stores.expressions.rows[z as usize].node.fvb = 1;
    nonfresh.stores.expressions.rows[opened as usize].node.fvb = 1;
    nonfresh.stores.expression_arrays.rows[args as usize]
        .node
        .fvb = 1;
    reject(
        "the consistent non-fresh exists_true_left eta opening",
        &nonfresh,
    );

    let mut missing_domain = emit(ETA_DOMAIN, &["witness"]);
    let eta = missing_domain
        .rules
        .iter()
        .find(|r| r.rule == "defeq-eta")
        .unwrap();
    let (a, b, rank) = (
        number(eta, "A"),
        number(eta, "A_prime"),
        number(eta, "premise_2_rank"),
    );
    assert_ne!(a, b);
    missing_domain.rules.retain(|r| {
        !(r.rule.starts_with("defeq-")
            && r.rank == Some(rank)
            && number(r, "a") == a
            && number(r, if r.rule == "defeq-eta" { "f" } else { "b" }) == b)
    });
    reject("eta without its domain equality", &missing_domain);
}

#[test]
fn native_proof_smoke_test() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (pk, vk) = circuit.keygen(&engine);
    let cert = emit(PHASE, &["idProof"]);
    let traces = circuit.traces(&cert, &vk).unwrap();
    let proof = vlean_spike::kernel::circuit::prove(&engine, &pk, &traces).unwrap();
    engine.verify(&vk, &proof).unwrap();
}

#[test]
fn boundary_air_checks_lazy_type_bindings_and_export_commitments() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    let cert = emit(PHASE, PHASE_EXPORTS);
    let mut traces = circuit.traces(&cert, &vk).unwrap();
    traces[EXPORTS_AIR].as_mut().unwrap().public_values[0] += F::ONE;
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "an incorrect public export root",
    );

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

    // A wire certificate cannot set this flag for a non-definition. Change
    // the opening trace directly to exercise the AIR's independent guard.
    let (opening, spec) = circuit
        .specs
        .iter()
        .enumerate()
        .find(|(_, spec)| spec.name == format!("import-opening-{}", crate::store::AXIOM))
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
    let (traces, missing) = crate::witness::build(&circuit, &cert, &vk).unwrap();
    assert!(missing
        .keys()
        .any(|(bus, _)| *bus == crate::air::Bus::ExprHash.index()));
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "an imported type binding with the wrong digest",
    );
}

#[test]
fn admission_requires_its_axiom_set_and_delta_premises_agree() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);

    let mut cert = emit(PHASE, &["baseP"]);
    let empty = cert
        .stores
        .axiom_sets
        .iter()
        .find(|set| set.addresses.as_deref() == Some(&[]))
        .unwrap()
        .id;
    let slot = &mut cert.slots.rows[0].node;
    assert_ne!(slot.ax, empty);
    slot.ax = empty;
    let admission = cert
        .rules
        .iter_mut()
        .find(|row| row.rule == "adm-axiom")
        .unwrap();
    admission.fields.insert("ax".into(), Field::Integer(empty));
    let (traces, _) = crate::witness::build(&circuit, &cert, &vk).unwrap();
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "an admitted axiom omitted from its own set",
    );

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
    let (traces, _) = crate::witness::build(&circuit, &cert, &vk).unwrap();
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

    let (traces, missing) = crate::witness::build(&circuit, &cert, &vk).unwrap();
    assert!(
        !missing.is_empty()
            && missing
                .keys()
                .all(|(bus, _)| *bus == crate::air::Bus::Range.index())
    );
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "a check-lam result containing its local variable",
    );
}
