use std::io::Cursor;

use crate::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, PRIMS_AIR};
use openvm_stark_backend::{test_utils::test_system_params_small, StarkEngine};
use vlean_cert::{Certificate, Field, Fields, RuleInstance};
use vlean_hash as hash;
use vlean_spike::{kernel::circuit::proving_ctx, Engine};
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

#[test]
fn malformed_witnesses_are_rejected_by_the_air_constraints() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let (_, vk) = circuit.keygen(&engine);
    let airs = circuit.airs();
    let reject = |label: &str, cert: &Certificate| {
        // Build even when some messages have no provider, so the engine itself
        // exercises the violated constraint or interaction.
        let (traces, _) = crate::witness::build(&circuit, cert, &vk)
            .unwrap_or_else(|e| panic!("{label} failed before AIR debug: {e:?}"));
        let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            engine.debug(&airs, &proving_ctx(&traces));
        }));
        assert!(bad.is_err(), "AIRs accepted {label}");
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
