use std::{
    cmp::Reverse,
    panic::{catch_unwind, resume_unwind, AssertUnwindSafe},
    time::Instant,
};
use vlean_prove::KernelTraces;

use openvm_cpu_backend::error::CpuProverError;
use openvm_stark_backend::{
    codec::Encode,
    keygen::types::{MultiStarkProvingKey, MultiStarkVerifyingKey},
    prover::{error::LogupZerocheckError, stacked_pcs::StackedLayout, DeviceDataTransporter},
    soundness::SoundnessCalculator,
    verifier::{batch_constraints::BatchConstraintError, VerifierError},
    StarkEngine,
};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::Matrix;
use vlean_cert::{
    ArrayNode, Certificate, ExprNode, ExpressionArray, Field, Fields, Row, RuleInstance, SlotKind,
    SlotRole,
};
use vlean_circuit::{Engine, SC};
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR};
use vlean_hash as hash;
use vlean_hash::F;
use vlean_prove::{kernel::interactions::Traces, prove, proving_ctx};

use super::{
    emit, emit_with_importer, engine, expected_exports, number, panic_message, reject_trace,
    rule_rows, BATCHES, ETA_DOMAIN, EXISTS_TRUE_LEFT, INDUCTIVES, PHASE, PHASE_EXPORTS,
};

#[test]
fn native_proofs_match_importer_commitments() {
    let circuit = KernelCircuit::new();
    let engine = engine();
    let start = Instant::now();
    let (pk, vk) = circuit.keygen(&engine);
    eprintln!(
        "keygen {:.3?}; parameters {:?}",
        start.elapsed(),
        vk.inner.params
    );
    eprintln!(
        "verifying key: {:.2} estimated soundness bits",
        SoundnessCalculator::calculate_from_vk(&vk).total_bits
    );

    for &(label, source, names) in BATCHES {
        let (cert, mut importer) = emit_with_importer(source, names);
        if matches!(
            label,
            "PhaseA" | "Constructor-free inductives" | "Direct inductives"
        ) {
            assert!(cert.imports.is_empty(), "{label} must be closed");
        }
        let reference = vlean_refcheck::check(&cert).unwrap();
        let cores: Vec<_> = expected_exports(&cert, &mut importer, names)
            .into_iter()
            .map(|(_, core)| core)
            .collect();
        let expected_root = hash::export_tree(&cores);

        let start = Instant::now();
        let traces = circuit
            .traces(&cert, &vk)
            .unwrap_or_else(|error| panic!("{label}: trace generation: {error:#}"));
        let trace_time = start.elapsed();
        let start = Instant::now();
        let proof = prove(&engine, &pk, &traces)
            .unwrap_or_else(|error| panic!("{label}: CPU proving: {error:#}"));
        let prove_time = start.elapsed();
        let start = Instant::now();
        engine
            .verify(&vk, &proof)
            .unwrap_or_else(|error| panic!("{label}: native verification: {error:?}"));
        let verify_time = start.elapsed();

        assert_eq!(proof.public_values[EXPORTS_AIR], expected_root, "{label}");
        assert_eq!(
            proof.public_values[IMPORTS_AIR],
            hash::from_u32s(reference.import_chain),
            "{label}"
        );

        let mut rows = 0;
        let mut columns = 0;
        let mut cells = 0;
        let mut interactions = 0;
        let mut logup_slots = 0;
        let params = &vk.inner.params;
        let skip_height = 1 << params.l_skip;
        let mut dimensions = Vec::new();
        for (index, trace) in traces.iter().enumerate() {
            if let Some(trace) = trace {
                let height = trace.matrix.height();
                let width = trace.matrix.width();
                dimensions.push((width, height.ilog2() as usize));
                rows += height;
                columns += width;
                cells += height * width;
                let slots_per_row = vk.inner.per_air[index].num_interactions();
                interactions += height * slots_per_row;
                logup_slots += height.max(skip_height) * slots_per_row;
            }
        }
        dimensions.sort_unstable_by_key(|&(_, log_height)| Reverse(log_height));
        let layout =
            StackedLayout::new(params.l_skip, params.log_stacked_height(), dimensions).unwrap();
        let mut encoded = Vec::new();
        proof.encode(&mut encoded).unwrap();
        eprintln!(
            "{label}: {} imports, {} exports, {} active AIRs, {rows} padded rows, \
             {columns} columns, {cells} cells, {interactions} trace interaction slots, \
             {logup_slots} LogUp slots, {} stacked columns, {} proof bytes, \
             trace {trace_time:.3?}, prove {prove_time:.3?}, verify {verify_time:.3?}",
            cert.imports.len(),
            cert.exports.len(),
            traces.iter().flatten().count(),
            layout.width(),
            encoded.len(),
        );

        if label == "PhaseA" {
            let mut altered = proof;
            altered.public_values[EXPORTS_AIR][0] += F::ONE;
            // The root changes the transcript before the batch checks. The
            // first failed check can vary with the prover's grinding witness.
            let error = engine
                .verify(&vk, &altered)
                .expect_err("changed proof export root");
            assert!(
                matches!(error, VerifierError::BatchConstraintError(_)),
                "{error:?}"
            );
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Rejection {
    LookupSum,
    ConstraintSum,
}

fn reject_proving(
    engine: &Engine,
    pk: &MultiStarkProvingKey<SC>,
    vk: &MultiStarkVerifyingKey<SC>,
    traces: &Traces,
    label: &str,
) -> Rejection {
    let device_key = engine.device().transport_pk_to_device(pk);
    let context = proving_ctx(traces);
    match catch_unwind(AssertUnwindSafe(|| engine.prove(&device_key, context))) {
        Ok(Ok(proof)) => {
            let error = engine.verify(vk, &proof).expect_err(label);
            assert!(
                matches!(
                    error,
                    VerifierError::BatchConstraintError(
                        BatchConstraintError::SumClaimMismatch { .. }
                            | BatchConstraintError::InconsistentClaims
                    )
                ),
                "{label}: unexpected verification error: {error:?}"
            );
            eprintln!("{label}: native verifier rejected the constraint sum");
            Rejection::ConstraintSum
        }
        Ok(Err(CpuProverError::LogupZerocheck(LogupZerocheckError::NonZeroRootSum))) => {
            eprintln!("{label}: CPU prover rejected the LogUp sum before producing a proof");
            Rejection::LookupSum
        }
        Ok(Err(error)) => panic!("{label}: unexpected proving error: {error:?}"),
        Err(payload) => {
            // Debug builds also check the zerocheck sum in the CPU prover.
            if !cfg!(debug_assertions)
                || !panic_message(&*payload).contains("Zerocheck sum is not zero for air_id: ")
            {
                resume_unwind(payload);
            }
            eprintln!("{label}: CPU prover debug assertion rejected the constraint sum");
            Rejection::ConstraintSum
        }
    }
}

#[test]
fn malformed_witnesses_are_rejected_in_debug_and_cpu_proving() {
    use Rejection::{ConstraintSum, LookupSum};

    let circuit = KernelCircuit::new();
    let engine = engine();
    let (pk, vk) = circuit.keygen(&engine);
    let reject = |label: &str, cert: &Certificate, expected: Rejection| {
        // Build even when some messages have no provider, so the engine itself
        // exercises the violated constraint or interaction.
        let (traces, _) = vlean_prove::kernel::witness::build(&circuit, cert, &vk)
            .unwrap_or_else(|e| panic!("{label} failed before AIR debug: {e:?}"));
        reject_trace(&engine, &circuit, &traces, label);
        assert_eq!(
            reject_proving(&engine, &pk, &vk, &traces, label),
            expected,
            "{label}"
        );
    };
    let empty = emit(INDUCTIVES, &["Empty.rec", "False.rec"]);
    let mut wrong_iota = emit(INDUCTIVES, &["computedValue"]);
    wrong_iota
        .rules
        .iter_mut()
        .find(|row| row.rule == "red-iota")
        .unwrap()
        .fields
        .insert("j".into(), Field::Integer(1));
    assert!(vlean_refcheck::check(&wrong_iota).is_err());
    reject(
        "iota with a different computation rule",
        &wrong_iota,
        LookupSum,
    );

    let mut wrong_rec_name = empty.clone();
    let rec = empty.exports[0] as usize;
    let slot = &mut wrong_rec_name.slots.rows[rec].node;
    // Change the name while keeping its opening valid.
    let other_name = "otherRecursor";
    slot.name_components = vec![vlean_cert::NameComponent::Str(other_name.into())];
    slot.name = hash::to_u32s(&hash::name_str(&hash::name_anon(), other_name).unwrap());
    let error = vlean_refcheck::check(&wrong_rec_name).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("constructor-free recursor name mismatch"),
        "{error}"
    );
    let (traces, missing) =
        vlean_prove::kernel::witness::build(&circuit, &wrong_rec_name, &vk).unwrap();
    // Check the name-derivation constraints directly, independently of the lookup failure.
    let (air, rows) = rule_rows(&circuit, &traces, "adm-empty");
    let trace = traces[air].as_ref().unwrap();
    let dag = &vk.inner.per_air[air].symbolic_constraints.constraints;
    let width = trace.matrix.width();
    let height = trace.matrix.height();
    let mut residuals = Vec::new();
    for row in rows {
        let next = (row + 1) % height;
        let values = vlean_prove::kernel::interactions::eval_all(
            &dag.nodes,
            &trace.matrix.values[row * width..(row + 1) * width],
            &trace.matrix.values[next * width..(next + 1) * width],
            &trace.public_values,
            row == 0,
            row + 1 == height,
        );
        residuals.extend(
            dag.constraint_idx
                .iter()
                .map(|&node| values[node])
                .filter(|&value| value != F::ZERO),
        );
    }
    let expected_name = hash::from_u32s(empty.slots.rows[rec].node.name);
    let renamed = hash::from_u32s(wrong_rec_name.slots.rows[rec].node.name);
    let name_difference: Vec<_> = renamed
        .into_iter()
        .zip(expected_name)
        .map(|(actual, expected)| actual - expected)
        .filter(|&value| value != F::ZERO)
        .collect();
    assert!(!name_difference.is_empty());
    assert_eq!(residuals, name_difference);
    // The admitted recursor name also commits to the relative member info. The
    // fold cannot connect that member to the original interface claim.
    assert_eq!(missing.len(), 2, "{missing:?}");
    let rank = empty.slots.rows[rec].node.role.admission_rank().unwrap();
    let recursor_fold = [rank, 2, 2, hash::role::RECURSOR, 0, 0].map(F::from_u64);
    assert!(missing.keys().all(|(bus, message)| {
        *bus == vlean_circuit::air::Bus::InterfaceFold.index()
            && message.starts_with(&recursor_fold)
    }));
    reject(
        "incorrect generated recursor name",
        &wrong_rec_name,
        LookupSum,
    );

    let mut wrong_rec_type = empty;
    let other = wrong_rec_type.exports[1] as usize;
    wrong_rec_type.slots.rows[rec].node.ty = wrong_rec_type.slots.rows[other].node.ty;
    assert!(vlean_refcheck::check(&wrong_rec_type).is_err());
    reject(
        "recursor for a different inductive slot",
        &wrong_rec_type,
        LookupSum,
    );

    let mut wrong_universe = emit(INDUCTIVES, &["PEmpty.rec"]);
    let bad = wrong_universe
        .rules
        .iter()
        .find(|row| row.rule == "lparams-snoc")
        .unwrap();
    let mut bad = bad.clone();
    bad.fields.insert("start".into(), Field::Integer(0));
    let mut nil = wrong_universe
        .rules
        .iter()
        .find(|row| row.rule == "lparams-nil")
        .unwrap()
        .clone();
    nil.fields.insert("start".into(), Field::Integer(0));
    wrong_universe.rules.extend([nil, bad]);
    assert!(vlean_refcheck::check(&wrong_universe).is_err());
    reject(
        "incorrect recursor universe parameter shift",
        &wrong_universe,
        ConstraintSum,
    );

    let direct = emit(INDUCTIVES, &["Nat", "Nat.zero", "Nat.succ", "Nat.rec"]);
    let mut missing_ctor = direct.clone();
    let block = missing_ctor
        .rules
        .iter()
        .find(|r| r.rule == "adm-direct")
        .unwrap();
    let ctors = number(block, "ctors");
    missing_ctor
        .rules
        .retain(|r| r.rule != "get-last" || number(r, "a") != ctors);
    assert!(vlean_refcheck::check(&missing_ctor).is_err());
    reject(
        "constructor without exact list membership",
        &missing_ctor,
        LookupSum,
    );

    let mut missing_call = direct;
    missing_call.rules.retain(|row| row.rule != "bvar-app-snoc");
    assert!(vlean_refcheck::check(&missing_call).is_err());
    reject("unchecked direct recursor call", &missing_call, LookupSum);

    let mut no_field = emit(INDUCTIVES, &["Nat", "NatBox.rec"]);
    no_field.rules.retain(|r| r.rule != "ctor-field");
    assert!(vlean_refcheck::check(&no_field).is_err());
    reject("unchecked external constructor field", &no_field, LookupSum);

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
    reject(
        "wrong type even on an unused judgment row",
        &wrong_type,
        ConstraintSum,
    );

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
    let rule_count = no_premise.rules.len();
    no_premise.rules.retain(|r| {
        !(r.rule == "check-sort"
            && r.rank == Some(rank)
            && number(r, "e") == ty
            && number(r, "T") == sort)
    });
    assert!(no_premise.rules.len() < rule_count);
    reject("missing ranked premise", &no_premise, LookupSum);

    let mut no_instantiation = emit(PHASE, &["baseP", "baseProof"]);
    let typing = no_instantiation
        .rules
        .iter()
        .find(|row| row.rule == "check-const")
        .unwrap();
    let (ty, arguments) = (number(typing, "t"), number(typing, "us"));
    assert_eq!(ty, number(typing, "T"));
    let rule_count = no_instantiation.rules.len();
    no_instantiation.rules.retain(|row| {
        !(row.rule == "linsts-skip" && number(row, "e") == ty && number(row, "us") == arguments)
    });
    assert!(no_instantiation.rules.len() < rule_count);
    reject("missing structural premise", &no_instantiation, LookupSum);

    let a = number(&check_sort, "e");
    let mut cycle = honest.clone();
    cycle.rules.push(RuleInstance {
        rule: "defeq-symm".into(),
        fields: Fields::from([
            ("a".into(), Field::Integer(a)),
            ("b".into(), Field::Integer(a)),
            ("strict".into(), Field::Integer(1)),
            ("premise_0_rank".into(), Field::Integer(1)),
        ]),
        rank: Some(1),
    });
    reject("a cyclic premise", &cycle, LookupSum);

    let mut rank = honest.clone();
    let mut unused = check_sort;
    let limit = u64::from(vlean_circuit::INTEGER_LIMIT);
    unused.rank = Some(limit - 1);
    rank.rules.push(unused);
    vlean_refcheck::check(&rank).unwrap();
    let traces = circuit.traces(&rank, &vk).unwrap();
    engine.debug(&circuit.airs(), &proving_ctx(&traces));
    rank.rules.last_mut().unwrap().rank = Some(limit);
    reject("an out-of-range conclusion rank", &rank, LookupSum);

    let mut store = honest.clone();
    let bvar = store
        .stores
        .expressions
        .rows
        .iter_mut()
        .find(|row| matches!(row.node.node, ExprNode::Bvar { index: 0 }))
        .unwrap();
    assert_eq!(bvar.node.lbr, 1);
    bvar.node.lbr = 0;
    let entry = bvar.seq;
    reject("an incorrect expression store bound", &store, ConstraintSum);

    let mut open_substitution = honest.clone();
    let arrays = &mut open_substitution.stores.expression_arrays;
    let seq = arrays.rows.len() as u64;
    arrays.rows.push(Row {
        seq,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc { prefix: 0, entry },
            len: 1,
            lbr: 1,
            fvb: 0,
        },
    });
    open_substitution.rules.push(RuleInstance {
        rule: "inst-skip".into(),
        fields: Fields::from([
            ("e".into(), Field::Integer(entry)),
            ("s".into(), Field::Integer(seq)),
            ("k".into(), Field::Integer(1)),
        ]),
        rank: None,
    });
    reject(
        "a substitution containing a loose bound variable",
        &open_substitution,
        ConstraintSum,
    );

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
        LookupSum,
    );

    let imported = emit(PHASE, &["throughDelta", "throughLet"]);
    let index = imported.imports.iter().position(|i| i.bind_value).unwrap();
    let mut bad_digest = imported.clone();
    bad_digest.imports[index].info[0] ^= 1;
    reject(
        "an incorrect definition import info digest",
        &bad_digest,
        ConstraintSum,
    );

    let mut bad_axiom_info = imported.clone();
    let axiom = bad_axiom_info
        .imports
        .iter_mut()
        .find(|i| imported.slots.rows[i.slot as usize].node.kind == SlotKind::Axiom)
        .unwrap();
    axiom.info[0] ^= 1;
    reject(
        "an incorrect axiom import info digest",
        &bad_axiom_info,
        ConstraintSum,
    );

    let mut bad_address = imported.clone();
    bad_address.rules.retain(|row| row.rule != "digest");
    bad_address.imports[index].address[0] ^= 1;
    // Keep the value provider enabled to isolate the address equation.
    // Disabling it would also leave delta reduction without a provider.
    assert!(bad_address.imports[index].bind_value);
    assert!(vlean_refcheck::check(&bad_address).is_err());
    reject(
        "an incorrect definition import address",
        &bad_address,
        ConstraintSum,
    );

    let mut bad_axioms = imported.clone();
    bad_axioms.imports[index].axioms[0] ^= 1;
    reject(
        "an incorrect import axiom set digest",
        &bad_axioms,
        ConstraintSum,
    );

    let slot = imported.imports[index].slot as usize;
    let mut bad_type = imported.clone();
    let definition = &mut bad_type.slots.rows[slot].node;
    let value = definition.value.unwrap();
    assert_ne!(definition.ty, value);
    definition.ty = value;
    reject("an incorrect imported type binding", &bad_type, LookupSum);

    let mut unbound = imported.clone();
    unbound.imports[index].bind_value = false;
    assert!(vlean_refcheck::check(&unbound).is_err());
    reject("a missing imported value binding", &unbound, LookupSum);

    let mut bad_value = imported;
    let definition = &mut bad_value.slots.rows[slot].node;
    definition.value = Some(definition.ty);
    reject("an incorrect imported value binding", &bad_value, LookupSum);

    let axiom = emit(PHASE, &["baseP"]);
    let mut no_admission = axiom.clone();
    no_admission.rules.retain(|row| row.rule != "adm-axiom");
    assert!(no_admission.rules.len() < axiom.rules.len());
    reject(
        "an exported slot with no admission",
        &no_admission,
        LookupSum,
    );

    let mut wrong_axioms = axiom.clone();
    let slot = &mut wrong_axioms.slots.rows[0].node;
    let empty = wrong_axioms
        .stores
        .axiom_sets
        .iter()
        .find(|set| set.addresses.as_deref() == Some(&[]))
        .unwrap()
        .id;
    assert_ne!(slot.ax, empty);
    slot.ax = empty;
    let admission = wrong_axioms
        .rules
        .iter_mut()
        .find(|r| r.rule == "adm-axiom")
        .unwrap();
    admission.fields.insert("ax".into(), Field::Integer(empty));
    reject(
        "an admitted axiom omitted from its own set",
        &wrong_axioms,
        ConstraintSum,
    );

    let mut admission_rank = axiom;
    let exported = admission_rank.exports[0] as usize;
    admission_rank.slots.rows[exported].node.role = SlotRole::Admitted { rank: limit };
    admission_rank
        .rules
        .iter_mut()
        .find(|r| r.rule == "adm-axiom")
        .unwrap()
        .rank = Some(limit);
    reject(
        "an out-of-range admission and slot rank",
        &admission_rank,
        LookupSum,
    );

    let mut nonfresh = emit(EXISTS_TRUE_LEFT, &["exists_true_left"]);
    let eta = nonfresh
        .rules
        .iter_mut()
        .find(|r| r.rule == "defeq-eta")
        .unwrap();
    let original = number(eta, "d");
    let function = number(eta, "f");
    let bound = nonfresh.stores.expressions.rows[function as usize].node.fvb;
    assert!(bound > 0 && original >= bound);
    let captured = bound - 1;
    eta.fields.insert("d".into(), Field::Integer(captured));
    reject(
        "the original exists_true_left eta mutation",
        &nonfresh,
        LookupSum,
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
    let domain = number(eta, "A");
    let vlean_cert::ExprNode::Fvar { level, .. } =
        &mut nonfresh.stores.expressions.rows[z as usize].node.node
    else {
        unreachable!()
    };
    assert_eq!(*level, original);
    *level = captured;
    nonfresh.stores.expressions.rows[z as usize].node.fvb = bound;
    nonfresh.stores.expressions.rows[opened as usize].node.fvb = bound;
    nonfresh.stores.expression_arrays.rows[args as usize]
        .node
        .fvb = bound;
    reject(
        "the consistent non-fresh exists_true_left eta opening",
        &nonfresh,
        LookupSum,
    );

    let exists = emit(EXISTS_TRUE_LEFT, &["exists_true_left"]);
    let mut bad_abs = exists.clone();
    bad_abs.rules.push(RuleInstance {
        rule: "abs-skip".into(),
        fields: Fields::from([
            ("e".into(), Field::Integer(domain)),
            ("s".into(), Field::Integer(args)),
            ("d".into(), Field::Integer(0)),
            ("k".into(), Field::Integer(0)),
        ]),
        rank: None,
    });
    reject("an invalid abstraction telescope", &bad_abs, ConstraintSum);

    let mut bad_linst = exists;
    bad_linst.rules.push(RuleInstance {
        rule: "linst-skip".into(),
        fields: Fields::from([
            ("e".into(), Field::Integer(function)),
            ("us".into(), Field::Integer(0)),
        ]),
        rank: None,
    });
    reject(
        "universe instantiation on an open expression",
        &bad_linst,
        ConstraintSum,
    );

    let mut missing_domain = emit(ETA_DOMAIN, &["witness"]);
    let eta = missing_domain
        .rules
        .iter_mut()
        .find(|r| r.rule == "defeq-eta")
        .unwrap();
    let (a, b, rank) = (
        number(eta, "A"),
        number(eta, "A_prime"),
        number(eta, "premise_2_rank"),
    );
    assert_ne!(a, b);
    assert!(rank > 1);
    // Isolate eta's domain lookup while other rows use the shared equality.
    let unprovided = rank - 1;
    eta.fields
        .insert("premise_2_rank".into(), Field::Integer(unprovided));
    let error = vlean_refcheck::check(&missing_domain)
        .unwrap_err()
        .to_string();
    assert!(error.contains(&format!(
        "(defeq-eta): missing ranked premise 2 DefEq({a}, {b}, 1) at {unprovided}"
    )));
    reject(
        "eta without its domain equality",
        &missing_domain,
        LookupSum,
    );

    let mut traces = circuit.traces(&honest, &vk).unwrap();
    traces[EXPORTS_AIR].as_mut().unwrap().public_values[0] += F::ONE;
    reject_trace(
        &engine,
        &circuit,
        &traces,
        "an incorrect public export root",
    );
    assert_eq!(
        reject_proving(
            &engine,
            &pk,
            &vk,
            &traces,
            "an incorrect public export root"
        ),
        LookupSum
    );
}
