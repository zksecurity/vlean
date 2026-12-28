use std::{collections::HashSet, io::Cursor};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, Format, SlotKind};
use vlean_trace::{
    certificate::{emit_batch_with_usage, emit_selected, Batch, Boundary},
    env::{self, Declaration},
};
fn load(text: &str) -> (env::Env, Vec<Declaration>, Boundary) {
    let (env, ds, mut source) = env::load_with_import(Cursor::new(text)).unwrap();
    let b = Boundary::from_export(&env, &ds, &mut source).unwrap();
    (env, ds, b)
}
fn emit(text: &str, names: &[&str]) -> Certificate {
    let (env, ds, b) = load(text);
    emit_selected(
        env,
        ds,
        b,
        &names.iter().map(|s| s.to_string()).collect::<Vec<_>>(),
    )
    .unwrap()
}
fn number(row: &vlean_cert::RuleInstance, k: &str) -> u64 {
    match row.fields[k] {
        Field::Integer(x) => x,
        _ => panic!(),
    }
}
mod support;
use support::check_ranked_premises;
fn check_stores(c: &Certificate) {
    for row in &c.stores.expressions.rows {
        let id = row.id(1).unwrap();
        let n = &row.node;
        let mut children = vec![];
        let mut own_lbr = 0;
        let mut own_fvb = 0;
        let mut own_lpb = 0;
        match n.node {
            ExprNode::Bvar { index } => own_lbr = index + 1,
            ExprNode::Fvar { level, ty } => {
                children.push((ty, false));
                own_fvb = level + 1
            }
            ExprNode::Sort { level } => own_lpb = c.stores.levels.rows[level as usize].node.lpb,
            ExprNode::Const { levels, .. } => {
                own_lpb = c.stores.level_arrays.rows[levels as usize].node.lpb
            }
            ExprNode::App { function, argument } => {
                children.extend([(function, false), (argument, false)])
            }
            ExprNode::Lam { domain, body } | ExprNode::Pi { domain, body } => {
                children.extend([(domain, false), (body, true)])
            }
            ExprNode::Let { ty, value, body } => {
                children.extend([(ty, false), (value, false), (body, true)])
            }
            ExprNode::Proj { target, .. } => children.push((target, false)),
            ExprNode::Str { .. } => (),
            ExprNode::Nat { ref digits } => {
                assert_ne!(digits.last(), Some(&0));
                assert!(digits.iter().all(|d| *d < 1 << vlean_hash::NAT_BASE_BITS));
            }
        };
        for (x, binder) in children {
            assert!(x < id);
            let a = &c.stores.expressions.rows[x as usize].node;
            own_lbr = own_lbr.max(if binder {
                a.lbr.saturating_sub(1)
            } else {
                a.lbr
            });
            own_fvb = own_fvb.max(a.fvb);
            own_lpb = own_lpb.max(a.lpb);
        }
        assert_eq!((n.lbr, n.fvb, n.lpb), (own_lbr, own_fvb, own_lpb));
    }
    for row in &c.stores.level_arrays.rows {
        if let ArrayNode::Snoc { prefix, entry } = row.node.node {
            assert!(prefix < row.seq);
            assert_eq!(
                row.node.len,
                c.stores.level_arrays.rows[prefix as usize].node.len + 1
            );
            assert!(entry < c.stores.levels.rows.len() as u64);
        }
    }
    // Constant node arrays must match the exact arrays on typing rules, not just their contents.
    for row in &c.rules {
        if matches!(row.rule.as_str(), "check-const" | "infer-const") {
            let e = number(row, "e");
            assert_eq!(
                c.stores.expressions.rows[e as usize].node.node,
                ExprNode::Const {
                    slot: number(row, "c"),
                    levels: number(row, "us")
                }
            );
        }
    }
}
const PHASE: &str = include_str!("../../../tests/lean/PhaseA.ndjson");
const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
#[test]
fn phase_a_materializes_with_exact_premises_and_roundtrips() {
    let c = emit(
        PHASE,
        &[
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
        ],
    );
    assert_eq!(c.exports.len(), 10);
    for rule in ["red-delta", "red-zeta"] {
        assert!(c.rules.iter().any(|r| r.rule == rule), "missing {rule}");
    }
    assert!(c.imports.is_empty());
    check_stores(&c);
    check_ranked_premises(&c);
    for f in [Format::Json, Format::Bincode] {
        let mut bytes = vec![];
        c.write(&mut bytes, f).unwrap();
        assert_eq!(
            c,
            Certificate::read(bytes.as_slice(), f, 100_000_000).unwrap()
        );
    }
    assert_eq!(
        c,
        emit(
            PHASE,
            &[
                "baseP",
                "baseProof",
                "polyId",
                "deltaId",
                "letId",
                "idProof",
                "useAxiom",
                "propAlias",
                "throughDelta",
                "throughLet"
            ]
        )
    );
}
#[test]
fn init_batch_has_explicit_block_member_imports() {
    let c = emit(
        INIT,
        &[
            "id",
            "Function.comp",
            "Function.const",
            "Eq.symm",
            "Eq.trans",
        ],
    );
    assert_eq!(c.exports.len(), 5);
    for k in [
        SlotKind::Inductive,
        SlotKind::Constructor,
        SlotKind::Recursor,
    ] {
        assert!(c
            .imports
            .iter()
            .any(|i| c.slots.rows[i.slot as usize].node.kind == k));
    }
    for i in &c.imports {
        vlean_cert::schema::catalog()
            .validate_import_shape(&c.slots.rows[i.slot as usize].node.kind, i)
            .unwrap();
    }
    check_stores(&c);
    check_ranked_premises(&c);
}
#[test]
fn align_theorem_proof_universes_without_changing_the_export() {
    let source = include_str!("../../../tests/lean/TheoremUniverses.ndjson");
    let (mut env, ds, boundary) = load(source);
    let mut batch = Batch::new(boundary);
    for d in &ds {
        let Declaration::Simple(c) = d else {
            unreachable!()
        };
        match env.name_string(c.name).as_str() {
            "reversed" | "usesReversed" | "fixedBody" => {
                batch.admit(&mut env, c.clone()).unwrap();
                assert_eq!(env.get(c.name), Some(c));
            }
            _ => env.add(c.clone()),
        }
    }
    let cert = batch.materialize(&env).unwrap();
    vlean_refcheck::check(&cert).unwrap();
    // The theorem and the definition originally had identical bodies. The
    // latter's address commits to the body, even when it proves a proposition.
    let slot = |i: usize| &cert.slots.rows[cert.exports[i] as usize].node;
    let (thm, def) = (slot(0), slot(2));
    assert_eq!(thm.kind, SlotKind::Theorem);
    assert_eq!(def.kind, SlotKind::Definition);
    assert_eq!(thm.ty, def.ty);
    assert_eq!(thm.ax, def.ax);
    let constant = |id: u64| match cert.stores.expressions.rows[id as usize].node.node {
        ExprNode::Const { slot, levels } => (slot, levels),
        _ => panic!("expected constant"),
    };
    let (witness, aligned) = constant(thm.value.unwrap());
    let (original, reversed) = constant(def.value.unwrap());
    assert_eq!(witness, original);
    assert_eq!(aligned, constant(thm.ty).1);
    assert_ne!(aligned, reversed);
    let mut bad = cert.clone();
    bad.slots.rows[cert.exports[0] as usize].node.value = def.value;
    assert!(vlean_refcheck::check(&bad).is_err());
}

#[test]
fn imports_freeze_and_requested_exports_never_fall_back() {
    let (mut env, ds, b) = load(PHASE);
    let mut batch = Batch::new(b);
    let mut target = None;
    for d in ds {
        if let Declaration::Simple(c) = d {
            if env.name_string(c.name) == "useAxiom" {
                target = Some(c)
            } else {
                env.add(c)
            }
        }
    }
    batch.admit(&mut env, target.clone().unwrap()).unwrap();
    batch.materialize(&env).unwrap();
    let n = env
        .consts
        .iter()
        .find(|(_, c)| env.name_string(c.name) == "baseProof")
        .unwrap()
        .0
        .to_owned();
    env.consts.get_mut(&n).unwrap().lparams.push(999);
    assert!(batch.materialize(&env).unwrap_err().0.contains("frozen"));
    assert!(batch
        .admit(&mut env, target.unwrap())
        .unwrap_err()
        .0
        .contains("frozen"));
    let (env, ds, b) = load(PHASE);
    assert!(emit_selected(env, ds, b, &["missing".into()]).is_err());
}
#[test]
fn natural_literal_exposed_by_unfolding_is_materialized() {
    let (env, ds, b) = load(include_str!("../../../tests/lean/Excluded.ndjson"));
    let cert = emit_selected(env, ds, b, &["hiddenLiteral".into()]).unwrap();
    assert!(cert
        .stores
        .expressions
        .rows
        .iter()
        .any(|row| matches!(row.node.node, ExprNode::Nat { .. })));
    check_stores(&cert);
    check_ranked_premises(&cert);
}
#[test]
fn selected_certificate_round_trips_through_bincode() {
    let (env, ds, boundary) = load(PHASE);
    let cert = emit_selected(env, ds, boundary, &["idProof".into()]).unwrap();
    let mut bytes = Vec::new();
    cert.write(&mut bytes, Format::Bincode).unwrap();
    assert_eq!(
        Certificate::read(bytes.as_slice(), Format::Bincode, 100_000_000)
            .unwrap()
            .exports
            .len(),
        1
    );
}

#[test]
fn independent_scan_emits_owned_certificates_before_scratch_rollback() {
    let (env, ds, b) = load(PHASE);
    let mut outputs = vec![];
    let report = vlean_trace::certificate::emit_supported_each(env, ds, b, |i, c| {
        check_stores(c);
        check_ranked_premises(c);
        outputs.push(c.clone());
        Ok(format!("{i}.bin"))
    })
    .unwrap();
    assert_eq!(report.len(), 10);
    assert!(report
        .iter()
        .all(|r| r.target_evidence.as_ref().unwrap().target
            && r.classification == "certificate_emitted"));
    assert!(report.iter().all(|r| r.error.is_none()));
    assert_eq!(outputs.len(), 10);
    for c in outputs {
        assert_eq!(c.exports.len(), 1);
        let mut bytes = vec![];
        c.write(&mut bytes, Format::Bincode).unwrap();
        assert_eq!(
            c,
            Certificate::read(bytes.as_slice(), Format::Bincode, 100_000_000).unwrap()
        );
    }
}

#[test]
fn independent_inductive_scan_admits_the_whole_block_for_each_export() {
    let (env, ds, boundary) = load(include_str!(
        "../../../tests/lean/InductiveAdmission.ndjson"
    ));
    let mut index = 0;
    let mut selected = HashSet::new();
    for decl in &ds {
        match decl {
            Declaration::Simple(_) => index += 1,
            Declaration::Inductive { types, ctors, recs } => {
                let count = types.len() + ctors.len() + recs.len();
                if env.name_string(types[0].name) == "Nat" {
                    selected.extend(index..index + count);
                }
                index += count;
            }
        }
    }
    let report = vlean_trace::certificate::emit_supported_filtered(
        env,
        ds,
        boundary,
        None,
        (None, Some(&selected)),
        |i, cert| {
            assert_eq!(cert.exports.len(), 1);
            assert!(cert.imports.is_empty());
            assert_eq!(cert.slots.rows.len(), 4);
            assert!(cert.rules.iter().any(|row| row.rule == "adm-direct"));
            check_stores(cert);
            for row in &cert.rules {
                vlean_cert::schema::catalog()
                    .validate_rule_shape(row)
                    .unwrap();
            }
            Ok(format!("{i}.bin"))
        },
    )
    .unwrap();
    assert_eq!(report.len(), 4);
    assert!(report
        .iter()
        .all(|entry| entry.error.is_none() && entry.file.is_some()));
}

#[test]
fn materialization_rejects_arena_rollback_without_needing_another_admission() {
    let (mut env, ds, b) = load(PHASE);
    let cp = env.store.checkpoint();
    let mut batch = Batch::new(b);
    let mut target = None;
    for d in ds {
        if let Declaration::Simple(c) = d {
            if env.name_string(c.name) == "polyId" {
                target = Some(c)
            } else {
                env.add(c);
            }
        }
    }
    batch.admit(&mut env, target.unwrap()).unwrap();
    env.store.rollback(cp);
    assert!(batch.materialize(&env).unwrap_err().0.contains("arena"));
}

#[test]
fn scan_shards_preserve_certificates_and_row_limits_are_explicit_failures() {
    let (env, ds, b) = load(PHASE);
    let mut whole = std::collections::BTreeMap::new();
    vlean_trace::certificate::emit_supported_each(env, ds, b, |i, c| {
        whole.insert(i, c.clone());
        Ok(format!("{i}.bin"))
    })
    .unwrap();
    let mut seen = HashSet::new();
    for part in 0..2 {
        let (env, ds, b) = load(PHASE);
        let report = vlean_trace::certificate::emit_supported_limited(
            env,
            ds,
            b,
            None,
            Some((part, 2)),
            |i, c| {
                assert_eq!(whole.get(&i), Some(c));
                assert!(seen.insert(i));
                Ok(format!("{i}.bin"))
            },
        )
        .unwrap();
        assert!(report.iter().all(|r| r.index % 2 == part));
        assert!(report
            .iter()
            .all(|r| r.target_evidence.as_ref().unwrap().target));
        assert!(report
            .iter()
            .all(|r| r.classification == "certificate_emitted"));
    }
    assert_eq!(seen.len(), whole.len());
    let (env, ds, b) = load(PHASE);
    let report =
        vlean_trace::certificate::emit_supported_limited(env, ds, b, Some(1), None, |_, _| {
            panic!("cap must prevent emission")
        })
        .unwrap();
    assert_eq!(report.len(), 10);
    assert!(report
        .iter()
        .all(|r| r.target_evidence.as_ref().unwrap().target
            && r.classification == "resource_limit"
            && r.row_budget == Some(1)));
    assert!(report
        .iter()
        .all(|r| r.file.is_none() && r.error.as_ref().unwrap().contains("row limit")));
}

#[test]
fn row_limit_failure_can_retry_without_stale_admission_or_witness() {
    let (mut env, ds, _) = load(PHASE);
    let c = ds
        .into_iter()
        .find_map(|d| match d {
            Declaration::Simple(c) if env.name_string(c.name) == "polyId" => Some(c),
            _ => None,
        })
        .unwrap();
    let mut r = vlean_trace::emission::Recording::new();
    r.set_row_limit(Some(1));
    assert!(r
        .admit_declaration(
            &mut env,
            c.clone(),
            0,
            vlean_trace::tc::Options {
                unfold_theorems: false
            }
        )
        .unwrap_err()
        .0
        .contains("row limit"));
    assert!(r.row_limit_hit());
    assert!(r.rules().is_empty());
    assert!(r.admissions().is_empty());
    assert!(env.get(c.name).is_none());
    r.set_row_limit(None);
    assert!(!r.row_limit_hit());
    r.admit_declaration(
        &mut env,
        c.clone(),
        0,
        vlean_trace::tc::Options {
            unfold_theorems: false,
        },
    )
    .unwrap();
    assert!(r.admissions().contains_key(&c.name));
    assert!(env.get(c.name).is_some());
}

#[test]
fn capped_batch_reports_peak_rows_even_after_rollback() {
    let (mut env, units, mut boundary) = load(PHASE);
    let failure =
        emit_batch_with_usage(&mut env, &mut boundary, [&units[2]], Some(1), None).unwrap_err();
    assert!(failure.row_limit_hit);
    assert_eq!(failure.unit_usage, Some((0, 1)));
}

#[test]
fn corrupt_block_member_info_is_rejected_against_frozen_hashes() {
    for name in ["Eq", "Eq.refl", "Eq.rec"] {
        let mut source = vlean_import::Import::new();
        source.read(Cursor::new(INIT)).unwrap();
        let n = *source
            .by_name
            .keys()
            .find(|&&n| source.name_string(n) == name)
            .unwrap();
        let index = source.by_name[&n] as usize;
        source.decls[index].info = vlean_hash::ZERO;
        let (env, ds) = env::load(Cursor::new(INIT)).unwrap();
        let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
        let error = emit_selected(env, ds, boundary, &["Eq.symm".into()]).unwrap_err();
        assert!(
            error.0.contains("boundary hash mismatch"),
            "{name}: {error}"
        );
    }
}

#[test]
fn selected_multi_export_batch_can_bind_an_imported_definition_value() {
    let c = emit(PHASE, &["throughDelta", "throughLet"]);
    assert_eq!(c.exports.len(), 2);
    assert!(c
        .imports
        .iter()
        .any(|i| i.bind_value && c.slots.rows[i.slot as usize].node.kind == SlotKind::Definition));
    assert!(c.rules.iter().any(|r| r.rule == "red-delta"
        && number(r, "premise_0_rank") == 0
        && number(r, "premise_1_rank") == 0));
    check_stores(&c);
    check_ranked_premises(&c);
}

#[test]
fn target_evidence_checks_unfolded_bodies_independently_of_emission() {
    let (env, ds, b) = load(include_str!("../../../tests/lean/Excluded.ndjson"));
    let mut index = 0;
    let mut selected = HashSet::new();
    for d in &ds {
        match d {
            Declaration::Simple(c) => {
                if env.name_string(c.name) == "hiddenLiteral" {
                    selected.insert(index);
                }
                index += 1;
            }
            Declaration::Inductive { types, ctors, recs } => {
                index += types.len() + ctors.len() + recs.len()
            }
        }
    }
    assert_eq!(selected.len(), 1);
    let report = vlean_trace::certificate::emit_supported_filtered(
        env,
        ds,
        b,
        Some(10000),
        (None, Some(&selected)),
        |i, cert| {
            check_ranked_premises(cert);
            Ok(format!("{i}.bin"))
        },
    )
    .unwrap();
    let e = report[0].target_evidence.as_ref().unwrap();
    assert!(e.candidate);
    assert!(e.target);
    assert_eq!(e.failed_clause, None);
    assert!(e.unfolded_constants.iter().any(|n| n == "wrappedNat"));
    assert_eq!(report[0].classification, "certificate_emitted");
}

#[test]
fn independent_batches_share_interfaces_and_reject_changed_definition_bodies() {
    let a = emit(PHASE, &["useAxiom"]);
    let b = emit(PHASE, &["idProof", "useAxiom"]);
    for i in &a.imports {
        let name = a.slots.rows[i.slot as usize].node.name;
        let j = b
            .imports
            .iter()
            .find(|j| b.slots.rows[j.slot as usize].node.name == name)
            .unwrap();
        assert_eq!(i.address, j.address);
        assert_eq!(i.info, j.info);
        assert_eq!(i.axioms, j.axioms);
    }
    let (mut env, ds, boundary) = load(PHASE);
    let mut selected = None;
    for d in ds {
        if let Declaration::Simple(mut c) = d {
            if env.name_string(c.name) == "deltaId" {
                selected = Some(c);
                continue;
            }
            if env.name_string(c.name) == "polyId" {
                let v = env.store.sort(0);
                if let env::ConstKind::Def { value, .. } = &mut c.kind {
                    *value = v;
                }
            }
            env.add(c);
        }
    }
    let mut batch = Batch::new(boundary);
    batch.admit(&mut env, selected.unwrap()).unwrap();
    let error = batch.materialize(&env).unwrap_err();
    assert_eq!(error.to_string(), "frozen dependency missing/changed for 3");
}

#[test]
fn tracing_checks_reserved_addresses_in_the_selected_closure() {
    let fixture =
        include_str!("../../../tests/lean/PhaseA.ndjson").replace("\"polyId\"", "\"outParam\"");
    let emit = |name: &str| {
        let (env, ds, boundary) = load(&fixture);
        emit_selected(env, ds, boundary, &[name.to_owned()])
    };
    assert!(emit("baseP").is_ok());
    assert!(emit("outParam")
        .unwrap_err()
        .to_string()
        .contains("reserved kernel name"));
}

#[test]
fn recording_checks_the_quotient_constructor_before_admitting_lift() {
    use vlean_trace::certificate::emit_unit;
    let fixture = include_str!("../../../tests/lean/VectorAttach.ndjson");
    let (mut env, ds, mut boundary) = load(fixture);
    for unit in ds {
        let members = match &unit {
            Declaration::Simple(c) => vec![c],
            Declaration::Inductive { types, ctors, recs } => {
                types.iter().chain(ctors).chain(recs).collect()
            }
        };
        if env.name_string(members[0].name) == "Quot.lift" {
            let mk = env.prims.quot_mk.unwrap();
            let ctor = env.consts.remove(&mk).unwrap();
            let (err, _) = emit_unit(&mut env, &mut boundary, &unit, usize::MAX).unwrap_err();
            assert!(
                err.to_string().contains("Quot.lift requires Quot.mk"),
                "{err}"
            );
            env.add(ctor);
            let honest = emit_unit(&mut env, &mut boundary, &unit, usize::MAX).unwrap();
            let rule = honest
                .rules
                .iter()
                .find(|r| r.rule == "adm-quot-lift")
                .unwrap();
            let slot = &honest.slots.rows[number(rule, "k") as usize].node;
            assert_eq!(slot.kind, SlotKind::QuotMk);
            assert_eq!(number(rule, "premise_2_rank"), 0);
            return;
        }
        for &c in &members {
            env.add(c.clone());
        }
    }
    panic!("no Quot.lift in fixture");
}

#[test]
fn recording_protects_the_quot_sound_axiom() {
    let wrong = include_str!("../../../tests/lean/PhaseA.ndjson")
        .lines()
        .next()
        .unwrap();
    let wrong = format!(
        r#"{wrong}
{{"in":1,"str":{{"pre":0,"str":"Quot"}}}}
{{"in":2,"str":{{"pre":1,"str":"sound"}}}}
{{"ie":0,"sort":0}}
{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}}}
"#
    );
    let (env, ds, boundary) = load(&wrong);
    let err = emit_selected(env, ds, boundary, &["Quot.sound".to_owned()]).unwrap_err();
    assert!(err.to_string().contains("reserved kernel name"), "{err}");
    let canonical = emit(
        include_str!("../../../tests/lean/VectorAttach.ndjson"),
        &["Quot.sound"],
    );
    assert_eq!(
        canonical.slots.rows[canonical.exports[0] as usize]
            .node
            .kind,
        SlotKind::Axiom
    );
}

#[test]
fn recording_checks_both_domains_of_a_wrapped_index() {
    let c = emit(
        include_str!("inputs/family-domains.ndjson"),
        &["AliasIndex.rec"],
    );
    let step = c
        .rules
        .iter()
        .find(|r| {
            r.rule == "open-tele-snoc"
                && number(r, "index_domain") == 1
                && number(r, "A") != number(r, "X")
        })
        .unwrap();
    for (domain, ty, sort, read, red) in [
        ("A", "A_type", "A_sort", "premise_5_rank", "premise_6_rank"),
        ("X", "X_type", "X_sort", "premise_3_rank", "premise_4_rank"),
    ] {
        assert!(c.rules.iter().any(|r| r.rank == Some(number(step, read))
            && r.rule.starts_with("check-")
            && number(r, "e") == number(step, domain)));
        assert!(matches!(
            c.stores.expressions.rows[number(step, sort) as usize]
                .node
                .node,
            ExprNode::Sort { .. }
        ));
        assert_eq!(
            step.fields.contains_key(red),
            number(step, ty) != number(step, sort)
        );
    }
    vlean_refcheck::check(&c).unwrap();
}

#[test]
fn repository_admission_units_replay() {
    use vlean_trace::certificate::emit_unit;
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
    let mut inputs = std::fs::read_dir(fixtures)
        .unwrap()
        .map(|p| p.unwrap().path())
        .filter(|p| p.extension().is_some_and(|s| s == "ndjson"))
        .collect::<Vec<_>>();
    inputs.sort();
    for path in inputs {
        let (mut env, units, mut boundary) = load(&std::fs::read_to_string(&path).unwrap());
        for unit in units {
            let members = match &unit {
                Declaration::Simple(c) => vec![c],
                Declaration::Inductive { types, ctors, recs } => {
                    types.iter().chain(ctors).chain(recs).collect()
                }
            };
            let name = env.name_string(members[0].name);
            let cert = emit_unit(&mut env, &mut boundary, &unit, usize::MAX)
                .unwrap_or_else(|(e, _)| panic!("{} {name}: {e}", path.display()));
            vlean_refcheck::check(&cert)
                .unwrap_or_else(|e| panic!("{} {name}: {e}", path.display()));
            for c in members {
                env.add(c.clone());
            }
        }
    }
}

#[test]
fn projection_typing_reports_the_catalog_restrictions() {
    for (input, names, reason) in [
        (
            include_str!("inputs/conversions.ndjson"),
            &["indexedField", "indexedInfer", "indexedBeta"][..],
            "indexed projection family",
        ),
        (
            include_str!("inputs/projection-alias.ndjson"),
            &["AliasedStructure.x"][..],
            "data projection requires a syntactic nonzero result sort",
        ),
    ] {
        for name in names {
            let (env, units, boundary) = load(input);
            let error = emit_selected(env, units, boundary, &[name.to_string()]).unwrap_err();
            assert!(error.to_string().contains(reason), "{name}: {error}");
        }
    }
}
