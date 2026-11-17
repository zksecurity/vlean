use std::{collections::HashSet, io::Cursor};
use vlean_cert::{ArrayNode, Certificate, ExprNode, Field, Format, SlotKind, SlotRole};
use vlean_trace::{
    certificate::{emit_selected, Batch, Boundary},
    env::{self, Declaration},
};
fn load(text: &str) -> (env::Env, Vec<Declaration>, Boundary) {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(text)).unwrap();
    let (env, ds) = env::load(Cursor::new(text)).unwrap();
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
        [0; 8],
    )
    .unwrap()
}
fn number(row: &vlean_cert::RuleInstance, k: &str) -> u64 {
    match row.fields[k] {
        Field::Integer(x) => x,
        _ => panic!(),
    }
}
fn fact(text: &str, row: &vlean_cert::RuleInstance) -> (String, Vec<u64>) {
    let relation = text.split('(').next().unwrap().to_string();
    let args = text[relation.len()..]
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '+')
        .filter(|s| !s.is_empty())
        .map(|s| {
            let mut p = s.split('+');
            let x = p.next().unwrap();
            x.parse::<u64>().unwrap_or_else(|_| number(row, x))
                + p.next().map(|x| x.parse::<u64>().unwrap()).unwrap_or(0)
        })
        .collect();
    (relation, args)
}
fn check_ranked_premises(cert: &Certificate) {
    let mut facts = HashSet::new();
    for i in &cert.imports {
        let slot = &cert.slots.rows[i.slot as usize].node;
        if i.bind_type {
            facts.insert((("ConstType".into(), vec![i.slot, slot.u, slot.ty]), 0));
        }
        if i.bind_value {
            facts.insert((("ConstValue".into(), vec![i.slot, slot.value.unwrap()]), 0));
        }
    }
    for row in &cert.rules {
        let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
        vlean_cert::schema::catalog()
            .validate_rule_shape(row)
            .unwrap();
        if let Some(rank) = row.rank {
            for (i, p) in schema.premises.iter().enumerate() {
                let key = format!("premise_{i}_rank");
                if let Some(Field::Integer(q)) = row.fields.get(&key) {
                    assert!(*q < rank);
                    assert!(
                        facts.contains(&(fact(&p.fact, row), *q)),
                        "{} missing {} at {}",
                        row.rule,
                        p.fact,
                        q
                    );
                }
            }
            facts.insert((fact(&schema.conclusion, row), rank));
            if row.rule.starts_with("adm-") {
                let id = number(row, "c");
                let s = &cert.slots.rows[id as usize].node;
                assert_eq!(s.role, SlotRole::Admitted { rank });
                facts.insert((("ConstType".into(), vec![id, s.u, s.ty]), rank));
                if s.kind == SlotKind::Definition {
                    facts.insert((("ConstValue".into(), vec![id, s.value.unwrap()]), rank));
                }
            }
        }
    }
}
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
    batch.materialize(&env, [0; 8]).unwrap();
    let n = env
        .consts
        .iter()
        .find(|(_, c)| env.name_string(c.name) == "baseProof")
        .unwrap()
        .0
        .to_owned();
    env.consts.get_mut(&n).unwrap().lparams.push(999);
    assert!(batch
        .materialize(&env, [0; 8])
        .unwrap_err()
        .0
        .contains("frozen"));
    assert!(batch
        .admit(&mut env, target.unwrap())
        .unwrap_err()
        .0
        .contains("frozen"));
    let (env, ds, b) = load(PHASE);
    assert!(emit_selected(env, ds, b, &["missing".into()], [0; 8]).is_err());
}
#[test]
fn hidden_literal_is_rejected_during_materialization() {
    let (env, ds, b) = load(include_str!("../../../tests/lean/Excluded.ndjson"));
    let err = emit_selected(env, ds, b, &["hiddenLiteral".into()], [0; 8]).unwrap_err();
    assert!(err.0.contains("literal/projection"), "{}", err.0);
}
#[test]
fn cli_writes_binary_and_preserves_output_on_failed_selection() {
    let path = std::env::temp_dir().join(format!("vlean-certify-test-{}.bin", std::process::id()));
    let input =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
    let status = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-certify"))
        .arg(&input)
        .arg(&path)
        .args([
            "--export",
            "idProof",
            "--prims",
            "0,0,0,0,0,0,0,0",
            "--bincode",
        ])
        .output()
        .unwrap();
    assert!(status.status.success(), "{:?}", status);
    let bytes = std::fs::read(&path).unwrap();
    assert_eq!(
        Certificate::read(bytes.as_slice(), Format::Bincode, 100_000_000)
            .unwrap()
            .exports
            .len(),
        1
    );
    let bad = std::process::Command::new(env!("CARGO_BIN_EXE_vlean-certify"))
        .arg(&input)
        .arg(&path)
        .args(["--export", "missing", "--prims", "0,0,0,0,0,0,0,0"])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert_eq!(std::fs::read(&path).unwrap(), bytes);
    std::fs::remove_file(path).unwrap();
}

#[test]
fn independent_scan_emits_owned_certificates_before_scratch_rollback() {
    let (env, ds, b) = load(PHASE);
    let mut outputs = vec![];
    let report = vlean_trace::certificate::emit_supported_each(env, ds, b, [0; 8], |i, c| {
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
    assert!(batch
        .materialize(&env, [0; 8])
        .unwrap_err()
        .0
        .contains("arena"));
}

#[test]
fn scan_shards_preserve_certificates_and_row_limits_are_explicit_failures() {
    let (env, ds, b) = load(PHASE);
    let mut whole = std::collections::BTreeMap::new();
    vlean_trace::certificate::emit_supported_each(env, ds, b, [0; 8], |i, c| {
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
            [0; 8],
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
    let report = vlean_trace::certificate::emit_supported_limited(
        env,
        ds,
        b,
        [0; 8],
        Some(1),
        None,
        |_, _| panic!("cap must prevent emission"),
    )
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
        let error = emit_selected(env, ds, boundary, &["Eq.symm".into()], [0; 8]).unwrap_err();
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
        [0; 8],
        Some(10000),
        (None, Some(&selected)),
        |_, _| panic!("hidden body cannot be materialized"),
    )
    .unwrap();
    let e = report[0].target_evidence.as_ref().unwrap();
    assert!(e.candidate);
    assert!(!e.target);
    assert_eq!(e.failed_clause.as_deref(), Some("c_unfolded_body"));
    assert!(e.unfolded_constants.iter().any(|n| n == "wrappedNat"));
    assert_eq!(report[0].classification, "extension_requirement");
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
    if batch.admit(&mut env, selected.unwrap()).is_ok() {
        assert!(batch.materialize(&env, [0; 8]).is_err());
    }
}
