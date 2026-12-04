use std::io::Cursor;

use vlean_cert::{
    ArrayNode, Certificate, ExprNode, ExpressionArray, Field, Fields, Format, Level, LevelNode,
    Row, RuleInstance, SlotKind,
};
use vlean_hash as hash;
use vlean_refcheck::{check, check_with_rank_bits, DEFAULT_RANK_BITS};
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

const PHASE: &str = include_str!("../../../tests/lean/PhaseA.ndjson");
const INIT: &str = include_str!("../../../tests/lean/InitSelected.ndjson");
const EXISTS_TRUE_LEFT: &str = include_str!("../../../tests/lean/ExistsTrueLeft.ndjson");
const ETA_DOMAIN: &str = include_str!("../../../tests/lean/EtaDomain.ndjson");
const NESTED: &str = include_str!("../../../tests/lean/NestedAdmission.ndjson");
const INDUCTIVES: &str = include_str!("../../../tests/lean/InductiveAdmission.ndjson");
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

fn emit(text: &str, names: &[&str]) -> (Certificate, vlean_import::Import) {
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(text)).unwrap();
    let (env, ds) = env::load(Cursor::new(text)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let names = names.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let cert = emit_selected(env, ds, boundary, &names).unwrap();
    (cert, source)
}

fn n(row: &RuleInstance, name: &str) -> u64 {
    let Field::Integer(value) = row.fields[name] else {
        panic!("expected integer {name}")
    };
    value
}

fn row_mut<'a>(cert: &'a mut Certificate, rule: &str) -> &'a mut RuleInstance {
    cert.rules.iter_mut().find(|row| row.rule == rule).unwrap()
}

fn set(row: &mut RuleInstance, field: &str, value: u64) {
    *row.fields.get_mut(field).unwrap() = Field::Integer(value);
}

fn reject(cert: &Certificate, reason: &str) {
    let error = check(cert).unwrap_err().to_string();
    assert!(error.contains(reason), "expected {reason:?}, got {error:?}");
}

#[test]
fn honest_batches_match_importer_commitments() {
    for (source, names) in [
        (PHASE, PHASE_EXPORTS),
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
        (PHASE, &["throughDelta", "throughLet"][..]),
        (EXISTS_TRUE_LEFT, &["exists_true_left"][..]),
        (ETA_DOMAIN, &["witness"][..]),
    ] {
        let (mut cert, mut importer) = emit(source, names);
        let root = hash::export_tree(
            &names
                .iter()
                .map(|name| {
                    let index = importer
                        .decls
                        .iter()
                        .position(|d| importer.name_string(d.name) == *name)
                        .unwrap();
                    importer.core(index as u32)
                })
                .collect::<Vec<_>>(),
        );
        // A certificate is a flat inventory. Replay must follow actual dependencies.
        cert.rules.reverse();
        let batch = check(&cert).unwrap();
        assert_eq!(batch.exports.len(), names.len());
        assert_eq!(batch.export_root, hash::to_u32s(&root));
        let mut ordered_imports = Vec::new();
        for (opened, replayed) in cert.imports.iter().zip(&batch.imports) {
            let index = importer
                .decls
                .iter()
                .position(|d| hash::to_u32s(&d.address) == opened.address)
                .unwrap();
            let imported_core = importer.core(index as u32);
            ordered_imports.push(imported_core);
            assert_eq!(
                (opened.address, opened.info, opened.axioms),
                (replayed.address, replayed.info, replayed.axioms)
            );
        }
        assert_eq!(
            batch.import_chain,
            hash::to_u32s(&hash::import_fold(&ordered_imports).unwrap())
        );
        for format in [Format::Json, Format::Bincode] {
            let mut bytes = vec![];
            cert.write(&mut bytes, format).unwrap();
            let read = Certificate::read(bytes.as_slice(), format, 1 << 24).unwrap();
            assert_eq!(check(&read).unwrap(), batch);
        }
    }
}

#[test]
fn nested_batches_match_every_importer_core() {
    let roots = [
        "Rose",
        "ArrayRose",
        "Layers",
        "Repeated",
        "RankedRose",
        "LeftNested",
        "RightNested",
        "ReflexiveRose",
        "NestedProp",
        "TwoParameters",
        "NestedAxiom",
        "LevelZero",
        "LevelSame",
        "LevelUnit",
        "LevelAbsorb",
        "LevelOffset",
        "LevelZeroMax",
        "LevelZeroRight",
        "SiteRose",
        "LetRose",
        "SpecialRose",
    ];
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(NESTED)).unwrap();
    let members: Vec<_> = importer
        .decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| {
            let name = importer.name_string(d.name);
            roots
                .contains(&name.split('.').next().unwrap())
                .then_some((i, name))
        })
        .collect();
    for root in roots {
        assert!(members.iter().any(|(_, n)| n == root));
        assert!(members.iter().any(|(_, n)| n == &format!("{root}.rec")));
    }
    assert!(members.iter().any(|(_, n)| n == "TwoParameters.rec_1"));
    // Iota through `Rose.rec` and the auxiliary `Rose.rec_1` (`Rose.leaf_isLeaf`, `Rose.node_nil_isBare`).
    assert!(members.iter().any(|(_, n)| n == "Rose.node_nil_isBare"));
    let names: Vec<_> = members.iter().map(|(_, name)| name.as_str()).collect();
    let (mut cert, _) = emit(NESTED, &names);
    // Specializing the containers makes the kernel simplify `max` and `imax`, and so do the
    // `Check` premises that type the restored members; every branch of `mk_max` and of `mk_imax`
    // occurs. The `mk_imax` branches `zero-l`, `one-l`, `same` and `plain` cannot occur in a
    // nested specialization that Lean accepts; they come from the typing premises.
    let cases: std::collections::BTreeSet<_> = cert
        .rules
        .iter()
        .filter(|row| row.rule.starts_with("lmax-") || row.rule.starts_with("limax-"))
        .map(|row| row.rule.as_str())
        .collect();
    assert_eq!(
        cases,
        [
            "lmax-explicit",
            "lmax-same",
            "lmax-zero-l",
            "lmax-zero-r",
            "lmax-absorb-r",
            "lmax-absorb-l",
            "lmax-offset",
            "lmax-plain",
            "limax-pos",
            "limax-zero-r",
            "limax-zero-l",
            "limax-one-l",
            "limax-same",
            "limax-plain",
        ]
        .into_iter()
        .collect()
    );
    cert.rules.reverse();
    let replayed = check(&cert).unwrap();
    let expected = members
        .iter()
        .map(|(i, _)| importer.core(*i as u32))
        .collect::<Vec<_>>();
    let mut expected: Vec<_> = expected.iter().map(hash::to_u32s).collect();
    let mut actual: Vec<_> = replayed
        .exports
        .iter()
        .map(|core| {
            hash::to_u32s(&hash::core(
                &hash::from_u32s(core.address),
                &hash::from_u32s(core.info),
                &hash::from_u32s(core.axioms),
            ))
        })
        .collect();
    expected.sort_unstable();
    actual.sort_unstable();
    assert_eq!(actual, expected);
}

// Mutations of the nested seal and its publication chains are in `tests/nested.rs`.

#[test]
fn rejects_wrong_type_and_missing_ranked_provider() {
    let (cert, _) = emit(PHASE, PHASE_EXPORTS);
    let mut wrong_type = cert.clone();
    let typing = row_mut(&mut wrong_type, "check-sort");
    set(typing, "T", n(typing, "e"));
    reject(&wrong_type, "expression T is not Sort");

    let mut missing = cert;
    let adm = missing
        .rules
        .iter()
        .find(|row| row.rule == "adm-axiom")
        .unwrap();
    let (ty, sort, rank) = (n(adm, "t"), n(adm, "S"), n(adm, "premise_0_rank"));
    let len = missing.rules.len();
    missing.rules.retain(|row| {
        !(row.rule == "check-sort"
            && row.rank == Some(rank)
            && n(row, "e") == ty
            && n(row, "T") == sort)
    });
    assert!(missing.rules.len() < len);
    reject(&missing, "missing ranked premise");
}

#[test]
fn rejects_missing_structural_provider() {
    let (mut cert, _) = emit(PHASE, &["baseP", "baseProof"]);
    let typing = cert
        .rules
        .iter()
        .find(|row| row.rule == "check-const")
        .unwrap();
    let (ty, args) = (n(typing, "t"), n(typing, "us"));
    assert_eq!(ty, n(typing, "T"));
    let len = cert.rules.len();
    cert.rules
        .retain(|row| !(row.rule == "linsts-skip" && n(row, "e") == ty && n(row, "us") == args));
    assert!(cert.rules.len() < len);
    reject(&cert, "missing structural premise LInstS");
}

#[test]
fn rejects_rank_cycle_and_out_of_range_rank() {
    let (cert, _) = emit(PHASE, PHASE_EXPORTS);
    let mut cyclic = cert.clone();
    let a = cyclic.slots.rows[0].node.ty;
    cyclic.rules.push(RuleInstance {
        rule: "defeq-symm".into(),
        fields: Fields::from([
            ("a".into(), Field::Integer(a)),
            ("b".into(), Field::Integer(a)),
            ("strict".into(), Field::Integer(1)),
            ("premise_0_rank".into(), Field::Integer(1)),
        ]),
        rank: Some(1),
    });
    reject(&cyclic, "premise rank must be strictly smaller");

    let mut out_of_range = cert;
    let mut unused = row_mut(&mut out_of_range, "check-sort").clone();
    unused.rank = Some(1 << DEFAULT_RANK_BITS);
    out_of_range.rules.push(unused);
    reject(&out_of_range, "conclusion rank out of range");
}

#[test]
fn narrowed_rank_width_checks_rule_and_slot_ranks() {
    let (mut cert, _) = emit(PHASE, &["baseP"]);
    check_with_rank_bits(&cert, 2).unwrap();
    assert!(check_with_rank_bits(&cert, 1)
        .unwrap_err()
        .to_string()
        .contains("admission rank out of range"));

    let mut spare = row_mut(&mut cert, "check-sort").clone();
    spare.rank = Some(3);
    cert.rules.push(spare.clone());
    check_with_rank_bits(&cert, 2).unwrap();
    spare.rank = Some(4);
    cert.rules.push(spare);
    assert!(check_with_rank_bits(&cert, 2)
        .unwrap_err()
        .to_string()
        .contains("conclusion rank out of range"));
}

#[test]
fn rejects_exists_true_left_eta_freshness_mutation() {
    let (mut cert, _) = emit(EXISTS_TRUE_LEFT, &["exists_true_left"]);
    check(&cert).unwrap();
    let eta = row_mut(&mut cert, "defeq-eta");
    assert_eq!(n(eta, "d"), 1);
    set(eta, "d", 0);
    vlean_cert::schema::catalog()
        .validate_rule_shape(eta)
        .unwrap();
    let (z, domain, body, args, f) = (
        n(eta, "z"),
        n(eta, "A"),
        n(eta, "s_prime"),
        n(eta, "args"),
        n(eta, "f"),
    );
    assert_eq!(body, n(eta, "y"));
    reject(&cert, "free-variable level is not fresh");

    // Rebuild the carried variable and bounds at level 0. The substitution
    // still uses the same ids and its result remains the eta application.
    let variable = &mut cert.stores.expressions.rows[z as usize].node;
    assert_eq!(
        variable.node,
        ExprNode::Fvar {
            level: 1,
            ty: domain
        }
    );
    variable.node = ExprNode::Fvar {
        level: 0,
        ty: domain,
    };
    variable.fvb = 1;
    // The checked eta body also types the opened variable at its carried level.
    for row in &mut cert.rules {
        if matches!(row.rule.as_str(), "check-fvar" | "infer-fvar") && n(row, "e") == z {
            set(row, "d", 0);
        }
    }
    let application = &mut cert.stores.expressions.rows[body as usize].node;
    assert_eq!(
        application.node,
        ExprNode::App {
            function: f,
            argument: z
        }
    );
    application.fvb = 1;
    let args = &mut cert.stores.expression_arrays.rows[args as usize].node;
    assert!(matches!(args.node, ArrayNode::Snoc { entry, .. } if entry == z));
    args.fvb = 1;
    assert_eq!(cert.stores.expressions.rows[f as usize].node.fvb, 1);
    reject(&cert, "free-variable level is not fresh");
}

#[test]
fn rejects_eta_without_its_domain_equality() {
    let (mut cert, _) = emit(ETA_DOMAIN, &["witness"]);
    check(&cert).unwrap();
    let eta = row_mut(&mut cert, "defeq-eta");
    let (a, b, rank) = (n(eta, "A"), n(eta, "A_prime"), n(eta, "premise_2_rank"));
    assert_ne!(a, b);
    assert!(rank > 1);
    eta.fields.remove("premise_2_rank").unwrap();
    assert!(vlean_cert::schema::catalog()
        .validate_rule_shape(eta)
        .is_err());
    reject(&cert, "missing field premise_2_rank");

    // Other consumers can still use the shared provider at its honest rank.
    let eta = row_mut(&mut cert, "defeq-eta");
    let unprovided = rank - 1;
    eta.fields
        .insert("premise_2_rank".into(), Field::Integer(unprovided));
    vlean_cert::schema::catalog()
        .validate_rule_shape(eta)
        .unwrap();
    reject(
        &cert,
        &format!("(defeq-eta): missing ranked premise 2 DefEq({a}, {b}, 1) at {unprovided}"),
    );

    // Removing the shared provider itself must also leave an unsatisfied lookup.
    set(row_mut(&mut cert, "defeq-eta"), "premise_2_rank", rank);
    let len = cert.rules.len();
    cert.rules.retain(|row| {
        !(row.rule.starts_with("defeq-")
            && row.rank == Some(rank)
            && n(row, "a") == a
            && (if row.rule == "defeq-eta" {
                n(row, "f")
            } else {
                n(row, "b")
            }) == b)
    });
    assert_eq!(cert.rules.len() + 1, len);
    reject(&cert, &format!("DefEq({a}, {b}, 1) at {rank}"));
}

#[test]
fn rejects_import_opening_and_binding_mutations() {
    let (cert, _) = emit(PHASE, &["throughDelta", "throughLet"]);
    check(&cert).unwrap();
    let index = cert.imports.iter().position(|i| i.bind_value).unwrap();

    let mut altered = cert.clone();
    altered.imports[index].info[0] ^= 1;
    reject(&altered, "import info digest mismatch");

    let mut altered = cert.clone();
    // Remove redundant digest rows so a dependent digest cannot fail first.
    altered.rules.retain(|row| row.rule != "digest");
    check(&altered).unwrap();
    altered.imports[index].address[0] ^= 1;
    altered.imports[index].bind_value = false;
    reject(&altered, "import address mismatch");

    let mut altered = cert.clone();
    let slot = altered.imports[index].slot as usize;
    let definition = &mut altered.slots.rows[slot].node;
    let value = definition.value.unwrap();
    assert_ne!(definition.ty, value);
    definition.ty = value;
    reject(&altered, "import type digest mismatch");

    let mut altered = cert.clone();
    altered.imports[index].bind_value = false;
    reject(&altered, "missing ranked premise 0 ConstValue");

    let mut altered = cert;
    let slot = altered.imports[index].slot as usize;
    altered.slots.rows[slot].node.value = Some(altered.slots.rows[slot].node.ty);
    reject(&altered, "import value digest mismatch");
}

#[test]
fn rejects_missing_admission_and_wrong_admission_axioms() {
    let (cert, _) = emit(PHASE, &["baseP"]);
    let mut missing = cert.clone();
    missing.rules.retain(|row| row.rule != "adm-axiom");
    reject(&missing, "admitted slot lacks a valid admission row");

    let mut wrong = cert;
    let slot = wrong.exports[0] as usize;
    let empty = wrong
        .stores
        .axiom_sets
        .iter()
        .find(|set| set.addresses.as_deref() == Some(&[]))
        .unwrap()
        .id;
    assert_ne!(wrong.slots.rows[slot].node.ax, empty);
    wrong.slots.rows[slot].node.ax = empty;
    set(row_mut(&mut wrong, "adm-axiom"), "ax", empty);
    reject(&wrong, "admission axiom set mismatch");
}

#[test]
fn structural_shortcuts_check_telescope_and_universe_instantiation_preconditions() {
    let (cert, _) = emit(EXISTS_TRUE_LEFT, &["exists_true_left"]);
    let eta = cert
        .rules
        .iter()
        .find(|row| row.rule == "defeq-eta")
        .unwrap();
    let (array, domain, function) = (n(eta, "args"), n(eta, "A"), n(eta, "f"));

    let mut bad_abs = cert.clone();
    bad_abs.rules.push(RuleInstance {
        rule: "abs-skip".into(),
        fields: Fields::from([
            ("e".into(), Field::Integer(domain)),
            ("s".into(), Field::Integer(array)),
            ("d".into(), Field::Integer(0)),
            ("k".into(), Field::Integer(0)),
        ]),
        rank: None,
    });
    reject(
        &bad_abs,
        "abstraction telescope has an invalid free-variable level",
    );

    let mut bad_linst = cert;
    bad_linst.rules.push(RuleInstance {
        rule: "linst-skip".into(),
        fields: Fields::from([
            ("e".into(), Field::Integer(function)),
            ("us".into(), Field::Integer(0)),
        ]),
        rank: None,
    });
    reject(
        &bad_linst,
        "universe instantiation input has free variables",
    );
}

#[test]
fn rejects_bad_store_attributes_and_open_shortcut_substitution() {
    let (cert, _) = emit(PHASE, PHASE_EXPORTS);
    let mut bad_attr = cert.clone();
    let bvar = bad_attr
        .stores
        .expressions
        .rows
        .iter_mut()
        .find(|row| matches!(row.node.node, ExprNode::Bvar { index: 0 }))
        .unwrap();
    bvar.node.lbr = 0;
    let entry = bvar.seq;
    reject(&bad_attr, "expression bounds mismatch");

    let mut bad_substitution = cert;
    let s = bad_substitution.stores.expression_arrays.rows.len() as u64;
    bad_substitution.stores.expression_arrays.rows.push(Row {
        seq: s,
        tag: 0,
        node: ExpressionArray {
            node: ArrayNode::Snoc { prefix: 0, entry },
            len: 1,
            lbr: 1,
            fvb: 0,
        },
    });
    bad_substitution.rules.push(RuleInstance {
        rule: "inst-skip".into(),
        fields: Fields::from([
            ("e".into(), Field::Integer(entry)),
            ("s".into(), Field::Integer(s)),
            ("k".into(), Field::Integer(1)),
        ]),
        rank: None,
    });
    reject(
        &bad_substitution,
        "instantiation substitution contains loose bound variables",
    );
}

#[test]
fn interleaved_provider_ids_use_store_order_per_tag() {
    let (mut cert, _) = emit(PHASE, &["baseP"]);
    assert_eq!(cert.stores.levels.providers, 1);
    // Append two independent rows without changing any of the existing ids.
    // Retag that whole level table to preserve ids via seq * N + tag.
    let store = &mut cert.stores.levels;
    store.providers = 2;
    for row in &mut store.rows {
        row.tag = (row.seq % 2) as u32;
        row.seq /= 2;
    }
    let next = store.rows.len() as u64;
    let extra = |id| Row {
        seq: id / 2,
        tag: (id % 2) as u32,
        node: Level {
            node: LevelNode::Zero,
            lpb: 0,
        },
    };
    store.rows.extend([extra(next + 1), extra(next)]);
    check(&cert).unwrap();
    cert.stores.levels.rows.push(extra(next));
    reject(&cert, "sequence does not increase within provider");
}

/// Replace the K row's `family_slot` by another inductive and its `family_head` by a fresh
/// `const` of that inductive at the same universes. Only the constructor-parent premise and
/// the family spine then refer to the substituted inductive.
fn k_row_with_other_inductive(cert: &mut Certificate) {
    let row = cert.rules.iter().find(|r| r.rule == "red-iota-k").unwrap();
    let (family, head) = (n(row, "family_slot"), n(row, "family_head"));
    let slots = cert.slots.providers;
    let other = cert
        .slots
        .rows
        .iter()
        .filter(|s| s.node.kind == SlotKind::Inductive)
        .map(|s| s.id(slots).unwrap())
        .find(|&id| id != family)
        .unwrap();
    let exprs = &mut cert.stores.expressions;
    assert_eq!(exprs.providers, 1);
    let mut replacement = exprs.rows[head as usize].clone();
    let ExprNode::Const { slot, .. } = &mut replacement.node.node else {
        panic!("K family head is not a constant");
    };
    assert_eq!(*slot, family);
    *slot = other;
    replacement.seq = exprs.rows.len() as u64;
    exprs.rows.push(replacement);
    let id = exprs.rows.len() as u64 - 1;
    let row = row_mut(cert, "red-iota-k");
    set(row, "family_slot", other);
    set(row, "family_head", id);
}

#[test]
fn k_reduction_requires_the_recursors_inductive() {
    let (honest, _) = emit(INDUCTIVES, &["Eq.rec", "computedIdentity"]);
    check(&honest).unwrap();
    let row = honest
        .rules
        .iter()
        .find(|r| r.rule == "red-iota-k")
        .unwrap();
    let (k, family) = (n(row, "k"), n(row, "family_slot"));
    let parent =
        |r: &RuleInstance| r.rule == "ctor-parent" && n(r, "k") == k && n(r, "c") == family;
    assert!(honest.rules.iter().any(parent));

    let mut missing = honest.clone();
    missing.rules.retain(|r| !parent(r));
    reject(&missing, "missing structural premise CtorOf");

    let mut other = honest;
    k_row_with_other_inductive(&mut other);
    reject(&other, "missing structural premise CtorOf");
}

/// A row of `rule` at `rank` whose fields are all id 0 (or the zero digest), with every
/// unconditional premise rank present. It passes the schema and the store-range checks.
fn zero_row(rule: &str, rank: u64) -> RuleInstance {
    use vlean_cert::schema::{catalog, FieldType};
    let schema = catalog().rule(rule).unwrap();
    let mut fields: Fields = schema
        .fields
        .iter()
        .map(|(name, kind)| {
            let value = match kind {
                FieldType::Digest => Field::Digest([0; 8]),
                FieldType::Digests => Field::Digests(vec![]),
                _ => Field::Integer(0),
            };
            (name.clone(), value)
        })
        .collect();
    for (index, premise) in schema.premises.iter().enumerate() {
        if premise.optional_equal.is_none() && premise.present_if.is_none() {
            fields.insert(format!("premise_{index}_rank"), Field::Integer(0));
        }
    }
    let row = RuleInstance {
        rule: rule.into(),
        fields,
        rank: Some(rank),
    };
    catalog().validate_rule_shape(&row).unwrap();
    row
}

#[test]
fn family_rows_reject_a_nested_seal_without_panicking() {
    let (honest, _) = emit(NESTED, &["NestedAxiom", "NestedAxiom.rec_1"]);
    check(&honest).unwrap();
    let seal = honest
        .rules
        .iter()
        .find(|r| r.rule == "adm-nested-block")
        .unwrap();
    let (block, rank) = (n(seal, "block"), seal.rank.unwrap());
    for rule in ["adm-family", "family-ctor"] {
        let mut mixed = honest.clone();
        let mut row = zero_row(rule, rank);
        set(&mut row, "block", block);
        mixed.rules.push(row);
        let result = std::panic::catch_unwind(|| check(&mixed));
        let error = result
            .unwrap_or_else(|_| panic!("{rule} next to a nested seal panicked"))
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("sealed by a nested block"),
            "{rule}: {error}"
        );
    }
}

#[path = "replay/judgment_boundary.rs"]
mod judgment_boundary;

#[path = "replay/judgment_boundary_projection.rs"]
mod judgment_boundary_projection;
