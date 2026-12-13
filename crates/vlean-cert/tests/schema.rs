use std::collections::{BTreeMap, BTreeSet};
use vlean_cert::{
    schema::{catalog, FieldType},
    Field, Fields, RuleInstance, SlotKind,
};

fn integers(names: &[(&str, u64)]) -> Fields {
    names
        .iter()
        .map(|(name, n)| ((*name).into(), Field::Integer(*n)))
        .collect()
}
fn rule(name: &str, fields: Fields, rank: Option<u64>) -> RuleInstance {
    RuleInstance {
        rule: name.into(),
        fields,
        rank,
    }
}

#[test]
fn optional_premises_keep_fixed_indices_and_compare_ids() {
    // Equal F/P ids skip premise 1; unequal A'/A ids require premise 3.
    let mut row = rule(
        "check-app",
        integers(&[
            ("e", 100),
            ("f", 10),
            ("a", 11),
            ("F", 30),
            ("P", 30),
            ("A", 40),
            ("B", 41),
            ("A_prime", 42),
            ("R", 50),
            ("args", 60),
            ("nil", 0),
            ("premise_0_rank", 1),
            ("premise_2_rank", 2),
            ("premise_3_rank", 3),
        ]),
        Some(4),
    );
    let c = catalog();
    c.validate_rule_shape(&row).unwrap();
    row.fields
        .insert("premise_1_rank".into(), Field::Integer(1));
    assert!(c.validate_rule_shape(&row).is_err());
    row.fields.remove("premise_1_rank");
    // Compacted numbering after skipping a premise is forbidden.
    let rank = row.fields.remove("premise_2_rank").unwrap();
    row.fields.insert("premise_1_rank".into(), rank);
    assert!(c.validate_rule_shape(&row).is_err());
    row.fields.remove("premise_1_rank");
    row.fields
        .insert("premise_2_rank".into(), Field::Integer(2));
    // These two ids could denote duplicate pi nodes; unequal ids still need Red.
    row.fields.insert("P".into(), Field::Integer(31));
    assert!(c.validate_rule_shape(&row).is_err());
    row.fields
        .insert("premise_1_rank".into(), Field::Integer(2));
    c.validate_rule_shape(&row).unwrap();
    row.fields.insert("A_prime".into(), Field::Integer(40));
    assert!(c.validate_rule_shape(&row).is_err());
    row.fields.remove("premise_3_rank");
    c.validate_rule_shape(&row).unwrap();
}

#[test]
fn import_info_contract_distinguishes_addresses_from_infos() {
    let c = catalog();
    let base = BTreeMap::from([
        ("u".into(), Field::Integer(1)),
        ("type".into(), Field::Digest([2; 8])),
    ]);
    for kind in [SlotKind::Axiom, SlotKind::Theorem, SlotKind::Opaque] {
        c.validate_import_fields(&kind, &base).unwrap();
        let mut extra_value = base.clone();
        extra_value.insert("value".into(), Field::Digest([3; 8]));
        assert!(c.validate_import_fields(&kind, &extra_value).is_err());
    }
    assert!(c
        .validate_import_fields(&SlotKind::Definition, &base)
        .is_err());
    let mut definition = base.clone();
    definition.insert("value".into(), Field::Digest([3; 8]));
    c.validate_import_fields(&SlotKind::Definition, &definition)
        .unwrap();
    for key in ["u", "type", "value"] {
        let mut missing = definition.clone();
        missing.remove(key);
        assert!(c
            .validate_import_fields(&SlotKind::Definition, &missing)
            .is_err());
        let mut wrong_type = definition.clone();
        wrong_type.insert(
            key.into(),
            if key == "u" {
                Field::Digest([0; 8])
            } else {
                Field::Integer(0)
            },
        );
        assert!(c
            .validate_import_fields(&SlotKind::Definition, &wrong_type)
            .is_err());
    }
}

#[test]
fn complete_inventory_is_consistent_and_every_field_shape_is_checked() {
    let c = catalog();
    // The main catalog; the nested public fragments are counted by their own families' tests.
    assert_eq!(c.rules.iter().filter(|s| s.family.is_none()).count(), 337);
    assert_eq!(c.imports.len(), 11);
    assert_eq!(
        c.rules
            .iter()
            .map(|s| &s.rule)
            .collect::<BTreeSet<_>>()
            .len(),
        c.rules.len()
    );
    for schema in &c.rules {
        assert!(!schema.conclusion.is_empty());
        let mut fields = BTreeMap::new();
        for (index, (name, kind)) in schema.fields.iter().enumerate() {
            assert!(!name.starts_with("premise_"));
            fields.insert(
                name.clone(),
                match kind {
                    FieldType::Digest => Field::Digest([0; 8]),
                    FieldType::Digests => Field::Digests(vec![[0; 8]]),
                    _ => Field::Integer(index as u64),
                },
            );
        }
        assert!(schema.ranked || schema.premises.is_empty());
        for (index, p) in schema.premises.iter().enumerate() {
            assert!(!p.fact.is_empty());
            if let Some([left, right]) = &p.optional_equal {
                let left_ty = schema.fields.get(left).unwrap();
                assert_eq!(Some(left_ty), schema.fields.get(right));
                assert_ne!(*left_ty, FieldType::Digest);
                assert_ne!(left, right);
            }
            if let Some(flag) = &p.present_if {
                assert!(
                    p.optional_equal.is_none(),
                    "{}: two premise guards",
                    schema.rule
                );
                assert_eq!(schema.fields.get(flag), Some(&FieldType::Natural));
                fields.insert(flag.clone(), Field::Integer(1));
            }
            fields.insert(format!("premise_{index}_rank"), Field::Integer(0));
        }
        let row = rule(&schema.rule, fields, schema.ranked.then_some(1));
        c.validate_rule_shape(&row).unwrap();
        for key in row.fields.keys() {
            let mut missing = row.clone();
            missing.fields.remove(key);
            assert!(
                c.validate_rule_shape(&missing).is_err(),
                "{} missing {key}",
                schema.rule
            );
            let mut wrong_type = row.clone();
            wrong_type.fields.insert(
                key.clone(),
                match row.fields[key] {
                    Field::Integer(_) => Field::Digest([0; 8]),
                    Field::Digest(_) | Field::Digests(_) => Field::Integer(0),
                },
            );
            assert!(
                c.validate_rule_shape(&wrong_type).is_err(),
                "{} wrong {key}",
                schema.rule
            );
        }
        let mut extra = row.clone();
        extra.fields.insert("typo".into(), Field::Integer(0));
        assert!(c.validate_rule_shape(&extra).is_err());
        let mut wrong_rank = row.clone();
        wrong_rank.rank = if schema.ranked { None } else { Some(1) };
        assert!(c.validate_rule_shape(&wrong_rank).is_err());
    }
    assert!(c
        .validate_rule_shape(&rule("unknown", BTreeMap::new(), None))
        .is_err());
}

macro_rules! nested_public_inventories {
    ($($family:literal),* $(,)?) => {
        [$(($family, include_str!(concat!("../../../docs/nested-public/", $family, ".md")))),*]
    };
}

/// The inventory fragment of each nested public family (`docs/nested-public/<family>.md`).
fn nested_public_inventories() -> [(&'static str, &'static str); 18] {
    let inventories = nested_public_inventories!(
        "shift",
        "apps",
        "occur",
        "tele",
        "level",
        "header",
        "view",
        "infer",
        "compare",
        "walk",
        "classes",
        "generator",
        "select",
        "apart",
        "recursor",
        "iota",
        "tables",
        "seal",
    );
    assert!(inventories
        .iter()
        .map(|(family, _)| family)
        .eq(vlean_cert::schema::NESTED_PUBLIC_FAMILIES));
    inventories
}

#[test]
fn rendered_inventory_cannot_drift_from_shared_schema() {
    let doc = include_str!("../../../docs/rules.md");
    let table = doc
        .split("### 14.1 Rule inventory")
        .nth(1)
        .unwrap()
        .split("### 14.2")
        .next()
        .unwrap();
    let fragments = nested_public_inventories();
    let lines: Vec<_> = std::iter::once(table)
        .chain(fragments.iter().map(|(_, text)| *text))
        .flat_map(str::lines)
        .filter(|l| l.starts_with("| `"))
        .collect();
    assert_eq!(lines.len(), catalog().rules.len());
    for (family, text) in fragments {
        for line in text.lines().filter(|l| l.starts_with("| `")) {
            let rule = line.split('`').nth(1).unwrap();
            assert_eq!(
                catalog().rule(rule).and_then(|schema| schema.family),
                Some(family),
                "{rule} is listed in docs/nested-public/{family}.md"
            );
        }
    }
    let code = |t| match t {
        FieldType::Expression => "E",
        FieldType::Level => "L",
        FieldType::ExpressionArray => "EA",
        FieldType::LevelArray => "LA",
        FieldType::Slot => "C",
        FieldType::AxiomSet => "AX",
        FieldType::Natural => "N",
        FieldType::Digest => "D",
        FieldType::Digests => "Ds",
    };
    for schema in &catalog().rules {
        let line = lines
            .iter()
            .find(|line| line.starts_with(&format!("| `{}` |", schema.rule)))
            .unwrap();
        let columns: Vec<_> = line.split('|').collect();
        let mut actual_fields = BTreeMap::new();
        for group in columns[2].trim().split(';') {
            let (ty, names) = group.trim().split_once(": ").unwrap();
            for name in names.trim_matches('`').split(", ") {
                actual_fields.insert(name, ty);
            }
        }
        let expected: BTreeMap<_, _> = schema
            .fields
            .iter()
            .map(|(name, ty)| (name.as_str(), code(*ty)))
            .collect();
        assert_eq!(actual_fields, expected, "{} fields", schema.rule);
        assert_eq!(
            columns[3].trim(),
            format!(
                "`{}`{}",
                schema.conclusion,
                if schema.ranked { " @r" } else { "" }
            )
        );
        let premises = schema
            .premises
            .iter()
            .enumerate()
            .map(|(index, p)| {
                let mut text = format!("{index}: `{}`", p.fact);
                if let Some([a, b]) = &p.optional_equal {
                    text += &format!(" ? (`{a}={b}`)");
                }
                if let Some(flag) = &p.present_if {
                    text += &format!(" if `{flag}`");
                    if let Some(otherwise) = &p.otherwise {
                        text += &format!(", otherwise `{otherwise}`");
                    }
                }
                text
            })
            .collect::<Vec<_>>()
            .join("; ");
        assert_eq!(
            columns[4].trim(),
            if premises.is_empty() {
                "—"
            } else {
                &premises
            }
        );
    }
}

#[test]
fn rendered_import_inventory_cannot_drift_from_shared_schema() {
    let doc = include_str!("../../../docs/rules.md");
    let table = doc.split("### 14.2 Import info fields").nth(1).unwrap();
    let rows: Vec<_> = table
        .lines()
        .filter(|line| line.starts_with("| ") && !line.starts_with("| Slot kind"))
        .collect();
    assert_eq!(rows.len(), catalog().imports.len());
    for schema in &catalog().imports {
        let kind = match schema.kind {
            SlotKind::Axiom => "axiom",
            SlotKind::Definition => "definition",
            SlotKind::Theorem => "theorem",
            SlotKind::Opaque => "opaque",
            SlotKind::Inductive => "inductive",
            SlotKind::Constructor => "constructor",
            SlotKind::Recursor => "recursor",
            SlotKind::Quot => "quot",
            SlotKind::QuotMk => "quot_mk",
            SlotKind::QuotLift => "quot_lift",
            SlotKind::QuotInd => "quot_ind",
        };
        let row = rows
            .iter()
            .find(|row| row.starts_with(&format!("| {kind} |")))
            .unwrap();
        let columns: Vec<_> = row.split('|').collect();
        let mut actual = BTreeMap::new();
        for (column, ty) in [(2, FieldType::Natural), (3, FieldType::Digest)] {
            for name in columns[column].trim().split(", ") {
                assert!(name.starts_with('`') && name.ends_with('`'));
                assert!(actual
                    .insert(name.trim_matches('`').to_string(), ty)
                    .is_none());
            }
        }
        assert_eq!(actual, schema.fields, "{kind} import fields");
    }
}

#[test]
fn v1_import_openings_enforce_block_member_shape() {
    for kind in [
        SlotKind::Inductive,
        SlotKind::Constructor,
        SlotKind::Recursor,
    ] {
        let fields = catalog()
            .import(&kind)
            .unwrap()
            .fields
            .iter()
            .map(|(k, t)| {
                (
                    k.clone(),
                    if *t == FieldType::Digest {
                        Field::Digest([0; 8])
                    } else {
                        Field::Integer(0)
                    },
                )
            })
            .collect();
        let mut import = vlean_cert::Import {
            slot: 0,
            address: [0; 8],
            info: [0; 8],
            axioms: [0; 8],
            info_fields: fields,
            recursor_rules: vec![],
            bind_type: true,
            bind_value: false,
        };
        catalog().validate_import_shape(&kind, &import).unwrap();
        import.bind_value = true;
        assert!(catalog().validate_import_shape(&kind, &import).is_err());
        import.bind_value = false;
        import.recursor_rules.push([1; 8]);
        assert!(catalog().validate_import_shape(&kind, &import).is_err());
        if kind == SlotKind::Recursor {
            import
                .info_fields
                .insert("num_rules".into(), Field::Integer(1));
            catalog().validate_import_shape(&kind, &import).unwrap();
            import.info_fields.insert("k".into(), Field::Integer(2));
            assert!(catalog().validate_import_shape(&kind, &import).is_err());
        }
        if kind == SlotKind::Inductive {
            import.recursor_rules.clear();
            import
                .info_fields
                .insert("is_rec".into(), Field::Integer(2));
            assert!(catalog().validate_import_shape(&kind, &import).is_err());
        }
    }
}

#[test]
fn judgment_boundary_catalog_matches_typed_endpoints() {
    use vlean_cert::JudgmentKind::*;
    let schemas = &catalog().judgments;
    assert_eq!(schemas.len(), 5);
    for (s, kind) in schemas.iter().zip([Check, Infer, Red, DefEq, LvlLeq]) {
        assert_eq!(s.kind, kind);
        assert_eq!(s.code, kind as u64);
        assert_eq!(s.offsets, kind == LvlLeq);
        assert_eq!(
            s.operand,
            if s.offsets {
                FieldType::Level
            } else {
                FieldType::Expression
            }
        );
    }
}

#[test]
fn iota_firing_selects_a_fact_at_the_same_required_rank_on_both_routes() {
    for (name, index) in [
        ("red-iota", 4),
        ("red-iota-succ", 5),
        ("red-iota-string", 6),
        ("red-iota-eta", 6),
    ] {
        let schema = catalog().rule(name).unwrap();
        let premise = &schema.premises[index];
        let mut fields = schema
            .fields
            .keys()
            .map(|k| (k.clone(), Field::Integer(0)))
            .collect::<BTreeMap<_, _>>();
        for flag in [0, 1] {
            fields.insert("certificate".into(), Field::Integer(flag));
            for (i, p) in schema.premises.iter().enumerate() {
                if p.selected_fact(&fields).unwrap().is_some() {
                    fields.insert(format!("premise_{i}_rank"), Field::Integer(0));
                }
            }
            let fact = premise.selected_fact(&fields).unwrap().unwrap();
            assert!(
                fact.starts_with(if flag == 0 {
                    "FormerPositive("
                } else {
                    "IotaCertificate("
                }),
                "{name} {flag}: {fact}"
            );
            let mut r = rule(name, fields.clone(), Some(1));
            catalog().validate_rule_shape(&r).unwrap();
            r.fields.remove(&format!("premise_{index}_rank"));
            assert!(catalog().validate_rule_shape(&r).is_err(), "{name} {flag}");
        }
        fields.insert("certificate".into(), Field::Integer(2));
        let error = catalog()
            .validate_rule_shape(&rule(name, fields, Some(1)))
            .unwrap_err();
        assert_eq!(error.0, "invalid schema flag field certificate", "{name}");
    }
}
