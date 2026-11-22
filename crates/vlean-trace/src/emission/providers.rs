use super::identity::{Identities, Inputs, Sort};
use super::*;
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;
use vlean_cert::schema::FieldType;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Fact(&'static str, Vec<u64>);

/// Resolve each field into the caller's identifier space. Tests also use
/// this projection with the certificate's already materialized identifiers.
pub(crate) fn conclusion(
    row: &RuleInstance,
    mut id: impl FnMut(&str, Sort, u64) -> R<u64>,
) -> R<Option<Fact>> {
    let Some((bus, fields)) = super::projection_key::projection(&row.rule) else {
        return Ok(None);
    };
    let schema = vlean_cert::schema::catalog().rule(&row.rule).unwrap();
    let mut args = Vec::with_capacity(fields.len());
    let original_visit = bus == "NestedVisit" && row.fields["original"] == Field::Integer(1);
    for &field in fields {
        if original_visit && matches!(field, "local_sources" | "recipe") {
            args.push(0);
            continue;
        }
        match row.fields.get(field) {
            Some(Field::Integer(n)) => {
                let sort = match schema.fields[field] {
                    FieldType::Expression => Some(Sort::Expr),
                    FieldType::Level => Some(Sort::Level),
                    FieldType::ExpressionArray => Some(Sort::ExprArray),
                    FieldType::LevelArray => Some(Sort::LevelArray),
                    _ => None,
                };
                args.push(match sort {
                    Some(sort) => id(field, sort, *n)?,
                    None => *n,
                });
            }
            Some(Field::Digest(d)) => args.extend(d.iter().copied().map(u64::from)),
            Some(Field::Digests(ds)) => args.extend(ds.iter().flatten().copied().map(u64::from)),
            None => {
                let value = |term: &str| match row.fields.get(term) {
                    Some(Field::Integer(n)) => *n,
                    _ => term.parse().expect("integer in fact projection"),
                };
                let n = match field.split_once('+') {
                    Some((a, b)) => value(a)
                        .checked_add(value(b))
                        .ok_or_else(|| KernelError::operational("fact index overflow".into()))?,
                    None => value(field),
                };
                args.push(n);
            }
        }
    }
    Ok(Some(Fact(bus, args)))
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Providers {
    ids: Identities,
    typed: indexmap::IndexSet<(&'static str, u64), FxBuildHasher>,
    facts: IndexMap<Fact, u64, FxBuildHasher>,
}

impl Providers {
    pub(super) fn mark(&self) -> ([usize; 3], usize, usize) {
        (self.ids.mark(), self.facts.len(), self.typed.len())
    }
    pub(super) fn rollback(&mut self, mark: ([usize; 3], usize, usize)) {
        self.ids.rollback(mark.0);
        self.facts.truncate(mark.1);
        self.typed.truncate(mark.2);
    }
    pub(super) fn fact(&mut self, event: &RecordedRule, data: &Inputs<'_>) -> R<Option<Fact>> {
        conclusion(&event.instance, |name, sort, raw| {
            self.ids.id(sort, raw, event.field_scope(name)?, data)
        })
    }

    pub(super) fn rank(&self, fact: &Fact) -> Option<u64> {
        self.facts.get(fact).copied()
    }

    pub(super) fn insert(&mut self, fact: Fact, rank: u64) {
        if matches!(fact.0, "Check" | "Infer") {
            self.typed.insert((fact.0, fact.1[0]));
        }
        self.facts.insert(fact, rank);
    }
}

impl Recording {
    fn expression_id(&mut self, tc: &TypeChecker<'_>, e: E) -> R<u64> {
        self.providers.ids.id(
            Sort::Expr,
            e.into(),
            &self.scope,
            &Inputs {
                store: &tc.env.store,
                locals: &self.free_variables,
                openings: &self.opening_witnesses,
                expressions: &self.expression_arrays,
                levels: &self.level_arrays,
            },
        )
    }

    pub(super) fn prior_equality(&mut self, tc: &TypeChecker<'_>, a: E, b: E) -> R<Option<u64>> {
        if !self.certificate {
            return Ok(None);
        }
        let fact = Fact(
            "DefEq",
            vec![self.expression_id(tc, a)?, self.expression_id(tc, b)?],
        );
        let provider = self.providers.facts.get(&fact).copied();
        if provider.is_some() {
            self.fvb(tc, a)?;
            self.fvb(tc, b)?;
            Self::operation_scope(tc, &[a, b], &[], Some(&self.scope))?;
        }
        Ok(provider)
    }

    pub(super) fn prior_typing(
        &mut self,
        tc: &mut TypeChecker<'_>,
        e: E,
        infer_only: bool,
    ) -> R<Option<(E, u64)>> {
        if !self.certificate
            || !matches!(
                tc.env.store.node(e),
                ExprNode::App(..)
                    | ExprNode::Lam(..)
                    | ExprNode::Pi(..)
                    | ExprNode::Let(..)
                    | ExprNode::Proj(..)
            )
        {
            return Ok(None);
        }
        let bus = if infer_only { "Infer" } else { "Check" };
        let subject = self.expression_id(tc, e)?;
        if !self.providers.typed.contains(&(bus, subject)) {
            return Ok(None);
        }
        // A temporary family environment or reduction option can change the raw
        // answer. Ask the deciding port for its answer in this operation's context.
        let Ok(ty) = tc.oracle(|tc| tc.infer_type_core(e, infer_only)) else {
            return Ok(None);
        };
        let result = self.expression_id(tc, ty)?;
        let provider = self
            .providers
            .facts
            .get(&Fact(bus, vec![subject, result]))
            .copied();
        if provider.is_some() {
            self.fvb(tc, ty)?;
            Self::operation_scope(tc, &[e, ty], &[], Some(&self.scope))?;
        }
        Ok(provider.map(|rank| (ty, rank)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::{emit_selected, Boundary};
    use std::{collections::HashSet, io::Cursor};
    use vlean_cert::Certificate;

    fn emit(source: &str, names: &[&str]) -> Certificate {
        let mut imported = vlean_import::Import::new();
        imported.read(Cursor::new(source)).unwrap();
        let (env, units) = crate::env::load(Cursor::new(source)).unwrap();
        let boundary = Boundary::from_export(&env, &units, &mut imported).unwrap();
        let names = names
            .iter()
            .map(|name| (*name).to_owned())
            .collect::<Vec<_>>();
        emit_selected(env, units, boundary, &names).unwrap()
    }

    #[test]
    fn diagnostic_counts_match_a_replayed_string_iota_certificate() {
        use crate::env::Declaration;
        let source = include_str!("../../../../tests/lean/Step6String.ndjson");
        let target = "stringIota";
        let certificate = emit(source, &[target]);
        vlean_refcheck::check(&certificate).unwrap();
        let mut expected = std::collections::BTreeMap::new();
        for row in certificate.rules {
            *expected.entry(row.rule).or_insert(0) += 1;
        }
        assert!(expected.contains_key("red-iota-string"));
        assert!(expected.contains_key("digest"));

        let (mut env, units) = crate::env::load(Cursor::new(source)).unwrap();
        let mut imported = vlean_import::Import::new();
        imported.read(Cursor::new(source)).unwrap();
        let boundary = Boundary::from_export(&env, &units, &mut imported).unwrap();
        for unit in units {
            match unit {
                Declaration::Simple(c) if env.name_string(c.name) == target => {
                    let counts = crate::certificate::count_simple(env, &boundary, c).unwrap();
                    assert_eq!(counts.rule_counts, expected);
                    return;
                }
                Declaration::Simple(c) => env.add(c),
                Declaration::Inductive { types, ctors, recs } => {
                    for c in types.into_iter().chain(ctors).chain(recs) {
                        env.add(c);
                    }
                }
            }
        }
        panic!("missing stringIota fixture");
    }

    fn assert_unique(cert: &Certificate) {
        let mut facts = HashSet::new();
        for row in &cert.rules {
            if let Some(fact) = conclusion(row, |_, _, id| Ok(id)).unwrap() {
                assert!(facts.insert(fact), "repeated conclusion on {}", row.rule);
            }
        }
        vlean_refcheck::check(cert).unwrap();
    }

    #[test]
    fn materialized_conclusions_are_unique_in_units_and_batches() {
        let phase = include_str!("../../../../tests/lean/PhaseA.ndjson");
        let inductive = include_str!("../../../../tests/lean/InductiveAdmission.ndjson");
        for names in [
            &["polyId"][..],
            &["throughDelta"],
            &["throughLet"],
            &["throughDelta", "throughLet"],
        ] {
            assert_unique(&emit(phase, names));
        }
        assert_unique(&emit(
            inductive,
            &[
                "Empty",
                "Empty.rec",
                "PEmpty",
                "PEmpty.rec",
                "False",
                "False.rec",
                "eliminateEmpty",
            ],
        ));
        let nested = emit(
            include_str!("../../../../tests/lean/NestedAdmission.ndjson"),
            &["Rose", "Repeated", "SiteRose"],
        );
        assert!(nested
            .rules
            .iter()
            .any(|row| row.rule == "nested-visit-step"));
        assert_unique(&nested);
    }

    #[test]
    fn renamed_parameters_share_a_ranked_provider_across_admissions() {
        let source = r#"{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"il":1,"param":2}
{"ie":0,"sort":1}
{"axiom":{"isUnsafe":false,"levelParams":[2],"name":1,"type":0}}
{"in":3,"str":{"pre":0,"str":"B"}}
{"in":4,"str":{"pre":0,"str":"v"}}
{"il":2,"param":4}
{"ie":1,"sort":2}
{"axiom":{"isUnsafe":false,"levelParams":[4],"name":3,"type":1}}"#;
        let mut cert = emit(source, &["A", "B"]);
        assert_unique(&cert);
        assert_eq!(
            cert.rules.iter().filter(|r| r.rule == "check-sort").count(),
            1
        );
        let admissions: Vec<_> = cert
            .rules
            .iter()
            .filter(|r| r.rule == "adm-axiom")
            .collect();
        assert_eq!(admissions.len(), 2);
        assert_eq!(
            admissions[0].fields["premise_0_rank"],
            admissions[1].fields["premise_0_rank"]
        );
        assert_ne!(admissions[0].rank, admissions[1].rank);
        let last = cert
            .rules
            .iter_mut()
            .rfind(|r| r.rule == "adm-axiom")
            .unwrap();
        last.fields
            .insert("premise_0_rank".into(), Field::Integer(last.rank.unwrap()));
        let error = vlean_refcheck::check(&cert).unwrap_err().to_string();
        assert!(
            error.contains("premise rank must be strictly smaller"),
            "{error}"
        );
    }

    #[test]
    fn changed_family_interface_misses_the_prior_check() {
        use crate::env::{ConstInfo, ConstKind};

        let (mut env, _) = crate::env::load(Cursor::new("")).unwrap();
        let prop = env.store.sort(0);
        let one = env.store.levels.one();
        let two = env.store.levels.succ(one);
        let type_one = env.store.sort(one);
        let type_two = env.store.sort(two);
        let axiom = |name, ty| ConstInfo {
            name,
            ty,
            lparams: vec![],
            kind: ConstKind::Axiom,
        };
        let family = env.store.cnst(1, &[]);
        let subject = env.store.app(family, prop);
        let interface = env.store.pi(type_one, type_one);
        env.add(axiom(1, interface));
        let opts = crate::tc::Options {
            unfold_theorems: false,
        };
        let mut r = Recording::for_certificate();
        r.admit_declaration(&mut env, axiom(2, subject), 2, opts)
            .unwrap();
        let mut tc = TypeChecker::new(&mut env, opts);
        let first = r.prior_typing(&mut tc, subject, false).unwrap().unwrap();
        assert_eq!(first.0, type_one);

        // A new checker sees the replacement interface of the temporary family.
        let interface = env.store.pi(type_one, type_two);
        env.add(axiom(1, interface));
        let mut tc = TypeChecker::new(&mut env, opts);
        assert_eq!(tc.infer_type_core(subject, false).unwrap(), type_two);
        assert_eq!(r.prior_typing(&mut tc, subject, false).unwrap(), None);
        let start = r.rules.len();
        r.admit_declaration(&mut env, axiom(3, subject), 3, opts)
            .unwrap();
        let row = r.rules[start..]
            .iter()
            .find(|r| r.instance.rule == "check-app")
            .unwrap();
        assert_eq!(row.instance.fields["e"], Field::Integer(subject.into()));
        assert_eq!(row.instance.fields["R"], Field::Integer(type_two.into()));
        assert_eq!(
            r.rules.last().unwrap().instance.fields["premise_0_rank"],
            Field::Integer(row.instance.rank.unwrap())
        );
    }

    #[test]
    fn equality_shortcut_reuses_a_provider_in_a_renamed_scope() {
        // Sort u has type Sort (succ u), definitionally equal to Sort (max (succ u) u).
        let source = r#"{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"u"}}
{"il":1,"param":2}
{"il":2,"succ":1}
{"il":3,"max":[2,1]}
{"ie":0,"sort":1}
{"ie":1,"sort":3}
{"def":{"all":[1],"hints":{"regular":1},"levelParams":[2],"name":1,"safety":"safe","type":1,"value":0}}
{"in":3,"str":{"pre":0,"str":"B"}}
{"in":4,"str":{"pre":0,"str":"v"}}
{"il":4,"param":4}
{"il":5,"succ":4}
{"il":6,"max":[5,4]}
{"ie":2,"sort":4}
{"ie":3,"sort":6}
{"def":{"all":[3],"hints":{"regular":1},"levelParams":[4],"name":3,"safety":"safe","type":3,"value":2}}"#;
        let (mut env, units) = crate::env::load(Cursor::new(source)).unwrap();
        let [crate::env::Declaration::Simple(a), crate::env::Declaration::Simple(b)] = &units[..]
        else {
            panic!("expected two definitions")
        };
        let opts = crate::tc::Options {
            unfold_theorems: false,
        };
        let mut r = Recording::for_certificate();
        r.admit_declaration(&mut env, a.clone(), 1, opts).unwrap();
        let rank = r.rules.last().unwrap().instance.fields["premise_3_rank"].clone();
        r.set_scope(b.lparams.clone());
        let mut tc = TypeChecker::new(&mut env, opts);
        let actual = tc.infer_type_core(b.value().unwrap(), true).unwrap();
        let prior = r.prior_equality(&tc, actual, b.ty).unwrap().unwrap();
        assert_eq!(Field::Integer(prior), rank);

        let cert = emit(source, &["A", "B"]);
        assert_unique(&cert);
        let admissions: Vec<_> = cert.rules.iter().filter(|r| r.rule == "adm-def").collect();
        assert_eq!(admissions.len(), 2);
        for admission in admissions {
            assert_eq!(admission.fields["premise_3_rank"], rank);
        }
    }

    #[test]
    fn committed_child_provider_is_removed_with_its_parent() {
        let (mut env, _) = crate::env::load(Cursor::new("")).unwrap();
        let e = env.store.sort(0);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        let parent = r.checkpoint();
        // infer commits its own child transaction.
        let inferred = r.infer(&mut tc, e, false).unwrap();
        let original = r.rules.clone();
        r.set_row_limit(Some(original.len()));
        assert_eq!(r.infer(&mut tc, e, false).unwrap(), inferred);
        assert_eq!(r.rules, original);
        assert!(!r.row_limit_hit());
        assert!(r.infer(&mut tc, e, true).is_err());
        assert!(r.row_limit_hit());
        r.rollback(parent);
        assert!(r.rules.is_empty());
        r.set_row_limit(None);
        assert_eq!(r.infer(&mut tc, e, false).unwrap(), inferred);
        assert_eq!(r.rules, original);
        r.infer(&mut tc, e, true).unwrap();
        assert_eq!(r.rules.len(), original.len() + 1);
    }

    #[test]
    fn source_and_target_translate_parameters_independently() {
        let (mut env, _) = crate::env::load(Cursor::new("")).unwrap();
        let u = env.store.levels.mk(LevelNode::Param(17));
        let v = env.store.levels.mk(LevelNode::Param(19));
        let mut ids = Identities::default();
        let data = Inputs {
            store: &env.store,
            locals: &Default::default(),
            openings: &Default::default(),
            expressions: &[None],
            levels: &[None],
        };
        let row = RecordedRule {
            instance: RuleInstance {
                rule: "linstl-succ".into(),
                fields: Default::default(),
                rank: None,
            },
            scope: vec![17, 19],
            source_scope: Some(vec![19, 17]),
        };
        let mut translate = |field, level: L| {
            ids.id(
                Sort::Level,
                level.into(),
                row.field_scope(field).unwrap(),
                &data,
            )
            .unwrap()
        };
        assert_ne!(translate("l", u), translate("l_prime", u));
        assert_eq!(translate("l", v), translate("l_prime", u));
        assert_eq!(translate("l", 0), translate("l_prime", 0));
    }

    #[test]
    fn invalid_intervening_declaration_leaves_the_batch_usable() {
        use crate::env::Declaration;

        // Empty.rec claims the type Sort 1. Empty admission records LevelParams([], 1)
        // before the kernel compares the exported recursor with the generated one.
        let source = include_str!("../../../../tests/lean/InductiveAdmission.ndjson")
            .replace(r#""rules":[],"type":128}"#, r#""rules":[],"type":0}"#);
        let mut imported = vlean_import::Import::new();
        imported.read(Cursor::new(&source)).unwrap();
        let (mut env, units) = crate::env::load(Cursor::new(&source)).unwrap();
        let mut boundary = Boundary::from_export(&env, &units, &mut imported).unwrap();
        let unit = |name| {
            units
                .iter()
                .find(|d| {
                    let head = match d {
                        Declaration::Simple(c) => c,
                        Declaration::Inductive { types, .. } => &types[0],
                    };
                    env.name_string(head.name) == name
                })
                .unwrap()
        };
        let (first, invalid, following) = (unit("LeftDependency"), unit("Empty"), unit("False"));
        let provider_count = |cert: &Certificate| {
            cert.rules
                .iter()
                .filter(|r| r.rule == "lparams-nil" && r.fields["start"] == Field::Integer(1))
                .count()
        };
        // One new row fits. The next push hits the cap before the native rejection,
        // so this fixture also detects admission moving its native check ahead of recording.
        let (error, hit_cap) = crate::certificate::emit_unit(&mut env, &mut boundary, invalid, 1)
            .expect_err("the invalid block must reach a second row");
        assert!(hit_cap, "{error}");

        let mut batch = crate::certificate::Batch::new(boundary);
        batch.admit_unit(&mut env, first).unwrap();
        let before = batch.materialize(&env).unwrap();
        assert_eq!(provider_count(&before), 0);
        let error = batch.admit_unit(&mut env, invalid).unwrap_err();
        assert!(
            error.0.contains("exported member 'Empty.rec' differs"),
            "{error}"
        );
        assert_eq!(batch.materialize(&env).unwrap(), before);
        batch.admit_unit(&mut env, following).unwrap();
        let cert = batch.materialize(&env).unwrap();
        assert_eq!(provider_count(&cert), 1);
        assert_unique(&cert);
    }

    #[test]
    fn block_type_providers_include_the_member_specifications() {
        let (env, _) = crate::env::load(Cursor::new("")).unwrap();
        let data = Inputs {
            store: &env.store,
            locals: &Default::default(),
            openings: &Default::default(),
            expressions: &[None],
            levels: &[None],
        };
        let mut event = RecordedRule {
            instance: RuleInstance {
                rule: "block-type".into(),
                rank: None,
                fields: [("c", 1), ("u", 0), ("params", 0), ("count", 1), ("i", 0)]
                    .into_iter()
                    .map(|(k, v)| (k.to_owned(), Field::Integer(v)))
                    .collect(),
            },
            scope: vec![],
            source_scope: None,
        };
        let mut providers = Providers::default();
        for limb in [1, 2] {
            event
                .instance
                .fields
                .insert("specs".into(), Field::Digests(vec![[limb; 8]]));
            let fact = providers.fact(&event, &data).unwrap().unwrap();
            assert_eq!(providers.rank(&fact), None);
            providers.insert(fact, 0);
        }
        let fact = providers.fact(&event, &data).unwrap().unwrap();
        assert_eq!(providers.rank(&fact), Some(0));
    }

    #[test]
    fn positional_local_identity_preserves_ambient_variables_and_carried_types() {
        let (mut env, _) = crate::env::load(Cursor::new("")).unwrap();
        let u = env.store.levels.mk(LevelNode::Param(17));
        let ty = env.store.sort(u);
        let a = env.store.mk_fvar(ty, None);
        let b = env.store.mk_fvar(ty, None);
        let tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        r.set_scope(vec![17, 19]);
        r.register_fvar(&tc, a, 0).unwrap();
        r.register_fvar(&tc, b, 0).unwrap();
        let first = r.expression_id(&tc, a).unwrap();
        assert_ne!(r.expression_id(&tc, b).unwrap(), first);
        r.set_scope(vec![19, 17]);
        assert_ne!(r.expression_id(&tc, a).unwrap(), first);
        r.set_scope(vec![17]);
        assert_eq!(r.expression_id(&tc, a).unwrap(), first);
    }

    #[test]
    fn a_refused_push_at_depth_zero_never_installs_a_provider() {
        let (mut env, _) = crate::env::load(Cursor::new("")).unwrap();
        let tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        r.set_row_limit(Some(0));
        let fields = &[("xs", 0), ("d", 0)];
        assert!(r
            .provide_structural(&tc, "locals-after-nil", fields)
            .is_err());
        assert!(r.providers.facts.is_empty());
        r.set_row_limit(None);
        r.provide_structural(&tc, "locals-after-nil", fields)
            .unwrap();
        assert_eq!(r.rules.len(), 1);
    }

    #[test]
    fn a_private_witness_for_the_same_raw_domain_preserves_optional_premise_guards() {
        let (mut env, _) = crate::env::load(Cursor::new("")).unwrap();
        let ty = env.store.sort(0);
        let mut tc = TypeChecker::new(
            &mut env,
            crate::tc::Options {
                unfold_theorems: false,
            },
        );
        let mut r = Recording::for_certificate();
        r.set_scope(vec![17]);
        let (a, _) = r.proof_binder(&mut tc, ty, &[ty]).unwrap();
        r.set_scope(vec![19]);
        let (b, _) = r.proof_binder(&mut tc, ty, &[ty]).unwrap();
        assert_eq!(a, b);
        let mut premises = Vec::new();
        r.optional_eq(&mut tc, a, b, 0, &mut premises).unwrap();
        r.optional_red(a, b, None, 1, &mut premises).unwrap();
        assert!(premises.is_empty());
    }

    #[test]
    fn every_catalogue_rule_has_a_provider_policy() {
        for schema in &vlean_cert::schema::catalog().rules {
            let name = schema.rule.as_str();
            let published = matches!(
                name,
                "digest"
                    | "ldigest"
                    | "ladigest"
                    | "adm-axiom"
                    | "adm-def"
                    | "adm-thm"
                    | "adm-opaque"
                    | "adm-empty"
                    | "adm-direct"
                    | "adm-direct-prop"
                    | "ctor-parent"
                    | "nested-map-seal"
                    | "nested-spec-nil"
                    | "nested-spec-ctor-nil"
                    | "nested-spec-ctor-step"
                    | "nested-spec-member"
                    | "nested-spec-root"
                    | "adm-nested-block"
                    | "nested-publish-type"
                    | "nested-publish-aux"
                    | "nested-publish-ctor"
                    | "nested-publish-rule"
                    | "admission-span"
                    | "adm-family-type"
                    | "adm-family"
                    | "family-ctor"
                    | "adm-family-block"
                    | "adm-quot-type"
                    | "adm-quot-mk"
                    | "adm-quot-lift"
                    | "adm-quot-ind"
            );
            assert_eq!(
                super::super::projection_key::projection(name).is_none(),
                published,
                "{name}"
            );
        }
    }
}
