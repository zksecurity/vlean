use vlean_trace::{
    check_all,
    env::{load, ConstInfo, ConstKind, Declaration, Env},
    inductive::{add_inductive, Outcome},
    tc::Options,
};

const FIXTURE: &[u8] = include_bytes!("../../../tests/lean/InductiveAdmission.ndjson");
const NESTED_FIXTURE: &[u8] = include_bytes!("../../../tests/lean/NestedAdmission.ndjson");
const OPTS: Options = Options {
    unfold_theorems: false,
};

type Members = (Vec<ConstInfo>, Vec<ConstInfo>, Vec<ConstInfo>);

fn block(env: &Env, name: &str, decls: Vec<Declaration>) -> Members {
    decls
        .into_iter()
        .find_map(|decl| match decl {
            Declaration::Inductive { types, ctors, recs }
                if types.iter().any(|c| env.name_string(c.name) == name) =>
            {
                Some((types, ctors, recs))
            }
            _ => None,
        })
        .unwrap()
}

#[test]
fn checks_real_recursive_indexed_structure_and_mutual_blocks() {
    let (mut env, mut decls) = load(FIXTURE).unwrap();
    let mut expected = 0;
    for decl in &mut decls {
        if let Declaration::Inductive { recs, .. } = decl {
            expected += 1;
            recs.reverse();
        }
    }
    let report = check_all(&mut env, decls, OPTS);
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    assert_eq!(report.checked_blocks, expected);
    assert_eq!(report.unchecked_blocks, 0);
}

#[test]
fn checks_nested_blocks_through_indexed_and_mutual_containers() {
    let (mut env, mut decls) = load(NESTED_FIXTURE).unwrap();
    for decl in &mut decls {
        if let Declaration::Inductive { recs, .. } = decl {
            recs.reverse();
        }
    }
    let names = env.names.len();
    let store = env.store.checkpoint();
    let report = check_all(&mut env, decls, OPTS);
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    assert_eq!(report.checked_blocks, 17);
    assert_eq!(env.names.len(), names);
    assert_eq!(env.store.checkpoint(), store);
}

#[test]
fn rejects_forged_nested_counts_and_auxiliary_rules() {
    fn reject(mutate: impl FnOnce(&mut Members), expected: &str) {
        let (mut env, decls) = load(NESTED_FIXTURE).unwrap();
        let mut previous = Vec::new();
        for decl in &decls {
            if matches!(decl, Declaration::Inductive { types, .. }
                if env.name_string(types[0].name) == "Rose")
            {
                break;
            }
            previous.push(decl.clone());
        }
        assert!(check_all(&mut env, previous, OPTS).failed.is_empty());
        let mut original = block(&env, "Rose", decls);
        original.2.sort_by_key(|c| env.name_string(c.name));
        assert_eq!(env.name_string(original.2[1].name), "Rose.rec_1");
        let mut altered = original.clone();
        mutate(&mut altered);
        let before = env.consts.clone();
        let store = env.store.checkpoint();
        let names = env.names.len();
        let (types, ctors, recs) = altered;
        let Err(error) = add_inductive(&mut env, OPTS, types, ctors, recs) else {
            panic!("malformed nested block was admitted");
        };
        assert!(error.0.contains(expected), "unexpected error: {}", error.0);
        assert_eq!(env.consts, before);
        assert_eq!(env.names.len(), names);
        assert_eq!(env.store.checkpoint(), store);
        let (types, ctors, recs) = original;
        assert!(matches!(
            add_inductive(&mut env, OPTS, types, ctors, recs),
            Ok(Outcome::NestedChecked)
        ));
        assert_eq!(env.names.len(), names);
        assert_eq!(env.store.checkpoint(), store);
    }

    reject(
        |(types, _, _)| {
            let ConstKind::Induct { num_nested, .. } = &mut types[0].kind else {
                unreachable!()
            };
            *num_nested = 0;
        },
        "nested type count",
    );
    reject(
        |(_, _, recs)| {
            recs.pop();
        },
        "number of recursors",
    );
    reject(
        |(_, _, recs)| {
            let ConstKind::Rec { rules, .. } = &mut recs[1].kind else {
                unreachable!()
            };
            let replacement = rules[0].ctor;
            rules[1].ctor = replacement;
        },
        "differs from the generated one",
    );
    reject(
        |(_, _, recs)| {
            let ConstKind::Rec { rules, .. } = &mut recs[1].kind else {
                unreachable!()
            };
            rules[1].rhs = rules[0].rhs;
        },
        "differs from the generated one",
    );
}

fn reject_nat(mutate: impl FnOnce(&mut Env, &mut Members), expected: &str) {
    let (mut env, decls) = load(FIXTURE).unwrap();
    let original = block(&env, "Nat", decls);
    let mut changed = original.clone();
    mutate(&mut env, &mut changed);
    let len = env.store.len();
    let before = env.consts.clone();
    let (types, ctors, recs) = changed;
    let Err(error) = add_inductive(&mut env, OPTS, types, ctors, recs) else {
        panic!("malformed block was admitted");
    };
    assert!(error.0.contains(expected), "unexpected error: {}", error.0);
    assert_eq!(env.consts, before);
    assert_eq!(env.store.len(), len);
    let (types, ctors, recs) = original;
    assert!(matches!(
        add_inductive(&mut env, OPTS, types, ctors, recs),
        Ok(Outcome::Checked)
    ));
}

#[test]
fn rejects_invalid_constructor_fields_and_allows_retry() {
    reject_nat(
        |env, (types, ctors, _)| {
            let nat = env.store.cnst(types[0].name, &[]);
            let negative = env.store.pi(nat, nat);
            ctors[1].ty = env.store.pi(negative, nat);
        },
        "non positive occurrence",
    );
    reject_nat(
        |env, (types, ctors, _)| {
            let nat = env.store.cnst(types[0].name, &[]);
            let one = env.store.levels.one();
            let larger = env.store.sort(one);
            let recursive = env.store.pi(nat, nat);
            ctors[1].ty = env.store.pi(larger, recursive);
        },
        "universe level too big",
    );
    reject_nat(
        |env, (types, ctors, _)| {
            let nat = env.store.cnst(types[0].name, &[]);
            ctors[0].ty = env.store.mk_fvar(nat, None);
        },
        "free or loose variables",
    );
}

#[test]
fn rejects_inconsistent_member_metadata_and_recursion_rules() {
    reject_nat(|_, (_, ctors, _)| ctors.clear(), "missing constructor");
    reject_nat(
        |_, (_, ctors, recs)| recs[0].name = ctors[0].name,
        "already declared",
    );
    reject_nat(
        |_, (_, _, recs)| {
            let ConstKind::Rec { rules, .. } = &mut recs[0].kind else {
                unreachable!()
            };
            rules.swap(0, 1);
        },
        "differs from the generated one",
    );
    reject_nat(
        |_, (_, _, recs)| {
            let ConstKind::Rec { all, .. } = &mut recs[0].kind else {
                unreachable!()
            };
            all.clear();
        },
        "differs from the generated one",
    );
}

#[test]
fn a_recursor_name_collision_preserves_the_previous_declaration() {
    let (mut env, decls) = load(FIXTURE).unwrap();
    let (types, ctors, recs) = block(&env, "Nat", decls);
    let old = ConstInfo {
        kind: ConstKind::Axiom,
        ..recs[0].clone()
    };
    env.add(old.clone());
    let len = env.store.len();
    assert!(add_inductive(&mut env, OPTS, types, ctors, recs).is_err());
    assert_eq!(env.get(old.name), Some(&old));
    assert_eq!(env.consts.len(), 1);
    assert_eq!(env.store.len(), len);
}

#[test]
fn records_syntactic_occurrence_by_member_name_and_rolls_back_on_failure() {
    use vlean_trace::{emission::Recording, tc::TypeChecker};

    let (mut env, decls) = load(FIXTURE).unwrap();
    let (types, _, _) = block(&env, "Nat", decls);
    let name = types[0].name;
    let member = env.store.cnst(name, &[]);
    let one = env.store.levels.one();
    let different_levels = env.store.cnst(name, &[one]);
    let unrelated = env.store.cnst(name + 1, &[]);
    let var = env.store.mk_fvar(member, None);
    let sort = env.store.sort(one);
    let pi = env.store.pi(unrelated, different_levels);
    let mut r = Recording::new();
    let tc = TypeChecker::new(&mut env, OPTS);
    assert!(r.occurs(&tc, pi, &[member]).unwrap());
    assert!(!r.occurs(&tc, unrelated, &[member]).unwrap());
    assert!(!r.occurs(&tc, var, &[member]).unwrap());
    let len = r.rules().len();
    assert!(r.occurs(&tc, pi, &[member]).unwrap());
    assert_eq!(r.rules().len(), len);
    let before = r.clone();
    assert!(r.occurs(&tc, pi, &[sort]).is_err());
    assert_eq!(r, before);
}

#[test]
fn opens_dependent_telescope_with_fresh_and_shared_locals() {
    use vlean_trace::{emission::Recording, tc::TypeChecker};

    let (mut env, _) = load(FIXTURE).unwrap();
    let prop = env.store.sort(0);
    let outer = env.store.bvar(1);
    let inner = env.store.bvar(0);
    let arrow = env.store.pi(inner, outer);
    let ty = env.store.pi(prop, arrow);
    let mut tc = TypeChecker::new(&mut env, OPTS);
    let mut recording = Recording::new();
    let (xs, result, rank) = recording
        .open_pi_telescope(&mut tc, ty, &[None, None])
        .unwrap();
    let [a, x] = xs.as_slice() else {
        panic!("expected two locals")
    };
    assert_eq!(result, *a);
    assert_eq!(recording.free_variables()[a].level, 0);
    assert_eq!(recording.free_variables()[x].level, 1);
    assert_eq!(recording.free_variables()[x].ty, *a);
    assert_eq!(recording.rules().last().unwrap().instance.rank, Some(rank));
    assert_eq!(
        recording
            .close_telescope(&mut tc, result, &xs, true)
            .unwrap(),
        ty
    );
    let lambda = recording.close_telescope(&mut tc, *x, &xs, false).unwrap();
    let applied = recording.apps(&mut tc, lambda, &xs).unwrap();
    assert_eq!(tc.env.store.app_args(applied), xs);
    let combined = recording.concat(&xs[..1], &xs[1..]).unwrap();
    assert_eq!(
        recording.expression_arrays()[combined as usize].unwrap().1,
        *x
    );

    let (ys, shared_result, _) = recording
        .open_pi_telescope(&mut tc, ty, &[Some(*a), None])
        .unwrap();
    assert_eq!(ys[0], *a);
    assert_ne!(ys[1], *x);
    assert_eq!(shared_result, result);
    let before = recording.clone();
    assert!(recording
        .open_pi_telescope(&mut tc, ty, &[Some(*a), Some(*a)])
        .is_err());
    assert_eq!(recording, before);
}

#[test]
fn checks_uniform_parameters_and_block_free_indices() {
    use vlean_trace::{emission::Recording, tc::TypeChecker};

    let (mut env, decls) = load(FIXTURE).unwrap();
    let (eq, _, _) = block(&env, "Eq", decls.clone());
    let (nat, ctors, _) = block(&env, "Nat", decls);
    let one = env.store.levels.one();
    let eq = env.store.cnst(eq[0].name, &[one]);
    let nat = env.store.cnst(nat[0].name, &[]);
    let zero = env.store.cnst(ctors[0].name, &[]);
    let application = env.store.apps(eq, &[nat, zero, zero]);
    let bad = env.store.apps(eq, &[nat, zero, eq]);
    let tc = TypeChecker::new(&mut env, OPTS);
    let mut r = Recording::new();
    assert_eq!(
        r.inductive_application(&tc, application, &[eq], &[one], &[nat, zero], 1)
            .unwrap(),
        0
    );
    let before = r.clone();
    assert!(r
        .inductive_application(&tc, application, &[eq], &[one], &[nat, eq], 1)
        .is_err());
    assert!(r
        .inductive_application(&tc, bad, &[eq], &[one], &[nat, zero], 1)
        .is_err());
    assert_eq!(r, before);
}

#[test]
fn checks_strict_positivity_of_higher_order_recursive_fields() {
    use std::io::Cursor;
    use vlean_cert::{ArrayNode, Field};
    use vlean_trace::certificate::{emit_selected, Boundary};

    // `LeftTree.branch : (Nat → RightTree) → LeftTree`. Emission proves positivity with the
    // `FamilyHyps` fold: the field opens to a member of the block, and the one argument
    // domain of its telescope is block-free (`ArrayOccurs` zero).
    let text = std::str::from_utf8(FIXTURE).unwrap();
    let mut importer = vlean_import::Import::new();
    importer.read(Cursor::new(text)).unwrap();
    let (env, decls) = load(Cursor::new(text)).unwrap();
    let boundary = Boundary::from_export(&env, &decls, &mut importer).unwrap();
    let names = ["LeftTree.rec".to_string(), "RightTree.rec".to_string()];
    let cert = emit_selected(env, decls, boundary, &names, [0; 8]).unwrap();
    vlean_refcheck::check(&cert).unwrap();
    let number = |row: &vlean_cert::RuleInstance, key: &str| match row.fields[key] {
        Field::Integer(value) => value,
        _ => unreachable!(),
    };
    let higher_order = cert
        .rules
        .iter()
        .filter(|row| row.rule == "family-hyps-rec")
        .find(|row| {
            cert.stores.expression_arrays.rows[number(row, "argument_domains") as usize]
                .node
                .len
                == 1
        })
        .expect("a recursive field with one argument");
    let domains = number(higher_order, "argument_domains");
    assert!(cert.rules.iter().any(|row| row.rule == "array-occurs-snoc"
        && number(row, "xs") == domains
        && number(row, "bit") == 0));
    assert!(matches!(
        cert.stores.expression_arrays.rows[domains as usize]
            .node
            .node,
        ArrayNode::Snoc { .. }
    ));

    // The same field with the block in its argument domain is not strictly positive.
    let (mut env, decls) = load(FIXTURE).unwrap();
    let (types, mut ctors, recs) = block(&env, "LeftTree", decls);
    let left = env.store.cnst(types[0].name, &[]);
    let right = env.store.cnst(types[1].name, &[]);
    let negative = env.store.pi(left, right);
    let branch = ctors
        .iter_mut()
        .find(|c| env.name_string(c.name) == "LeftTree.branch")
        .unwrap();
    branch.ty = env.store.pi(negative, left);
    let Err(error) = add_inductive(&mut env, OPTS, types, ctors, recs) else {
        panic!("a negative higher-order field was admitted");
    };
    assert!(
        error.0.contains("non positive occurrence"),
        "unexpected error: {}",
        error.0
    );
}
