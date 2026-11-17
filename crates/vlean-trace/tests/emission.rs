use std::collections::{BTreeSet, HashSet};
use vlean_cert::{schema::catalog, Field};
use vlean_trace::{
    emission::Recording,
    env::{ConstInfo, ConstKind, Env, Hints},
    expr::{Store, E},
    level::LevelNode,
    tc::{Options, TypeChecker},
};
fn env() -> Env {
    Env {
        store: Store::new(),
        consts: Default::default(),
        names: vec![],
        prims: Default::default(),
        quot_initialized: false,
    }
}
fn opts() -> Options {
    Options {
        unfold_theorems: false,
    }
}
fn names(r: &Recording) -> BTreeSet<&str> {
    r.rules.iter().map(|r| r.instance.rule.as_str()).collect()
}
fn n(row: &vlean_cert::RuleInstance, key: &str) -> u64 {
    match row.fields[key] {
        Field::Integer(x) => x,
        _ => panic!("not an integer"),
    }
}
// Test-only interpreter for ranked message signatures. This checks actual premise
// identity/order/ranks independently of the emitter's field-shape check.
fn fact(text: &str, row: &vlean_cert::RuleInstance) -> (String, Vec<u64>) {
    let relation = text.split('(').next().unwrap().to_string();
    let rest = &text[relation.len()..];
    let args = rest
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '+')
        .filter(|s| !s.is_empty())
        .map(|s| {
            let mut parts = s.split('+');
            let base = parts.next().unwrap();
            let x = base.parse::<u64>().unwrap_or_else(|_| n(row, base));
            x + parts.next().map(|p| p.parse::<u64>().unwrap()).unwrap_or(0)
        })
        .collect();
    (relation, args)
}
fn check_premises(r: &Recording) {
    let mut provided = HashSet::new();
    for event in &r.rules {
        let row = &event.instance;
        catalog().validate_rule_shape(row).unwrap();
        let schema = catalog().rule(&row.rule).unwrap();
        if let Some(rank) = row.rank {
            assert!(rank >= 1);
            for (i, premise) in schema.premises.iter().enumerate() {
                let key = format!("premise_{i}_rank");
                if row.fields.contains_key(&key) {
                    let q = n(row, &key);
                    assert!(q < rank);
                    let f = fact(&premise.fact, row);
                    if f.0.starts_with("Const") {
                        assert_eq!(q, 0);
                    } else {
                        assert!(
                            provided.contains(&(f, q)),
                            "{} missing {} @{}",
                            row.rule,
                            premise.fact,
                            q
                        );
                    }
                }
            }
            provided.insert((fact(&schema.conclusion, row), rank));
        }
    }
}
fn ordinary_type(tc: &mut TypeChecker<'_>, e: E) -> E {
    tc.check(e, &[]).unwrap()
}

#[test]
fn records_identity_typing_and_preserves_kernel_type() {
    let mut env = env();
    let prop = env.store.sort(0);
    let a = env.store.bvar(0);
    let x = env.store.bvar(0);
    let inner = env.store.lam(a, x);
    let id = env.store.lam(prop, inner);
    let expected = ordinary_type(&mut TypeChecker::new(&mut env, opts()), id);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    let actual = tc.check(id, &[]).unwrap();
    assert!(TypeChecker::new(tc.env, opts())
        .is_def_eq(expected, actual)
        .unwrap());
    let r = tc.recording().unwrap();
    check_premises(r);
    let ns = names(r);
    for name in [
        "check-sort",
        "check-lam",
        "check-fvar",
        "inst-lam",
        "inst-var",
        "abs-pi",
        "abs-hit",
    ] {
        assert!(ns.contains(name), "missing {name}");
    }
    let mut fv = vec![];
    for row in &r.rules {
        if row.instance.rule == "check-fvar" {
            fv.push(n(&row.instance, "d"));
        }
    }
    assert!(fv.contains(&1));
}
#[test]
fn records_let_application_beta_zeta_and_delta() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let id = env.store.lam(prop, b0);
    let ty = env.store.pi(prop, prop);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty,
        kind: ConstKind::Def {
            value: id,
            hints: Hints::Abbrev,
        },
    });
    env.add(ConstInfo {
        name: 2,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    });
    let f = env.store.cnst(1, &[]);
    let a = env.store.cnst(2, &[]);
    let app = env.store.app(f, a);
    let let_e = env.store.mk(vlean_trace::expr::ExprNode::Let(prop, a, b0));
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert_eq!(tc.check(app, &[]).unwrap(), prop);
    assert_eq!(tc.check(let_e, &[]).unwrap(), prop);
    assert_eq!(tc.whnf(app).unwrap(), a);
    assert_eq!(tc.whnf(let_e).unwrap(), a);
    let r = tc.recording().unwrap();
    check_premises(r);
    let ns = names(r);
    for name in [
        "check-app",
        "check-const",
        "check-let",
        "red-beta",
        "red-zeta",
        "red-delta",
        "red-app",
        "red-trans",
    ] {
        assert!(ns.contains(name), "missing {name}");
    }
}
#[test]
fn records_universe_instantiation_and_declared_scope() {
    let mut env = env();
    let u = env.store.levels.param(10);
    let sort_u = env.store.sort(u);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![10],
        ty: sort_u,
        kind: ConstKind::Axiom,
    });
    let v = env.store.levels.param(20);
    let e = env.store.cnst(1, &[v]);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    let ty = tc.check(e, &[20]).unwrap();
    assert_eq!(tc.env.store.node(ty), vlean_trace::expr::ExprNode::Sort(v));
    let r = tc.recording().unwrap();
    check_premises(r);
    assert!(names(r).contains("linstl-param"));
    assert!(r
        .rules
        .iter()
        .any(|e| e.source_scope.as_deref() == Some(&[10])));
    assert_eq!(r.scope, vec![20]);
}
#[test]
fn records_level_certificates_for_unresolved_imax_and_failed_comparisons() {
    let mut env = env();
    let u = env.store.levels.param(10);
    let v = env.store.levels.param(20);
    let im = env.store.levels.mk(LevelNode::IMax(u, v));
    let mx = env.store.levels.mk(LevelNode::Max(u, v));
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    // Seed parameter order through a checked declaration-local term.
    let sort = tc.env.store.sort(mx);
    tc.check(sort, &[10, 20]).unwrap();
    assert!(tc.is_level_geq(mx, im).unwrap());
    assert!(tc.is_level_equivalent(im, im).unwrap());
    let before = tc.recording().unwrap().rules.len();
    assert!(!tc.is_level_geq(0, u).unwrap());
    assert_eq!(tc.recording().unwrap().rules.len(), before);
    let r = tc.recording().unwrap();
    check_premises(r);
    let ns = names(r);
    for name in [
        "leq-split",
        "lsub-param-hit",
        "leq-imax-l0",
        "leq-imax-l+",
        "lp-succ",
    ] {
        assert!(ns.contains(name), "missing {name}");
    }
}
#[test]
fn records_equality_congruence_eta_and_proof_irrelevance() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let arrow = env.store.pi(prop, prop);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty: arrow,
        kind: ConstKind::Axiom,
    });
    let f = env.store.cnst(1, &[]);
    let body = env.store.app(f, b0);
    let eta = env.store.lam(prop, body);
    env.add(ConstInfo {
        name: 2,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    });
    let p = env.store.cnst(2, &[]);
    for name in [3, 4] {
        env.add(ConstInfo {
            name,
            lparams: vec![],
            ty: p,
            kind: ConstKind::Axiom,
        });
    }
    let a = env.store.cnst(3, &[]);
    let b = env.store.cnst(4, &[]);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc.is_def_eq(eta, f).unwrap());
    assert!(tc.is_def_eq(a, b).unwrap());
    let r = tc.recording().unwrap();
    check_premises(r);
    assert!(names(r).contains("defeq-eta"));
    assert!(names(r).contains("defeq-irrel"));
}
#[test]
fn unsupported_or_failed_calls_leave_no_rows() {
    let mut env = env();
    let nat = env.store.nat_lit(1u32.into());
    let prop = env.store.sort(0);
    let one = env.store.levels.one();
    let ty = env.store.sort(one);
    env.prims.nat = Some(99);
    env.add(ConstInfo {
        name: 99,
        lparams: vec![],
        ty,
        kind: ConstKind::Axiom,
    });
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc
        .check(nat, &[])
        .unwrap_err()
        .0
        .contains("unsupported certificate step"));
    assert!(tc.recording().unwrap().rules.is_empty());
    assert!(!tc.is_def_eq(prop, ty).unwrap());
    assert!(tc.recording().unwrap().rules.is_empty());
    tc.check(prop, &[]).unwrap();
    let rows = tc.recording().unwrap().rules.len();
    tc.check(prop, &[]).unwrap();
    assert!(tc.recording().unwrap().rules.len() > rows); // no unrecorded kernel cache hits
}

#[test]
fn recorded_typing_modes_agree_with_the_port_on_base_terms() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let arrow = env.store.pi(prop, prop);
    let id = env.store.lam(prop, b0);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    });
    let p = env.store.cnst(1, &[]);
    let app = env.store.app(id, p);
    let let_e = env.store.mk(vlean_trace::expr::ExprNode::Let(prop, p, b0));
    let dep = env.store.pi(prop, b0);
    for e in [prop, p, arrow, id, app, let_e, dep] {
        for infer_only in [false, true] {
            let expected = TypeChecker::new(&mut env, opts())
                .infer_type_core(e, infer_only)
                .unwrap();
            let mut tc = TypeChecker::new_recording(&mut env, opts());
            let actual = tc.infer_type_core(e, infer_only).unwrap();
            assert!(TypeChecker::new(tc.env, opts())
                .is_def_eq(actual, expected)
                .unwrap());
            check_premises(tc.recording().unwrap());
        }
    }
}

#[test]
fn structural_operations_match_the_port_and_emit_recursive_facts() {
    let mut env = env();
    let prop = env.store.sort(0);
    let x = env.store.mk_fvar(prop, None);
    let y = env.store.mk_fvar(prop, None);
    let b0 = env.store.bvar(0);
    let b1 = env.store.bvar(1);
    let app = env.store.app(b1, b0);
    let lam = env.store.lam(prop, app);
    let pi = env.store.pi(prop, app);
    let let_e = env
        .store
        .mk(vlean_trace::expr::ExprNode::Let(prop, b0, app));
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::default();
    for e in [b0, b1, app, lam, pi, let_e] {
        let expected = tc.env.store.instantiate(e, &[y, x]);
        let actual = r.instantiate(&mut tc, e, &[y, x], 0).unwrap();
        assert_eq!(actual, expected);
        let expected = tc.env.store.abstract_fvars(actual, &[x, y]);
        let actual = r.abstract_vars(&mut tc, actual, &[y, x], 0, 0).unwrap();
        assert_eq!(actual, expected);
    }
    let ns = names(&r);
    for name in [
        "get-prev", "inst-app", "inst-lam", "inst-pi", "inst-let", "abs-app", "abs-lam", "abs-pi",
        "abs-let",
    ] {
        assert!(ns.contains(name), "missing {name}");
    }
    check_premises(&r);
}

#[test]
fn universe_structural_families_use_source_and_target_parameter_orders() {
    let mut env = env();
    let p = env.store.levels.param(10);
    let q = env.store.levels.param(11);
    let sp = env.store.levels.succ(p);
    let mx = env.store.levels.mk(LevelNode::Max(p, q));
    let im = env.store.levels.mk(LevelNode::IMax(p, q));
    let p_sort = env.store.sort(p);
    let q_sort = env.store.sort(q);
    let max_sort = env.store.sort(mx);
    let imax_sort = env.store.sort(im);
    let succ_sort = env.store.sort(sp);
    let c = env.store.cnst(1, &[p, q]);
    let app = env.store.app(p_sort, q_sort);
    let lam = env.store.lam(p_sort, q_sort);
    let pi = env.store.pi(p_sort, q_sort);
    let let_e = env
        .store
        .mk(vlean_trace::expr::ExprNode::Let(p_sort, q_sort, c));
    let a = env.store.levels.param(20);
    let b = env.store.levels.param(21);
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::new();
    r.scope = vec![20, 21];
    for e in [
        p_sort, q_sort, max_sort, imax_sort, succ_sort, c, app, lam, pi, let_e,
    ] {
        let expected = tc.env.store.instantiate_lparams(e, &[10, 11], &[a, b]);
        let actual = r
            .instantiate_lparams(&mut tc, e, &[10, 11], &[a, b])
            .unwrap();
        assert_eq!(actual, expected);
    }
    let ns = names(&r);
    for name in [
        "linst-sort",
        "linst-const",
        "linst-app",
        "linst-lam",
        "linst-pi",
        "linst-let",
        "linstl-param",
        "linstl-succ",
        "linstl-max",
        "linstl-imax",
        "linsta-nil",
        "linsta-snoc",
        "lget-prev",
    ] {
        assert!(ns.contains(name), "missing {name}");
    }
    for event in &r.rules {
        catalog().validate_rule_shape(&event.instance).unwrap();
        if event.instance.rule.starts_with("linst") {
            assert_eq!(event.source_scope, Some(vec![10, 11]));
        }
    }
}

#[test]
fn equality_emits_all_base_congruences_and_reduction_orientation() {
    let mut env = env();
    let prop = env.store.sort(0);
    let zmax = env.store.levels.mk(LevelNode::Max(0, 0));
    let equiv_prop = env.store.sort(zmax);
    let b0 = env.store.bvar(0);
    let lam = env.store.lam(prop, b0);
    let lam_equiv = env.store.lam(equiv_prop, b0);
    let pi = env.store.pi(prop, prop);
    let pi_equiv = env.store.pi(equiv_prop, equiv_prop);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![10],
        ty: prop,
        kind: ConstKind::Axiom,
    });
    let c1 = env.store.cnst(1, &[0]);
    let c2 = env.store.cnst(1, &[zmax]);
    let a = env.store.app(c1, prop);
    let b = env.store.app(c2, equiv_prop);
    // Congruence is conditional on well-typed subjects; the shape-level fixture
    // uses these applications only to exercise the rule's two optional premises.
    let red = env.store.app(lam, prop);
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::new();
    for (x, y) in [
        (prop, equiv_prop),
        (lam, lam_equiv),
        (pi, pi_equiv),
        (c1, c2),
        (a, b),
        (red, prop),
        (prop, red),
    ] {
        r.defeq(&mut tc, x, y).unwrap();
    }
    check_premises(&r);
    let ns = names(&r);
    for name in [
        "defeq-sort",
        "defeq-lam",
        "defeq-pi",
        "defeq-const",
        "defeq-app",
        "defeq-red",
        "defeq-symm",
    ] {
        assert!(ns.contains(name), "missing {name}");
    }
    assert!(!r.rules.iter().any(|e| e.instance.rule == "defeq-trans"));
}
