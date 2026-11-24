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
        types_with_mdata: Default::default(),
    }
}
fn opts() -> Options {
    Options {
        unfold_theorems: false,
    }
}
fn names(r: &Recording) -> BTreeSet<&str> {
    r.rules().iter().map(|r| r.instance.rule.as_str()).collect()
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
    let mut previous_admission = 0;
    for event in r.rules() {
        let row = &event.instance;
        catalog().validate_rule_shape(row).unwrap();
        let schema = catalog().rule(&row.rule).unwrap();
        if let Some(rank) = row.rank {
            assert!(rank >= 1);
            let max_premise = row
                .fields
                .iter()
                .filter(|(k, _)| k.starts_with("premise_") && k.ends_with("_rank"))
                .map(|(_, v)| match v {
                    Field::Integer(q) => *q,
                    _ => panic!("rank is not an integer"),
                })
                .max()
                .unwrap_or(0);
            let floor = if row.rule.starts_with("adm-") {
                previous_admission
            } else {
                0
            };
            assert_eq!(
                rank,
                max_premise.max(floor) + 1,
                "{} rank assignment",
                row.rule
            );
            for (i, premise) in schema.premises.iter().enumerate() {
                let key = format!("premise_{i}_rank");
                if row.fields.contains_key(&key) {
                    let q = n(row, &key);
                    assert!(q < rank);
                    let f = fact(&premise.fact, row);
                    if f.0.starts_with("Const") && q == 0 {
                        // Imported constant facts are conditional inputs until
                        // the later batch-boundary materialization item.
                        assert!(
                            !r.admissions().contains_key(&(f.1[0] as u32)),
                            "admitted constant used at rank zero"
                        );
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
            if row.rule.starts_with("adm-") {
                assert!(rank > previous_admission);
                previous_admission = rank;
                let c = n(row, "c");
                assert_eq!(r.admissions()[&(c as u32)].rank, rank);
                assert_eq!(r.constant_ranks()[&(c as u32)], rank);
                provided.insert((
                    ("ConstType".into(), vec![c, n(row, "u"), n(row, "t")]),
                    rank,
                ));
                if row.rule == "adm-def" {
                    provided.insert((("ConstValue".into(), vec![c, n(row, "v")]), rank));
                }
            }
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
    for row in r.rules() {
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
        .rules()
        .iter()
        .any(|e| e.source_scope.as_deref() == Some(&[10])));
    assert_eq!(r.scope(), vec![20]);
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
    let before = tc.recording().unwrap().rules().len();
    assert!(!tc.is_level_geq(0, u).unwrap());
    assert_eq!(tc.recording().unwrap().rules().len(), before);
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
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc.check(nat, &[]).is_err());
    assert!(tc.recording().unwrap().rules().is_empty());
    assert!(!tc.is_def_eq(prop, ty).unwrap());
    assert!(tc.recording().unwrap().rules().is_empty());
    tc.check(prop, &[]).unwrap();
    let rows = tc.recording().unwrap().rules().len();
    tc.check(prop, &[]).unwrap();
    assert!(tc.recording().unwrap().rules().len() > rows); // no unrecorded kernel cache hits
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
    r.register_fvar(&tc, x, 0).unwrap();
    r.register_fvar(&tc, y, 1).unwrap();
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
    r.set_scope(vec![20, 21]);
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
    for event in r.rules() {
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
        ty: pi,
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
    assert!(!r.rules().iter().any(|e| e.instance.rule == "defeq-trans"));
}

#[test]
fn each_hook_resolves_its_scope_without_leftover_recorder_state() {
    let mut env = env();
    let u = env.store.levels.param(10);
    let v = env.store.levels.param(20);
    let su = env.store.sort(u);
    let sv = env.store.sort(v);
    let uv = env.store.levels.mk(LevelNode::Max(u, v));
    let vu = env.store.levels.mk(LevelNode::Max(v, u));
    let suv = env.store.sort(uv);
    let svu = env.store.sort(vu);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.check(su, &[10]).unwrap();
    tc.infer(sv).unwrap();
    assert_eq!(
        tc.recording().unwrap().rules().last().unwrap().scope,
        vec![20]
    );
    tc.infer_type_core(su, false).unwrap();
    assert_eq!(
        tc.recording().unwrap().rules().last().unwrap().scope,
        vec![10]
    );
    let count = tc.recording().unwrap().rules().len();
    assert!(tc.check(sv, &[10]).is_err());
    assert_eq!(tc.recording().unwrap().rules().len(), count);
    // Fresh checkers exercise equality, level comparison and both whnf hooks
    // without any preceding check that could happen to seed the right scope.
    let mut tc = TypeChecker::new_recording(tc.env, opts());
    assert!(tc.is_def_eq(suv, svu).unwrap());
    assert!(tc.is_level_equivalent(uv, vu).unwrap());
    assert!(tc.is_level_geq(uv, u).unwrap());
    tc.whnf(sv).unwrap();
    tc.whnf_core(su, true, true).unwrap();
    for event in tc.recording().unwrap().rules() {
        assert_eq!(event.scope, vec![10, 20]);
    }
    assert_eq!(tc.recording().unwrap().scope(), vec![10]);
    check_premises(tc.recording().unwrap());
}

#[test]
fn declaration_recording_preserves_declared_parameter_order_and_theorem_path() {
    let mut env = env();
    let u = env.store.levels.param(20);
    let v = env.store.levels.param(10);
    let sort_u = env.store.sort(u);
    let sort_v = env.store.sort(v);
    let b0 = env.store.bvar(0);
    let body = env.store.lam(sort_u, b0);
    let ty = env.store.pi(sort_u, sort_u);
    // The second parameter is unused; its position must still be preserved.
    let def = ConstInfo {
        name: 1,
        lparams: vec![20, 10],
        ty,
        kind: ConstKind::Def {
            value: body,
            hints: Hints::Abbrev,
        },
    };
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.check_simple(&def).unwrap();
    assert!(tc
        .recording()
        .unwrap()
        .rules()
        .iter()
        .all(|e| e.scope == vec![20, 10]));
    check_premises(tc.recording().unwrap());
    // Calling check restores the previous declaration context after it exits.
    tc.check(sort_v, &[10]).unwrap();
    tc.infer(sort_u).unwrap();
    assert_eq!(
        tc.recording().unwrap().rules().last().unwrap().scope,
        vec![20]
    );
    let prop = tc.env.store.sort(0);
    let b1 = tc.env.store.bvar(1);
    let inner_ty = tc.env.store.pi(b0, b1);
    let theorem_ty = tc.env.store.pi(prop, inner_ty);
    let inner_val = tc.env.store.lam(b0, b0);
    let theorem_val = tc.env.store.lam(prop, inner_val);
    let theorem = ConstInfo {
        name: 2,
        lparams: vec![],
        ty: theorem_ty,
        kind: ConstKind::Thm { value: theorem_val },
    };
    tc.check_simple(&theorem).unwrap();
    check_premises(tc.recording().unwrap());
}

#[test]
fn recorded_reductions_run_the_port_with_each_core_flag_setting() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let f = env.store.lam(prop, b0);
    let e = env.store.app(f, prop);
    for (cheap_rec, cheap_proj) in [(false, false), (true, false), (false, true), (true, true)] {
        let expected = TypeChecker::new(&mut env, opts())
            .whnf_core(e, cheap_rec, cheap_proj)
            .unwrap();
        let mut tc = TypeChecker::new_recording(&mut env, opts());
        assert_eq!(tc.whnf_core(e, cheap_rec, cheap_proj).unwrap(), expected);
        assert!(tc.stats.counts.get("beta").copied().unwrap_or(0) > 0);
        check_premises(tc.recording().unwrap());
    }
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert_eq!(tc.whnf(e).unwrap(), prop);
    assert!(tc.stats.counts.get("beta").copied().unwrap_or(0) > 0);
}

#[test]
fn shared_dag_structural_recording_is_linear_and_scope_sensitive() {
    let mut env = env();
    let prop = env.store.sort(0);
    let x = env.store.mk_fvar(prop, None);
    let mut e = env.store.bvar(0);
    for _ in 0..16 {
        e = env.store.app(e, e);
    }
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::new();
    r.register_fvar(&tc, x, 0).unwrap();
    let out = r.instantiate(&mut tc, e, &[x], 0).unwrap();
    assert!(
        r.rules().len() < 40,
        "{} rows for a 17-node DAG",
        r.rules().len()
    );
    let rows = r.rules().len();
    assert_eq!(r.instantiate(&mut tc, e, &[x], 0).unwrap(), out);
    assert_eq!(r.rules().len(), rows);
    assert_eq!(r.abstract_vars(&mut tc, out, &[x], 0, 0).unwrap(), e);
    assert!(r.rules().len() < 80);
    assert_eq!(r.fvb(&tc, out).unwrap(), 1);
    r.set_scope(vec![10]);
    let start = r.rules().len();
    r.instantiate(&mut tc, e, &[x], 0).unwrap();
    assert_eq!(r.rules().len() - start, rows);
    assert!(r.rules()[start..].iter().all(|e| e.scope == vec![10]));
    let u = tc.env.store.levels.param(20);
    let v = tc.env.store.levels.param(30);
    let mut e = tc.env.store.sort(u);
    for _ in 0..16 {
        e = tc.env.store.app(e, e);
    }
    r.set_scope(vec![30]);
    let start = r.rules().len();
    let out = r.instantiate_lparams(&mut tc, e, &[20], &[v]).unwrap();
    assert!(r.rules().len() - start < 40);
    let rows = r.rules().len();
    assert_eq!(r.instantiate_lparams(&mut tc, e, &[20], &[v]).unwrap(), out);
    assert_eq!(r.rules().len(), rows);
    r.set_scope(vec![30, 40]);
    r.instantiate_lparams(&mut tc, e, &[20], &[v]).unwrap();
    assert!(r.rules().len() > rows);
    assert!(r.rules()[rows..].iter().all(|e| e.scope == vec![30, 40]));
}

// Replay the two binder structural functions with the original expression port,
// and check freshness at the callers. This is targeted regression coverage, not A3.
fn check_openings(r: &Recording, env: &mut Env) {
    let tc = TypeChecker::new(env, opts());
    for event in r.rules() {
        let row = &event.instance;
        let name = row.rule.as_str();
        let array = |id: u64| {
            let mut xs = vec![];
            let mut p = id;
            while let Some((prev, e)) = r.expression_arrays()[p as usize] {
                xs.push(e);
                p = prev;
            }
            xs.reverse();
            xs
        };
        if name.starts_with("inst-") {
            let e = n(row, "e") as E;
            let xs = array(n(row, "s"));
            let k = n(row, "k") as u32;
            assert!(xs.iter().all(|&e| tc.env.store.lbr(e) == 0));
            let expected = tc.env.store.instantiate_from(e, k, &xs);
            let out = match name {
                "inst-skip" => e,
                "inst-var" => n(row, "x") as E,
                _ => n(row, "e_prime") as E,
            };
            assert_eq!(out, expected, "{name}");
        }
        if name.starts_with("abs-") {
            let e = n(row, "e") as E;
            let mut xs = array(n(row, "s"));
            let k = n(row, "k");
            let d = n(row, "d");
            for (j, &x) in xs.iter().enumerate() {
                assert_eq!(r.fvb(&tc, x).unwrap(), d + xs.len() as u64 - j as u64);
            }
            let dummy = tc.env.store.sort(0);
            let mut wrapped = e;
            for _ in 0..k {
                wrapped = tc.env.store.lam(dummy, wrapped);
            }
            xs.reverse();
            let mut expected = tc.env.store.abstract_fvars(wrapped, &xs);
            for _ in 0..k {
                let vlean_trace::expr::ExprNode::Lam(_, b) = tc.env.store.node(expected) else {
                    panic!("missing wrapper")
                };
                expected = b;
            }
            let out = if matches!(name, "abs-skip" | "abs-keep") {
                e
            } else {
                n(row, "e_prime") as E
            };
            assert_eq!(out, expected, "{name}");
        }
        let freshness_subjects: &[&str] = match name {
            "check-lam" | "infer-lam" | "check-pi" | "infer-pi" => &["e"],
            "defeq-lam" | "defeq-pi" => &["a", "b"],
            "defeq-eta" => &["a", "f"],
            _ => &[],
        };
        for &subject in freshness_subjects {
            assert!(n(row, "d") >= r.fvb(&tc, n(row, subject) as E).unwrap());
        }
        if matches!(name, "check-lam" | "infer-lam") {
            assert!(r.fvb(&tc, n(row, "B") as E).unwrap() <= n(row, "d"));
        }
    }
}

#[test]
fn declaration_openings_replay_against_the_original_structural_port() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let b1 = env.store.bvar(1);
    let inner_ty = env.store.pi(b0, b1);
    let ty = env.store.pi(prop, inner_ty);
    let inner_val = env.store.lam(b0, b0);
    let value = env.store.lam(prop, inner_val);
    let theorem = ConstInfo {
        name: 1,
        lparams: vec![],
        ty,
        kind: ConstKind::Thm { value },
    };
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.check_simple(&theorem).unwrap();
    let r = tc.take_recording().unwrap();
    check_premises(&r);
    check_openings(&r, tc.env);
}

#[test]
fn low_level_errors_truncate_partial_structural_and_reduction_witnesses() {
    let mut env = env();
    let ty = env.store.sort(0);
    let x = env.store.mk_fvar(ty, None);
    let b0 = env.store.bvar(0);
    let b2 = env.store.bvar(2);
    let bad_inst = env.store.app(b0, b2);
    let bad_abs = env.store.app(x, x);
    let u = env.store.levels.param(10);
    let v = env.store.levels.param(20);
    let source = env.store.cnst(99, &[u]);
    let unknown = env.store.levels.param(30);
    let unknown_sort = env.store.sort(unknown);
    let bad_linst = env.store.app(source, unknown_sort);
    let f = env.store.lam(ty, b0);
    let inner = env.store.app(f, ty);
    let bad_reduce = env.store.app(f, inner);
    let bad_infer = env.store.app(ty, ty);
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::new();
    r.set_scope(vec![20]);
    r.register_fvar(&tc, x, 0).unwrap();
    r.instantiate(&mut tc, b0, &[x], 0).unwrap();
    let before = r.clone();
    assert!(r.instantiate(&mut tc, bad_inst, &[x], 0).is_err());
    assert_eq!(r, before);
    r.set_row_limit(Some(r.rules().len() + 1));
    assert!(r.abstract_vars(&mut tc, bad_abs, &[x], 0, 0).is_err());
    assert!(r.row_limit_hit());
    r.set_row_limit(None);
    assert_eq!(r, before);
    assert!(r
        .instantiate_lparams(&mut tc, bad_linst, &[10], &[v])
        .is_err());
    assert_eq!(r, before);
    r.set_row_limit(Some(r.rules().len() + 1));
    assert!(r.reduce(&mut tc, bad_reduce, true).is_err());
    assert!(r.row_limit_hit());
    r.set_row_limit(None);
    assert_eq!(r, before);
    assert!(r.infer(&mut tc, bad_infer, false).is_err());
    assert_eq!(r, before);
    // Retry the successful prefix from the failed LInst branch: its providers
    // must be emitted again rather than hidden behind discarded cache entries.
    let rows = r.rules().len();
    r.instantiate_lparams(&mut tc, source, &[10], &[v]).unwrap();
    assert!(r.rules().len() > rows);
    assert!(names(&r).contains("linsta-snoc"));
}

#[test]
fn failed_congruence_is_discarded_before_proof_irrelevance_succeeds() {
    let mut env = env();
    let prop = env.store.sort(0);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    });
    let p = env.store.cnst(1, &[]);
    for name in [2, 3] {
        env.add(ConstInfo {
            name,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        });
    }
    let a = env.store.cnst(2, &[]);
    let b = env.store.cnst(3, &[]);
    let ft = env.store.pi(prop, p);
    env.add(ConstInfo {
        name: 4,
        lparams: vec![],
        ty: ft,
        kind: ConstKind::Axiom,
    });
    let f = env.store.cnst(4, &[]);
    let fa = env.store.app(f, a);
    let fb = env.store.app(f, b);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc.is_def_eq(fa, fb).unwrap());
    let r = tc.recording().unwrap();
    assert!(names(r).contains("defeq-irrel"));
    assert!(!r
        .rules()
        .iter()
        .any(|e| e.instance.rule == "infer-const" && [2, 3].contains(&n(&e.instance, "c"))));
    check_premises(r);
}

#[test]
fn failed_level_alternative_discards_its_sign_providers() {
    let mut env = env();
    let u = env.store.levels.param(10);
    let su = env.store.levels.succ(u);
    let one = env.store.levels.one();
    let left = env.store.levels.mk(LevelNode::IMax(0, one));
    let right = env.store.levels.mk(LevelNode::Max(left, su));
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc.is_level_geq(right, su).unwrap());
    let r = tc.recording().unwrap();
    assert!(names(r).contains("leq-max-r2"));
    assert!(!names(r).contains("lp-succ"));
    check_premises(r);
}

#[test]
fn failed_declarations_and_helpers_restore_preexisting_recording() {
    use vlean_trace::expr::ExprNode;
    let mut env = env();
    let prop = env.store.sort(0);
    let one = env.store.levels.one();
    let sort1 = env.store.sort(one);
    let domain = env.store.pi(prop, prop);
    let bad = ConstInfo {
        name: 1,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Def {
            value: prop,
            hints: Hints::Abbrev,
        },
    };
    let good = ConstInfo {
        name: 2,
        lparams: vec![],
        ty: sort1,
        kind: ConstKind::Def {
            value: prop,
            hints: Hints::Abbrev,
        },
    };
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.check(prop, &[]).unwrap();
    let before = tc.recording().unwrap().clone();
    assert!(tc.check_simple(&bad).is_err());
    assert_eq!(tc.recording().unwrap(), &before);
    assert!(!tc.is_prop(prop).unwrap());
    assert_eq!(tc.recording().unwrap(), &before);
    assert!(!tc.is_def_eq(prop, sort1).unwrap());
    assert_eq!(tc.recording().unwrap(), &before);
    let b0 = tc.env.store.bvar(0);
    let f = tc.env.store.lam(domain, b0);
    let e = tc.env.store.app(f, domain); // reductions succeed, but neither target is a sort/pi
    let non_sort = tc.env.store.mk(ExprNode::Let(sort1, f, b0));
    assert!(tc.ensure_sort(e).is_err());
    assert_eq!(tc.recording().unwrap(), &before);
    assert!(tc.ensure_pi(non_sort).is_err());
    assert_eq!(tc.recording().unwrap(), &before);
    let p = tc.env.store.mk_fvar(prop, None);
    // A proof term has a proposition as type; it is not itself a type.
    let proof = tc.env.store.mk_fvar(p, None);
    tc.register_recording_fvar(p, 0).unwrap();
    tc.register_recording_fvar(proof, 1).unwrap();
    let before_proof = tc.recording().unwrap().clone();
    assert!(tc.ensure_type(proof).is_err());
    assert_eq!(tc.recording().unwrap(), &before_proof);
    tc.check_simple(&good).unwrap();
    check_premises(tc.recording().unwrap());
}

fn check_typed_variables(r: &Recording, tc: &TypeChecker<'_>) {
    for (&e, info) in r.free_variables() {
        let local = tc.env.store.local_decl(e).unwrap();
        assert_eq!(local.ty, info.ty);
        assert!(local.value.is_none());
        assert_eq!(tc.env.store.lbr(info.ty), 0);
        assert!(r.fvb(tc, info.ty).unwrap() <= info.level);
        assert_eq!(r.fvb(tc, e).unwrap(), info.level + 1);
    }
}

#[test]
fn binder_levels_are_term_bounds_instead_of_kernel_local_indices() {
    use vlean_trace::expr::ExprNode;
    let mut env = env();
    let prop = env.store.sort(0);
    for _ in 0..64 {
        env.store.mk_fvar(prop, None);
    }
    let b0 = env.store.bvar(0);
    let inner = env.store.lam(b0, b0);
    let e = env.store.lam(prop, inner);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.check(e, &[]).unwrap();
    let r = tc.recording().unwrap();
    check_typed_variables(r, &tc);
    let mut levels = vec![];
    for event in r.rules().iter().filter(|e| e.instance.rule == "check-lam") {
        let row = &event.instance;
        let x = n(row, "x") as E;
        let info = r.free_variables()[&x];
        assert_eq!(info.ty, n(row, "A") as E);
        assert_eq!(info.level, n(row, "d"));
        assert_eq!(info.level, r.fvb(&tc, n(row, "e") as E).unwrap());
        let ExprNode::FVar(index) = tc.env.store.node(x) else {
            panic!("not a kernel fvar")
        };
        assert!(index >= 64);
        assert!(info.level < index as u64);
        levels.push(info.level);
    }
    levels.sort();
    assert_eq!(levels, vec![0, 1]);
    check_premises(r);
}

#[test]
fn unused_binders_may_share_a_level_while_preserving_variable_identity() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let inner = env.store.lam(prop, b0);
    let e = env.store.lam(prop, inner);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.check(e, &[]).unwrap();
    let r = tc.recording().unwrap();
    let xs: Vec<_> = r
        .rules()
        .iter()
        .filter(|e| e.instance.rule == "check-lam")
        .map(|e| n(&e.instance, "x") as E)
        .collect();
    assert_eq!(xs.len(), 2);
    assert_ne!(xs[0], xs[1]);
    assert_eq!(r.free_variables()[&xs[0]], r.free_variables()[&xs[1]]);
    assert_eq!(r.free_variables()[&xs[0]].level, 0);
    let mut r = tc.take_recording().unwrap();
    let pair = tc.env.store.app(xs[0], xs[1]);
    let out = r.abstract_vars(&mut tc, pair, &[xs[0]], 0, 0).unwrap();
    // Abstracting one identifier cannot hide the other variable at that level.
    assert!(r.fvb(&tc, out).unwrap() > 0);
    check_typed_variables(&r, &tc);
}

#[test]
fn binding_and_eta_equality_take_the_bound_of_both_subjects() {
    use vlean_trace::expr::ExprNode;
    let mut env = env();
    let prop = env.store.sort(0);
    let x = env.store.mk_fvar(prop, None);
    let y = env.store.mk_fvar(prop, None);
    let let_x = env.store.mk(ExprNode::Let(prop, y, x));
    let lam_a = env.store.lam(prop, x);
    let lam_b = env.store.lam(prop, let_x);
    let pi_a = env.store.pi(prop, x);
    let pi_b = env.store.pi(prop, let_x);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.register_recording_fvar(x, 3).unwrap();
    tc.register_recording_fvar(y, 9).unwrap();
    for (a, b) in [(lam_a, lam_b), (lam_b, lam_a), (pi_a, pi_b), (pi_b, pi_a)] {
        assert!(tc.is_def_eq(a, b).unwrap());
    }
    let r = tc.recording().unwrap();
    let rows: Vec<_> = r
        .rules()
        .iter()
        .filter(|e| matches!(e.instance.rule.as_str(), "defeq-lam" | "defeq-pi"))
        .collect();
    assert_eq!(rows.len(), 4);
    for event in rows {
        let row = &event.instance;
        assert_eq!(n(row, "d"), 10);
        assert_eq!(r.free_variables()[&(n(row, "z") as E)].level, 10);
    }
    check_typed_variables(r, &tc);
    check_premises(r);
    // Here the function alone sets the largest bound: the lambda returns a
    // proof, and proof irrelevance justifies its body equality with f z.
    let p = tc.env.store.mk_fvar(prop, None);
    let proof = tc.env.store.mk_fvar(p, None);
    let ft = tc.env.store.pi(prop, p);
    let f = tc.env.store.mk_fvar(ft, None);
    let eta = tc.env.store.lam(prop, proof);
    tc.register_recording_fvar(p, 0).unwrap();
    tc.register_recording_fvar(proof, 1).unwrap();
    tc.register_recording_fvar(f, 12).unwrap();
    // A second pair makes the lambda, rather than the function, set the bound.
    let high_proof = tc.env.store.mk_fvar(p, None);
    let low_f = tc.env.store.mk_fvar(ft, None);
    let high_eta = tc.env.store.lam(prop, high_proof);
    tc.register_recording_fvar(high_proof, 14).unwrap();
    tc.register_recording_fvar(low_f, 2).unwrap();
    for (lambda, function, bound) in [(eta, f, 13), (high_eta, low_f, 15)] {
        for swapped in [false, true] {
            let start = tc.recording().unwrap().rules().len();
            let (left, right) = if swapped {
                (function, lambda)
            } else {
                (lambda, function)
            };
            assert!(tc.is_def_eq(left, right).unwrap());
            let r = tc.recording().unwrap();
            let added = &r.rules()[start..];
            // The kernel selects proof irrelevance before eta for these
            // proposition-valued functions. Keep freshness checks on binding
            // rows above; validate this branch's exact conclusion instead.
            let row = &added.last().unwrap().instance;
            assert_eq!(row.rule, "defeq-irrel");
            assert_eq!(n(row, "a"), left as u64);
            assert_eq!(n(row, "b"), right as u64);
            assert_eq!(
                r.fvb(&tc, left).unwrap().max(r.fvb(&tc, right).unwrap()),
                bound
            );
        }
    }
    let r = tc.recording().unwrap();
    check_typed_variables(r, &tc);
    check_premises(r);
}

#[test]
fn non_proof_eta_equality_takes_the_bound_of_both_subjects() {
    use vlean_trace::expr::ExprNode;
    let mut env = env();
    let prop = env.store.sort(0);
    let one = env.store.levels.succ(0);
    let ty = env.store.sort(one);
    let ft = env.store.pi(prop, ty);
    let f = env.store.mk_fvar(ft, None);
    let low_f = env.store.mk_fvar(ft, None);
    let high = env.store.mk_fvar(prop, None);
    let b0 = env.store.bvar(0);
    let b1 = env.store.bvar(1);
    let body = env.store.app(f, b0);
    let eta = env.store.lam(prop, body);
    let high_body = env.store.app(low_f, b1);
    let high_body = env.store.mk(ExprNode::Let(prop, high, high_body));
    let high_eta = env.store.lam(prop, high_body);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    tc.register_recording_fvar(f, 12).unwrap();
    tc.register_recording_fvar(low_f, 2).unwrap();
    tc.register_recording_fvar(high, 14).unwrap();
    for (lambda, function, bound) in [(eta, f, 13), (high_eta, low_f, 15)] {
        for swapped in [false, true] {
            let start = tc.recording().unwrap().rules().len();
            let (left, right) = if swapped {
                (function, lambda)
            } else {
                (lambda, function)
            };
            assert!(tc.is_def_eq(left, right).unwrap());
            let r = tc.recording().unwrap();
            let added = &r.rules()[start..];
            let row = &added
                .iter()
                .find(|e| e.instance.rule == "defeq-eta")
                .unwrap()
                .instance;
            assert_eq!(n(row, "a"), lambda as u64);
            assert_eq!(n(row, "f"), function as u64);
            assert_eq!(n(row, "d"), bound);
            assert_eq!(r.free_variables()[&(n(row, "z") as E)].level, bound);
            if swapped {
                let row = &added.last().unwrap().instance;
                assert_eq!(row.rule, "defeq-symm");
                assert_eq!(n(row, "a"), function as u64);
                assert_eq!(n(row, "b"), lambda as u64);
            }
        }
    }
    let r = tc.recording().unwrap();
    check_typed_variables(r, &tc);
    check_premises(r);
}

#[test]
fn carried_types_are_checked_and_live_mappings_cannot_change() {
    let mut env = env();
    let prop = env.store.sort(0);
    let p = env.store.mk_fvar(prop, None);
    let x = env.store.mk_fvar(p, None);
    let b0 = env.store.bvar(0);
    let open = env.store.mk_fvar(b0, None);
    let let_var = env.store.mk_fvar(prop, Some(prop));
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::new();
    assert!(r.fvb(&tc, p).unwrap_err().0.contains("unmapped"));
    assert!(r.register_fvar(&tc, x, 3).is_err());
    assert!(r.free_variables().is_empty());
    r.register_fvar(&tc, p, 2).unwrap();
    let before = r.clone();
    assert!(r.register_fvar(&tc, x, 2).is_err());
    assert_eq!(r, before);
    r.register_fvar(&tc, x, 3).unwrap();
    let before = r.clone();
    assert!(r
        .register_fvar(&tc, x, 4)
        .unwrap_err()
        .0
        .contains("immutable"));
    assert_eq!(r, before);
    r.register_fvar(&tc, x, 3).unwrap();
    assert_eq!(r, before);
    for (e, d) in [(open, 0), (let_var, 0), (prop, 0), (p, u64::MAX)] {
        assert!(r.register_fvar(&tc, e, d).is_err());
        assert_eq!(r, before);
    }
    let count = tc.env.store.lctx.len();
    assert!(r.open_binder(&mut tc, p, &[prop]).is_err());
    assert_eq!(tc.env.store.lctx.len(), count);
    assert_eq!(r, before);
    assert!(r.open_binder(&mut tc, b0, &[prop]).is_err());
    assert_eq!(tc.env.store.lctx.len(), count);
    assert!(r.open_binder(&mut tc, prop, &[]).is_err());
    assert_eq!(r, before);
    let binder = tc.env.store.pi(p, b0);
    let (fresh, d) = r.open_binder(&mut tc, p, &[binder]).unwrap();
    assert_eq!(d, 3);
    assert_eq!(r.free_variables()[&fresh].ty, p);
    check_typed_variables(&r, &tc);
    let high = tc.env.store.mk_fvar(prop, None);
    r.register_fvar(&tc, high, u64::MAX - 1).unwrap();
    let before = r.clone();
    let count = tc.env.store.lctx.len();
    assert!(r
        .open_binder(&mut tc, prop, &[high])
        .unwrap_err()
        .0
        .contains("overflow"));
    assert_eq!(tc.env.store.lctx.len(), count);
    assert_eq!(r, before);
}

#[test]
fn failed_opening_discards_its_mapping_even_though_kernel_ids_are_not_reused() {
    use vlean_trace::expr::ExprNode;
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let app = env.store.app(b0, b0);
    let bad = env.store.lam(prop, app);
    let good = env.store.lam(prop, b0);
    let mut tc = TypeChecker::new(&mut env, opts());
    let mut r = Recording::new();
    let before = r.clone();
    assert!(r.check(&mut tc, bad, &[]).is_err());
    assert_eq!(r, before);
    assert!(!tc.env.store.lctx.is_empty());
    let failed = tc.env.store.mk(ExprNode::FVar(0));
    assert!(r.fvb(&tc, failed).unwrap_err().0.contains("unmapped"));
    r.check(&mut tc, good, &[]).unwrap();
    let row = &r.rules().last().unwrap().instance;
    let x = n(row, "x") as E;
    assert_ne!(x, failed);
    assert_eq!(r.free_variables()[&x].level, 0);
    assert!(!r.free_variables().contains_key(&failed));
    check_typed_variables(&r, &tc);
    check_premises(&r);
}

#[test]
fn ambient_registration_is_explicit_and_uses_the_current_parameter_scope() {
    let mut env = env();
    let u = env.store.levels.param(20);
    let ty = env.store.sort(u);
    let x = env.store.mk_fvar(ty, None);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc.infer(x).unwrap_err().0.contains("unmapped"));
    assert!(tc.recording().unwrap().free_variables().is_empty());
    tc.register_recording_fvar(x, 0).unwrap();
    assert_eq!(tc.recording().unwrap().scope(), &[20]);
    assert_eq!(tc.infer(x).unwrap(), ty);
    let before = tc.recording().unwrap().clone();
    assert!(tc.check(x, &[]).is_err());
    assert_eq!(tc.recording().unwrap(), &before);
    let row = &tc.recording().unwrap().rules().last().unwrap().instance;
    assert_eq!(row.rule, "infer-fvar");
    assert_eq!(n(row, "d"), 0);
}

#[test]
fn independent_admissions_increase_even_when_their_premise_depth_is_equal() {
    let mut env = env();
    let prop = env.store.sort(0);
    let mut r = Recording::new();
    for (name, expected) in [(1, 2), (2, 3), (3, 4)] {
        let q = r
            .admit_declaration(
                &mut env,
                ConstInfo {
                    name,
                    lparams: vec![],
                    ty: prop,
                    kind: ConstKind::Axiom,
                },
                name as u64,
                opts(),
            )
            .unwrap();
        assert_eq!(q, expected);
        assert_eq!(r.last_admission_rank(), q);
        assert!(env.get(name).is_some());
        assert_eq!(r.admissions()[&name].axioms, name as u64);
    }
    check_premises(&r);
    assert_eq!(r.admissions().len(), 3);
    let rows: Vec<_> = r
        .rules()
        .iter()
        .filter(|e| e.instance.rule == "adm-axiom")
        .collect();
    assert!(rows.iter().all(|e| n(&e.instance, "premise_0_rank") == 1));
}

#[test]
fn admission_dependencies_use_provider_ranks_and_keep_theorems_and_opaque_values_opaque() {
    use vlean_cert::SlotKind;
    let mut env = env();
    let prop = env.store.sort(0);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    });
    let p = env.store.cnst(1, &[]);
    env.add(ConstInfo {
        name: 2,
        lparams: vec![],
        ty: p,
        kind: ConstKind::Axiom,
    });
    let proof = env.store.cnst(2, &[]);
    let mut r = Recording::new();
    let definition = ConstInfo {
        name: 3,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Def {
            value: p,
            hints: Hints::Abbrev,
        },
    };
    let q_def = r
        .admit_declaration(&mut env, definition, 3, opts())
        .unwrap();
    let d = env.store.cnst(3, &[]);
    let q_opaque = r
        .admit_declaration(
            &mut env,
            ConstInfo {
                name: 4,
                lparams: vec![],
                ty: d,
                kind: ConstKind::Opaque { value: proof },
            },
            4,
            opts(),
        )
        .unwrap();
    let q_thm = r
        .admit_declaration(
            &mut env,
            ConstInfo {
                name: 5,
                lparams: vec![],
                ty: d,
                kind: ConstKind::Thm { value: proof },
            },
            5,
            opts(),
        )
        .unwrap();
    assert!(q_def < q_opaque && q_opaque < q_thm);
    for (name, source, rank) in [(6, 4, q_opaque), (7, 5, q_thm)] {
        let value = env.store.cnst(source, &[]);
        let start = r.rules().len();
        let q = r
            .admit_declaration(
                &mut env,
                ConstInfo {
                    name,
                    lparams: vec![],
                    ty: d,
                    kind: ConstKind::Def {
                        value,
                        hints: Hints::Abbrev,
                    },
                },
                name as u64,
                opts(),
            )
            .unwrap();
        assert!(q > rank);
        assert!(r.rules()[start..]
            .iter()
            .any(|e| e.instance.rule == "check-const"
                && n(&e.instance, "c") == source as u64
                && n(&e.instance, "premise_0_rank") == rank));
    }
    assert_eq!(r.admissions()[&4].kind, SlotKind::Opaque);
    assert_eq!(r.admissions()[&5].kind, SlotKind::Theorem);
    assert!(r.rules().iter().any(|e| e.instance.rule == "red-delta"
        && n(&e.instance, "c") == 3
        && n(&e.instance, "premise_0_rank") == q_def
        && n(&e.instance, "premise_1_rank") == q_def));
    assert!(!r
        .rules()
        .iter()
        .any(|e| e.instance.rule == "red-delta" && [4, 5].contains(&n(&e.instance, "c"))));
    assert!(r.rules().iter().any(|e| e.instance.rule == "check-const"
        && n(&e.instance, "c") == 1
        && n(&e.instance, "premise_0_rank") == 0));
    assert!(!r.admissions().contains_key(&1));
    check_premises(&r);
}

#[test]
fn failed_admissions_publish_nothing_and_retry_uses_the_retained_batch_prefix() {
    let mut env = env();
    env.names = (0..64).map(|_| vlean_import::NameNode::Anon).collect();
    let prop = env.store.sort(0);
    let mut r = Recording::new();
    let prefix = ConstInfo {
        name: 1,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    };
    r.admit_declaration(&mut env, prefix.clone(), 1, opts())
        .unwrap();
    let before = r.clone();
    let count = env.consts.len();
    let self_ref = env.store.cnst(2, &[]);
    let forward_ref = env.store.cnst(4, &[]);
    for bad in [
        ConstInfo {
            name: 2,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Def {
                value: self_ref,
                hints: Hints::Abbrev,
            },
        },
        ConstInfo {
            name: 3,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Def {
                value: forward_ref,
                hints: Hints::Abbrev,
            },
        },
        ConstInfo {
            name: 5,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Def {
                value: prop,
                hints: Hints::Abbrev,
            },
        },
        prefix,
    ] {
        let name = bad.name;
        assert!(r
            .admit_declaration(&mut env, bad, name as u64, opts())
            .is_err());
        assert_eq!(r, before);
        assert_eq!(env.consts.len(), count);
        if name != 1 {
            assert!(env.get(name).is_none());
        }
    }
    r.admit_declaration(
        &mut env,
        ConstInfo {
            name: 4,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        },
        4,
        opts(),
    )
    .unwrap();
    let q = r
        .admit_declaration(
            &mut env,
            ConstInfo {
                name: 3,
                lparams: vec![],
                ty: prop,
                kind: ConstKind::Def {
                    value: forward_ref,
                    hints: Hints::Abbrev,
                },
            },
            3,
            opts(),
        )
        .unwrap();
    assert!(q > r.admissions()[&4].rank);
    check_premises(&r);
    // A changed environment interface cannot borrow an earlier admission rank.
    let one = env.store.levels.one();
    let changed = env.store.sort(one);
    env.consts.get_mut(&4).unwrap().ty = changed;
    let before = r.clone();
    let value = env.store.cnst(4, &[]);
    let bad = ConstInfo {
        name: 6,
        lparams: vec![],
        ty: changed,
        kind: ConstKind::Def {
            value,
            hints: Hints::Abbrev,
        },
    };
    assert!(r
        .admit_declaration(&mut env, bad, 6, opts())
        .unwrap_err()
        .0
        .contains("interface changed"));
    assert_eq!(r, before);
    assert!(env.get(6).is_none());
}

#[test]
fn polymorphic_admissions_preserve_scopes_and_nonzero_constant_ranks() {
    let mut env = env();
    let u = env.store.levels.param(10);
    let v = env.store.levels.param(20);
    let ty_u = env.store.sort(u);
    let ty_v = env.store.sort(v);
    let mut r = Recording::new();
    let first = r
        .admit_declaration(
            &mut env,
            ConstInfo {
                name: 1,
                lparams: vec![10],
                ty: ty_u,
                kind: ConstKind::Axiom,
            },
            1,
            opts(),
        )
        .unwrap();
    let value = env.store.cnst(1, &[v]);
    let second = r
        .admit_declaration(
            &mut env,
            ConstInfo {
                name: 2,
                lparams: vec![20],
                ty: ty_v,
                kind: ConstKind::Def {
                    value,
                    hints: Hints::Abbrev,
                },
            },
            2,
            opts(),
        )
        .unwrap();
    assert!(second > first);
    assert_eq!(r.admissions()[&2].lparams, vec![20]);
    let row = r
        .rules()
        .iter()
        .find(|e| e.instance.rule == "adm-def")
        .unwrap();
    assert_eq!(row.scope, vec![20]);
    assert!(r.rules().iter().any(|e| e.instance.rule == "check-const"
        && n(&e.instance, "c") == 1
        && n(&e.instance, "premise_0_rank") == first
        && e.source_scope == Some(vec![10])));
    let prop = env.store.sort(0);
    let value = env.store.cnst(2, &[0]);
    r.admit_declaration(
        &mut env,
        ConstInfo {
            name: 3,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Def {
                value,
                hints: Hints::Abbrev,
            },
        },
        3,
        opts(),
    )
    .unwrap();
    check_premises(&r);
}

#[test]
fn admission_rejects_arena_rollback_even_after_lengths_have_regrown() {
    let mut env = env();
    let prop = env.store.sort(0);
    let b0 = env.store.bvar(0);
    let ty = env.store.pi(prop, prop);
    let value = env.store.lam(prop, b0);
    let exported = env.store.checkpoint();
    let mut r = Recording::new();
    r.admit_declaration(
        &mut env,
        ConstInfo {
            name: 1,
            lparams: vec![],
            ty,
            kind: ConstKind::Def {
                value,
                hints: Hints::Abbrev,
            },
        },
        1,
        opts(),
    )
    .unwrap();
    let (nodes, locals, levels) = (
        env.store.len(),
        env.store.lctx.len(),
        env.store.levels.checkpoint(),
    );
    assert!(locals > 0);
    env.store.rollback(exported);
    while env.store.lctx.len() < locals {
        env.store.mk_fvar(prop, None);
    }
    let mut i = 100_000;
    while env.store.len() < nodes {
        env.store.bvar(i);
        i += 1;
    }
    while env.store.levels.checkpoint() < levels {
        env.store.levels.param(i);
        i += 1;
    }
    assert!(
        env.store.len() >= nodes
            && env.store.lctx.len() >= locals
            && env.store.levels.checkpoint() >= levels
    );
    let before = r.clone();
    let c = ConstInfo {
        name: 2,
        lparams: vec![],
        ty: prop,
        kind: ConstKind::Axiom,
    };
    assert!(r
        .admit_declaration(&mut env, c, 2, opts())
        .unwrap_err()
        .0
        .contains("arena"));
    assert_eq!(r, before);
    assert!(env.get(2).is_none());
}

#[test]
fn admission_rejects_level_arena_rollback_and_replacement() {
    for replace in [false, true] {
        let mut env = env();
        let prop = env.store.sort(0);
        let original_levels = env.store.levels.checkpoint();
        let mut r = Recording::new();
        r.admit_declaration(
            &mut env,
            ConstInfo {
                name: 1,
                lparams: vec![],
                ty: prop,
                kind: ConstKind::Axiom,
            },
            1,
            opts(),
        )
        .unwrap();
        let count = env.store.levels.checkpoint();
        assert!(count > original_levels);
        if replace {
            env.store.levels = vlean_trace::level::Levels::new();
        } else {
            env.store.levels.rollback(original_levels);
        }
        let mut i = 1000;
        while env.store.levels.checkpoint() < count {
            env.store.levels.param(i);
            i += 1;
        }
        let before = r.clone();
        assert!(r
            .admit_declaration(
                &mut env,
                ConstInfo {
                    name: 2,
                    lparams: vec![],
                    ty: prop,
                    kind: ConstKind::Axiom
                },
                2,
                opts()
            )
            .unwrap_err()
            .0
            .contains("arena"));
        assert_eq!(r, before);
        assert!(env.get(2).is_none());
    }
}

#[test]
fn admission_retention_allows_growth_and_noop_rollback_but_rejects_store_replacement() {
    let mut env = env();
    let prop = env.store.sort(0);
    let mut r = Recording::new();
    r.admit_declaration(
        &mut env,
        ConstInfo {
            name: 1,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        },
        1,
        opts(),
    )
    .unwrap();
    let noop = env.store.checkpoint();
    env.store.rollback(noop);
    r.admit_declaration(
        &mut env,
        ConstInfo {
            name: 2,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        },
        2,
        opts(),
    )
    .unwrap();
    env.store.mk_fvar(prop, None);
    env.store.levels.param(77);
    r.admit_declaration(
        &mut env,
        ConstInfo {
            name: 3,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        },
        3,
        opts(),
    )
    .unwrap();
    check_premises(&r);
    env.store = Store::new();
    let prop = env.store.sort(0);
    let before = r.clone();
    assert!(r
        .admit_declaration(
            &mut env,
            ConstInfo {
                name: 4,
                lparams: vec![],
                ty: prop,
                kind: ConstKind::Axiom
            },
            4,
            opts()
        )
        .unwrap_err()
        .0
        .contains("arena"));
    assert_eq!(r, before);
    assert!(env.get(4).is_none());
}

#[test]
fn inference_returns_port_type_but_records_literal_pi_universes() {
    let mut env = env();
    let prop = env.store.sort(0);
    let one = env.store.levels.succ(0);
    let ty = env.store.sort(one);
    let inner = env.store.pi(prop, ty);
    let term = env.store.pi(ty, inner);
    let expected = TypeChecker::new(&mut env, opts())
        .infer_type_core(term, false)
        .unwrap();
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert_eq!(tc.infer_type_core(term, false).unwrap(), expected);
    let r = tc.recording().unwrap();
    check_premises(r);
    let row = r
        .rules()
        .iter()
        .rev()
        .find(|r| r.instance.rule == "check-pi")
        .unwrap();
    let row = &row.instance;
    let u = n(row, "u") as u32;
    let v = n(row, "v") as u32;
    let imax = n(row, "imax_uv") as u32;
    assert_eq!(tc.env.store.levels.node(imax), LevelNode::IMax(u, v));
    assert_eq!(
        tc.env.store.node(n(row, "T") as u32),
        vlean_trace::expr::ExprNode::Sort(imax)
    );
    assert_ne!(n(row, "T"), expected as u64);
}

#[test]
fn lazy_equal_heads_preserve_arguments_and_oracle_counters() {
    let mut env = env();
    let prop = env.store.sort(0);
    let one = env.store.levels.succ(0);
    let sort_one = env.store.sort(one);
    let zero_max = env.store.levels.mk(LevelNode::Max(0, 0));
    let equivalent = env.store.sort(zero_max);
    let b0 = env.store.bvar(0);
    let body = env.store.lam(sort_one, b0);
    let ty = env.store.pi(sort_one, sort_one);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty,
        kind: ConstKind::Def {
            value: body,
            hints: Hints::Regular(1),
        },
    });
    let f = env.store.cnst(1, &[]);
    let a = env.store.app(f, prop);
    let b = env.store.app(f, equivalent);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert!(tc.is_def_eq(a, b).unwrap());
    assert_eq!(tc.stats.counts.get("delta").copied().unwrap_or(0), 0);
    let r = tc.recording().unwrap();
    assert!(!names(r).contains("red-delta"));
    let row = &r.rules().last().unwrap().instance;
    assert_eq!(row.rule, "defeq-app");
    assert_eq!(n(row, "a"), a as u64);
    assert_eq!(n(row, "b"), b as u64);
    assert_eq!(n(row, "f"), f as u64);
    assert_eq!(n(row, "g"), f as u64);
    assert_eq!(n(row, "x"), prop as u64);
    assert_eq!(n(row, "y"), equivalent as u64);
    assert!(!row.fields.contains_key("premise_0_rank"));
    check_premises(r);
    tc.env.add(ConstInfo {
        name: 2,
        lparams: vec![10],
        ty,
        kind: ConstKind::Def {
            value: body,
            hints: Hints::Regular(1),
        },
    });
    let f = tc.env.store.cnst(2, &[0]);
    let g = tc.env.store.cnst(2, &[zero_max]);
    let a = tc.env.store.app(f, prop);
    let b = tc.env.store.app(g, equivalent);
    assert!(tc.is_def_eq(a, b).unwrap());
    let r = tc.recording().unwrap();
    assert!(!names(r).contains("red-delta"));
    assert!(names(r).contains("defeq-const"));
    let row = &r.rules().last().unwrap().instance;
    assert_eq!(row.rule, "defeq-app");
    assert_eq!(n(row, "f"), f as u64);
    assert_eq!(n(row, "g"), g as u64);
    assert!(row.fields.contains_key("premise_0_rank"));
    check_premises(r);
}

#[test]
fn full_reduction_lifts_one_delta_through_the_complete_application() {
    let mut env = env();
    let one = env.store.levels.succ(0);
    let ty = env.store.sort(one);
    let prop = env.store.sort(0);
    let b1 = env.store.bvar(1);
    let inner = env.store.lam(ty, b1);
    let value = env.store.lam(ty, inner);
    let result_ty = env.store.pi(ty, ty);
    let function_ty = env.store.pi(ty, result_ty);
    env.add(ConstInfo {
        name: 1,
        lparams: vec![],
        ty: function_ty,
        kind: ConstKind::Def {
            value,
            hints: Hints::Regular(1),
        },
    });
    let f = env.store.cnst(1, &[]);
    let partial = env.store.app(f, prop);
    let e = env.store.app(partial, prop);
    let lifted = env.store.app(value, prop);
    let entire = env.store.app(lifted, prop);
    let mut tc = TypeChecker::new_recording(&mut env, opts());
    assert_eq!(tc.whnf(e).unwrap(), prop);
    let r = tc.recording().unwrap();
    let event = r
        .rules()
        .iter()
        .find(|r| r.instance.rule == "red-app" && n(&r.instance, "e") == e as u64)
        .unwrap();
    assert_eq!(n(&event.instance, "f"), partial as u64);
    assert_eq!(n(&event.instance, "f_prime"), lifted as u64);
    assert_eq!(n(&event.instance, "e_prime"), entire as u64);
    check_premises(r);
}

#[test]
fn power_and_left_shift_refuse_at_the_pinned_numeral_limits() {
    for (op, base, amount, message) in [
        ("pow", 2u32, 16_777_217u64, "Nat.pow result too large"),
        (
            "pow",
            1,
            1 << 32,
            "Nat.pow exponent does not fit in 32 bits",
        ),
        (
            "shiftLeft",
            1,
            (1 << 30) - 64,
            "Nat.shiftLeft result too large",
        ),
        (
            "shiftLeft",
            1,
            1 << 32,
            "Nat.shiftLeft amount does not fit in 32 bits",
        ),
    ] {
        let mut env = env();
        env.prims.nat_ops.insert(1, op);
        let head = env.store.cnst(1, &[]);
        let a = env.store.nat_lit(base.into());
        let b = env.store.nat_lit(amount.into());
        let f = env.store.app(head, a);
        let e = env.store.app(f, b);
        let err = TypeChecker::new(&mut env, opts()).whnf(e).unwrap_err();
        assert_eq!(err.0, message);
    }
}
