use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};
use vlean_trace::{
    check_all, check_all_with_fragment_report,
    env::{ConstInfo, ConstKind, Declaration, Env, Hints, Prims, QuotKind, RecRule},
    expr::{ExprNode, Store, E},
    fragment::{FragmentReport, FragmentStatus as Status, UnsupportedStep as Step},
    tc::{Options, TypeChecker},
};
fn crate_env() -> Env {
    Env {
        store: Store::new(),
        consts: Default::default(),
        names: (0..64)
            .map(|i| {
                if i == 0 {
                    vlean_import::NameNode::Anon
                } else {
                    vlean_import::NameNode::Str(0, format!("c{i}"))
                }
            })
            .collect(),
        prims: Prims::default(),
        quot_initialized: false,
        types_with_mdata: Default::default(),
    }
}
fn opts() -> Options {
    Options {
        unfold_theorems: false,
    }
}
fn ax(env: &mut Env, name: u32, ty: E) {
    env.add(ConstInfo {
        name,
        lparams: vec![],
        ty,
        kind: ConstKind::Axiom,
    });
}
fn def(name: u32, ty: E, value: E) -> Declaration {
    Declaration::Simple(ConstInfo {
        name,
        lparams: vec![],
        ty,
        kind: ConstKind::Def {
            value,
            hints: Hints::Abbrev,
        },
    })
}
fn literals() -> (Env, Vec<Declaration>) {
    let mut env = crate_env();
    let prop = env.store.sort(0);
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    ax(&mut env, 1, type_);
    ax(&mut env, 2, type_);
    env.prims.nat = Some(1);
    env.prims.string = Some(2);
    let nat = env.store.cnst(1, &[]);
    let string = env.store.cnst(2, &[]);
    ax(&mut env, 3, nat);
    let imported = env.store.cnst(3, &[]);
    let n = env.store.nat_lit(7u32.into());
    let s = env.store.str_lit("hello".into());
    let decls = vec![
        def(10, nat, n),
        def(11, string, s),
        Declaration::Simple(ConstInfo {
            name: 12,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        }),
        def(13, nat, s),
        def(14, nat, imported),
    ];
    (env, decls)
}
#[test]
fn per_declaration_counts_do_not_change_kernel_results_or_bleed_across_declarations() {
    let (mut env, ds) = literals();
    let ordinary = check_all(&mut env, ds, opts());
    assert!(ordinary.fragment.is_none());
    let (mut env, ds) = literals();
    let observed = check_all_with_fragment_report(&mut env, ds, opts());
    assert_eq!(ordinary.checked, observed.checked);
    assert_eq!(ordinary.failed, observed.failed);
    assert_eq!(ordinary.stats.counts, observed.stats.counts);
    let report = observed.fragment.unwrap();
    assert_eq!(report.version, 0);
    assert_eq!(report.declarations.len(), 5);
    assert_eq!(
        report.declarations[0].steps,
        BTreeMap::from([(Step::NatLiteral, 1)])
    );
    assert_eq!(
        report.declarations[1].steps,
        BTreeMap::from([(Step::StringLiteral, 1)])
    );
    assert_eq!(report.declarations[2].status, Status::Candidate);
    assert!(report.declarations[2].steps.is_empty());
    assert_eq!(report.declarations[3].status, Status::Rejected);
    assert!(report.declarations[3].error.is_some());
    assert_eq!(report.declarations[4].status, Status::Candidate);
    assert!(report.declarations[4].steps.is_empty());
    assert_eq!(report.count(Status::Unsupported), 2);
    assert_eq!(report.count(Status::Rejected), 1);
    let bytes = serde_json::to_vec_pretty(&report).unwrap();
    let decoded: FragmentReport = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(decoded, report);
    assert_eq!(serde_json::to_vec_pretty(&decoded).unwrap(), bytes);
}

#[test]
fn candidates_can_have_excluded_nodes_and_unsupported_dependencies() {
    for string in [false, true] {
        let (mut env, _) = literals();
        let prop = env.store.sort(0);
        let ty = env.store.cnst(if string { 2 } else { 1 }, &[]);
        let lit = if string {
            env.store.str_lit("hi".into())
        } else {
            env.store.nat_lit(7u32.into())
        };
        let fn_ty = env.store.pi(ty, ty);
        ax(&mut env, 6, fn_ty);
        let f = env.store.cnst(6, &[]);
        let applied = env.store.app(f, lit);
        let family_ty = env.store.pi(ty, prop);
        ax(&mut env, 7, family_ty);
        let family = env.store.cnst(7, &[]);
        let premise = env.store.app(family, applied);
        ax(&mut env, 8, premise);
        let proof = env.store.cnst(8, &[]);
        let c = env.store.cnst(10, &[]);
        let conclusion = env.store.app(family, c);
        let ds = vec![
            def(10, ty, applied),
            Declaration::Simple(ConstInfo {
                name: 11,
                lparams: vec![],
                ty: conclusion,
                kind: ConstKind::Thm { value: proof },
            }),
        ];
        let report = check_all_with_fragment_report(&mut env, ds, opts());
        assert!(report.failed.is_empty(), "{:?}", report.failed);
        let ds = report.fragment.unwrap().declarations;
        assert_eq!(ds[0].status, Status::Unsupported);
        // Delta followed by pointer equality does not execute a literal operation.
        // Labels deliberately describe local execution, not node/dependency closure.
        assert_eq!(ds[1].status, Status::Candidate);
        assert!(ds[1].steps.is_empty());
    }
}
fn structure() -> (Env, E, E, E) {
    let mut env = crate_env();
    let prop = env.store.sort(0);
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    ax(&mut env, 1, prop);
    let p = env.store.cnst(1, &[]);
    ax(&mut env, 2, p);
    let proof = env.store.cnst(2, &[]);
    let s = env.store.cnst(3, &[]);
    let ctor_ty = env.store.pi(prop, s);
    env.add(ConstInfo {
        name: 3,
        lparams: vec![],
        ty: type_,
        kind: ConstKind::Induct {
            num_params: 0,
            num_indices: 0,
            all: vec![3],
            ctors: vec![4],
            is_rec: false,
            num_nested: 0,
        },
    });
    env.add(ConstInfo {
        name: 4,
        lparams: vec![],
        ty: ctor_ty,
        kind: ConstKind::Ctor {
            induct: 3,
            cidx: 0,
            num_params: 0,
            num_fields: 1,
        },
    });
    let ctor = env.store.cnst(4, &[]);
    let major = env.store.app(ctor, p);
    (env, p, proof, major)
}
#[test]
fn projection_typing_and_iota_reduction_are_observed_from_execution() {
    let (mut env, p, proof, major) = structure();
    let prop = env.store.sort(0);
    let projection = env.store.mk(ExprNode::Proj(3, 0, major));
    // Imported recursor metadata drives the port's reduction; this fixture tests
    // kernel execution instrumentation, not admission of the imported block.
    let b0 = env.store.bvar(0);
    let rhs = env.store.lam(prop, b0);
    let s = env.store.cnst(3, &[]);
    let rec_ty = env.store.pi(s, prop);
    env.add(ConstInfo {
        name: 5,
        lparams: vec![],
        ty: rec_ty,
        kind: ConstKind::Rec {
            all: vec![3],
            num_params: 0,
            num_indices: 0,
            num_motives: 0,
            num_minors: 0,
            rules: vec![RecRule {
                ctor: 4,
                nfields: 1,
                rhs,
            }],
            k: false,
        },
    });
    let rec = env.store.cnst(5, &[]);
    let rec_app = env.store.app(rec, major);
    let ds = vec![def(10, prop, projection), def(11, rec_app, proof)];
    let report = check_all_with_fragment_report(&mut env, ds, opts());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    let ds = &report.fragment.unwrap().declarations;
    assert_eq!(ds[0].status, Status::Unsupported);
    assert_eq!(ds[0].steps[&Step::Projection], 1);
    assert_eq!(ds[1].status, Status::Unsupported);
    assert_eq!(ds[1].steps[&Step::Iota], 1);
    assert!(ds.iter().all(|d| d.error.is_none()));
    let mut tc = TypeChecker::new(&mut env, opts());
    assert_eq!(tc.whnf(projection).unwrap(), p);
    assert_eq!(tc.stats.counts["proj"], 1);
    assert!(!tc.stats.counts.contains_key("infer_projection"));
    assert_eq!(tc.stats.unsupported_steps()[&Step::Projection], 1);
}
fn quotient_cases() -> (Env, Vec<Declaration>) {
    let source = include_bytes!("../../../tests/lean/QuotientCases.ndjson");
    vlean_trace::env::load(&source[..]).unwrap()
}

fn simple_name(env: &Env, d: &Declaration) -> Option<String> {
    match d {
        Declaration::Simple(c) => Some(env.name_string(c.name)),
        Declaration::Inductive { .. } => None,
    }
}

#[test]
fn quotient_reduction_and_quotient_admission_have_a_distinct_category() {
    let (mut env, decls) = quotient_cases();
    let report = check_all_with_fragment_report(&mut env, decls, opts());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    let ds = &report.fragment.unwrap().declarations;
    for name in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "quotLiftTail"] {
        let d = ds.iter().find(|d| d.name == name).unwrap();
        assert_eq!(d.steps[&Step::Quotient], 1, "{name}");
        assert_eq!(d.status, Status::Unsupported, "{name}");
    }
}

/// `Quot.lift` without the hypothesis that `f` respects `r`, as declaration `i` of
/// `QuotientCases` with `kind`: `{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (α → β) →
/// @Quot.{u} α r → β`.
fn lift_without_hypothesis(kind: Option<ConstKind>) -> (Env, Vec<Declaration>) {
    let (mut env, mut decls) = quotient_cases();
    let i = decls
        .iter()
        .position(|d| simple_name(&env, d).as_deref() == Some("Quot.lift"))
        .unwrap();
    let Declaration::Simple(lift) = decls[i].clone() else {
        unreachable!()
    };
    let (quot, st) = (env.prims.quot.unwrap(), &mut env.store);
    let u = st.levels.param(lift.lparams[0]);
    let v = st.levels.param(lift.lparams[1]);
    let (sort_u, sort_v, prop) = (st.sort(u), st.sort(v), st.sort(0));
    let (b0, b1, b2, b3) = (st.bvar(0), st.bvar(1), st.bvar(2), st.bvar(3));
    let quot_u = st.cnst(quot, &[u]);
    let quot_r = st.apps(quot_u, &[b3, b2]);
    let to_beta = st.pi(quot_r, b2);
    let f_ty = st.pi(b2, b1);
    let f = st.pi(f_ty, to_beta);
    let beta = st.pi(sort_v, f);
    let rel_tail = st.pi(b1, prop);
    let rel = st.pi(b0, rel_tail);
    let r = st.pi(rel, beta);
    let ty = st.pi(sort_u, r);
    assert_ne!(ty, lift.ty);
    decls[i] = Declaration::Simple(ConstInfo {
        ty,
        kind: kind.unwrap_or(lift.kind),
        ..lift
    });
    decls.truncate(i + 1);
    (env, decls)
}

/// `environment::add_quot` builds the quotient types itself. A well-typed `Quot.lift` without
/// the hypothesis that `f` respects `r` is accepted as an axiom but not as `Quot.lift`.
#[test]
fn quotient_constants_must_have_the_kernel_types() {
    let (mut env, decls) = lift_without_hypothesis(Some(ConstKind::Axiom));
    let report = check_all(&mut env, decls, opts());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    let (mut env, decls) = lift_without_hypothesis(None);
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        report.failed,
        [(
            "Quot.lift".to_string(),
            "quotient constant has an unexpected type".to_string()
        )]
    );
}

fn quotient_text() -> String {
    String::from_utf8(include_bytes!("../../../tests/lean/QuotientCases.ndjson").to_vec()).unwrap()
}

fn position(env: &Env, decls: &[Declaration], name: &str) -> usize {
    decls
        .iter()
        .position(|d| simple_name(env, d).as_deref() == Some(name))
        .unwrap()
}

fn simple(d: &Declaration) -> ConstInfo {
    let Declaration::Simple(c) = d else {
        panic!("expected a simple declaration")
    };
    c.clone()
}

fn failures(report: &vlean_trace::Report) -> Vec<(&str, &str)> {
    report
        .failed
        .iter()
        .map(|(n, e)| (n.as_str(), e.as_str()))
        .collect()
}

/// `Quot.lift` declared as an axiom never completes the quotient package, so quotient
/// reduction stays disabled and the theorem that needs it fails (`quotIndMajor` holds by proof
/// irrelevance alone).
#[test]
fn an_axiom_named_like_a_quotient_constant_does_not_enable_reduction() {
    let (mut env, decls) = lift_without_hypothesis(Some(ConstKind::Axiom));
    let report = check_all(&mut env, decls, opts());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    assert!(!env.quot_initialized);
    let (mut env, mut decls) = quotient_cases();
    let i = position(&env, &decls, "Quot.lift");
    decls[i] = Declaration::Simple(ConstInfo {
        kind: ConstKind::Axiom,
        ..simple(&decls[i])
    });
    let report = check_all(&mut env, decls, opts());
    assert!(!env.quot_initialized);
    assert_eq!(
        failures(&report).iter().map(|f| f.0).collect::<Vec<_>>(),
        ["quotLiftTail"]
    );
}

/// After the package, a declaration reusing a quotient name fails and does not replace the
/// checked member; before it, a reused name makes `Quot` fail, as `check_name` does.
#[test]
fn quotient_names_are_reserved() {
    let (mut env, mut decls) = quotient_cases();
    let i = position(&env, &decls, "Quot.ind");
    let ind = simple(&decls[i]);
    decls.truncate(i + 1);
    decls.push(Declaration::Simple(ConstInfo {
        kind: ConstKind::Axiom,
        ..ind.clone()
    }));
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        failures(&report),
        [("Quot.ind", "already declared: 'Quot.ind'")]
    );
    assert_eq!(env.get(ind.name).unwrap().kind, ind.kind);
    assert!(env.quot_initialized);

    let (mut env, mut decls) = quotient_cases();
    let q = position(&env, &decls, "Quot");
    let mk = simple(&decls[position(&env, &decls, "Quot.mk")]);
    let prop = env.store.sort(0);
    decls.insert(
        q,
        Declaration::Simple(ConstInfo {
            name: mk.name,
            lparams: vec![],
            ty: prop,
            kind: ConstKind::Axiom,
        }),
    );
    decls.truncate(q + 2);
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        failures(&report),
        [("Quot", "quotient constant name already declared")]
    );
    assert!(!env.quot_initialized);
}

#[test]
fn quotient_constants_need_their_names_and_universe_parameters() {
    let (mut env, mut decls) = quotient_cases();
    let i = position(&env, &decls, "Quot.lift");
    let lift = simple(&decls[i]);
    decls[i] = Declaration::Simple(ConstInfo {
        lparams: lift.lparams.iter().rev().copied().collect(),
        ..lift
    });
    decls.truncate(i + 1);
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        failures(&report),
        [(
            "Quot.lift",
            "quotient constant has unexpected universe parameters"
        )]
    );

    let (mut env, mut decls) = quotient_cases();
    let i = position(&env, &decls, "wrongQuot");
    decls[i] = Declaration::Simple(ConstInfo {
        kind: ConstKind::Quot(QuotKind::Type),
        ..simple(&decls[i])
    });
    decls.truncate(i + 1);
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        failures(&report),
        [("wrongQuot", "quotient constant has an unexpected name")]
    );
}

/// `check_eq_type` runs first: without `Eq` the package is refused.
#[test]
fn quotient_constants_need_eq() {
    let (mut env, mut decls) = quotient_cases();
    let eq = env.prims.eq.unwrap();
    decls.retain(|d| match d {
        Declaration::Inductive { types, .. } => types.iter().all(|t| t.name != eq),
        Declaration::Simple(_) => true,
    });
    let i = position(&env, &decls, "Quot");
    decls.truncate(i + 1);
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        failures(&report),
        [(
            "Quot",
            "failed to initialize quot module, environment does not have 'Eq' type"
        )]
    );
}

/// The kernel's expression equality compares `mdata`, which the loader erases.
#[test]
fn a_quotient_type_with_mdata_is_not_the_kernel_type() {
    let text = quotient_text().replace(
        "{\"quot\":{\"kind\":\"type\",\"levelParams\":[6],\"name\":27,\"type\":83}}",
        "{\"ie\":100000,\"mdata\":{\"expr\":83,\"data\":{}}}\n\
         {\"quot\":{\"kind\":\"type\",\"levelParams\":[6],\"name\":27,\"type\":100000}}",
    );
    let (mut env, mut decls) = vlean_trace::env::load(text.as_bytes()).unwrap();
    let i = position(&env, &decls, "Quot");
    decls.truncate(i + 1);
    let report = check_all(&mut env, decls, opts());
    assert_eq!(
        failures(&report),
        [("Quot", "quotient constant has an unexpected type")]
    );
}

#[test]
fn unknown_quotient_kinds_are_load_errors() {
    let text = quotient_text().replace("\"kind\":\"ind\"", "\"kind\":\"other\"");
    let error = vlean_trace::env::load(text.as_bytes()).err().unwrap();
    assert!(error.ends_with("unknown quotient kind other"), "{error}");
}

#[test]
fn successful_theorem_retry_supplies_the_counts_instead_of_the_failed_opaque_attempt() {
    let mut env = crate_env();
    let prop = env.store.sort(0);
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    ax(&mut env, 1, prop);
    let p = env.store.cnst(1, &[]);
    // Synthetic imported theorem returning a type exercises the retry policy.
    // Imports are not admitted here; this is not claimed as a valid Lean theorem.
    env.add(ConstInfo {
        name: 2,
        lparams: vec![],
        ty: type_,
        kind: ConstKind::Thm { value: prop },
    });
    let t = env.store.cnst(2, &[]);
    let Declaration::Simple(decl) = def(10, t, p) else {
        unreachable!()
    };
    let expected_stats = {
        let mut tc = TypeChecker::new(
            &mut env,
            Options {
                unfold_theorems: true,
            },
        );
        tc.check_simple(&decl).unwrap();
        tc.stats
    };
    let report = check_all_with_fragment_report(&mut env, vec![Declaration::Simple(decl)], opts());
    assert!(report.failed.is_empty());
    assert_eq!(report.needs_theorem_unfold, vec!["c10"]);
    let ds = &report.fragment.unwrap().declarations;
    assert_eq!(ds[0].status, Status::Unsupported);
    assert!(ds[0].steps[&Step::TheoremUnfolding] > 0);
    assert_eq!(
        report.stats.theorem_unfolds,
        ds[0].steps[&Step::TheoremUnfolding]
    );
    assert_eq!(report.stats.counts, expected_stats.counts);
    assert_eq!(report.stats.theorem_unfolds, expected_stats.theorem_unfolds);

    // Both attempts fail; retain exactly the opaque attempt's error and counters.
    let Declaration::Simple(bad) = def(11, t, prop) else {
        unreachable!()
    };
    let (original_error, original_stats) = {
        let mut tc = TypeChecker::new(&mut env, opts());
        let error = tc.check_simple(&bad).unwrap_err();
        (error, tc.stats)
    };
    {
        let mut tc = TypeChecker::new(
            &mut env,
            Options {
                unfold_theorems: true,
            },
        );
        assert!(tc.check_simple(&bad).is_err());
        assert!(tc.stats.theorem_unfolds > 0);
    }
    let report = check_all_with_fragment_report(&mut env, vec![Declaration::Simple(bad)], opts());
    assert_eq!(
        report.failed,
        vec![("c11".into(), original_error.0.clone())]
    );
    assert_eq!(report.stats.counts, original_stats.counts);
    assert_eq!(report.stats.theorem_unfolds, original_stats.theorem_unfolds);
    let d = &report.fragment.unwrap().declarations[0];
    assert_eq!(d.status, Status::Rejected);
    assert_eq!(d.error.as_deref(), Some(original_error.0.as_str()));
    assert_eq!(d.steps, original_stats.unsupported_steps());
}
#[test]
fn accelerated_nat_operations_are_observed_without_marking_plain_import_use() {
    let mut env = crate_env();
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    ax(&mut env, 1, type_);
    env.prims.nat = Some(1);
    let nat = env.store.cnst(1, &[]);
    let inner = env.store.pi(nat, nat);
    let ty = env.store.pi(nat, inner);
    ax(&mut env, 2, ty);
    env.prims.nat_ops.insert(2, "add");
    let a = env.store.nat_lit(2u32.into());
    let b = env.store.nat_lit(3u32.into());
    let add = env.store.cnst(2, &[]);
    let sum = env.store.apps(add, &[a, b]);
    let mut tc = TypeChecker::new(&mut env, opts());
    let out = tc.whnf(sum).unwrap();
    let five = tc.env.store.nat_lit(5u32.into());
    assert_eq!(tc.env.store.node(out), tc.env.store.node(five));
    assert_eq!(tc.stats.unsupported_steps()[&Step::NatOperation], 1);
}

#[test]
fn literal_expansion_and_nat_offset_comparison_counters_follow_execution() {
    let (mut env, _, _, _) = structure();
    let prop = env.store.sort(0);
    let s = env.store.cnst(3, &[]);
    ax(&mut env, 6, s);
    env.prims.nat = Some(3);
    env.prims.nat_zero = Some(6);
    env.prims.nat_succ = Some(4);
    let b0 = env.store.bvar(0);
    let rhs = env.store.lam(prop, b0);
    let rec_ty = env.store.pi(s, prop);
    // As in the iota fixture, synthetic imported metadata isolates reduction.
    env.add(ConstInfo {
        name: 5,
        lparams: vec![],
        ty: rec_ty,
        kind: ConstKind::Rec {
            all: vec![3],
            num_params: 0,
            num_indices: 0,
            num_motives: 0,
            num_minors: 0,
            rules: vec![RecRule {
                ctor: 4,
                nfields: 1,
                rhs,
            }],
            k: false,
        },
    });
    let rec = env.store.cnst(5, &[]);
    let one = env.store.nat_lit(1u32.into());
    let application = env.store.app(rec, one);
    let zero = env.store.nat_lit(0u32.into());
    let zero_ctor = env.store.cnst(6, &[]);
    {
        let mut tc = TypeChecker::new(&mut env, opts());
        assert_eq!(tc.whnf(application).unwrap(), zero);
        assert_eq!(tc.stats.counts["expand_nat_literal"], 1);
        assert!(tc.is_def_eq(zero, zero_ctor).unwrap());
        assert_eq!(tc.stats.counts["compare_nat_literal"], 1);
        assert!(tc.stats.unsupported_steps()[&Step::NatLiteral] >= 2);
    }

    env.prims.string_of_list = Some(4);
    env.prims.list_cons = Some(20);
    env.prims.list_nil = Some(21);
    env.prims.char = Some(22);
    env.prims.char_of_nat = Some(23);
    let string = env.store.str_lit("".into());
    let projection = env.store.mk(ExprNode::Proj(3, 0, string));
    let char_ty = env.store.cnst(22, &[]);
    let nil = env.store.cnst(21, &[0]);
    let expected = env.store.app(nil, char_ty);
    let mut tc = TypeChecker::new(&mut env, opts());
    assert_eq!(tc.whnf(projection).unwrap(), expected);
    assert_eq!(tc.stats.counts["expand_string_literal"], 1);
    assert_eq!(tc.stats.counts["proj"], 1);
    assert_eq!(tc.stats.unsupported_steps()[&Step::StringLiteral], 1);
}

#[test]
fn cli_writes_deterministic_report_and_keeps_kernel_failure_exit_status() {
    let path = std::env::temp_dir().join(format!("vlean-fragment-{}.json", std::process::id()));
    let fixture=concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"bad\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
        "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":0,\"safety\":\"safe\",\"hints\":\"abbrev\"}}\n");
    let mut child = Command::new(env!("CARGO_BIN_EXE_vlean-trace"))
        .args(["-", "--opaque-theorems", "--unsupported-report"])
        .arg(&path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(fixture.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = std::fs::read(&path).unwrap();
    std::fs::remove_file(&path).unwrap();
    let report: FragmentReport = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(report.declarations[0].name, "P");
    assert_eq!(report.declarations[0].status, Status::Candidate);
    assert_eq!(report.declarations[1].status, Status::Rejected);
    let invalid = Command::new(env!("CARGO_BIN_EXE_vlean-trace"))
        .args(["--unsupported-report", "--opaque-theorems"])
        .output()
        .unwrap();
    assert_eq!(invalid.status.code(), Some(2));

    for args in [
        vec!["--bogus"],
        vec!["a", "b"],
        vec!["--unsupported-report", "-"],
    ] {
        let invalid = Command::new(env!("CARGO_BIN_EXE_vlean-trace"))
            .args(args)
            .output()
            .unwrap();
        assert_eq!(invalid.status.code(), Some(2));
    }
    let missing = path.join("missing-parent").join("report.json");
    let invalid = Command::new(env!("CARGO_BIN_EXE_vlean-trace"))
        .arg("--unsupported-report")
        .arg(missing)
        // No valid export: report validation must happen before input loading.
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(invalid.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&invalid.stderr);
    assert!(stderr.contains("cannot write fragment report"), "{stderr}");
    assert!(!stderr.contains("loaded"));
    assert!(!stderr.contains("panicked"));

    // Pre-opening a report that aliases the input must not truncate the export.
    std::fs::write(&path, fixture).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_vlean-trace"))
        .arg(&path)
        .arg("--unsupported-report")
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1));
    let report: FragmentReport = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    assert_eq!(report.declarations.len(), 2);
    std::fs::remove_file(path).unwrap();

    #[cfg(target_os = "linux")]
    {
        let output = Command::new(env!("CARGO_BIN_EXE_vlean-trace"))
            .args(["--unsupported-report", "/dev/full"])
            .stdin(Stdio::null())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("cannot write fragment report"), "{stderr}");
        assert!(!stderr.contains("panicked"));
    }
}

#[test]
fn failed_inductive_block_members_retain_the_block_error() {
    let (mut env, _, _, _) = structure();
    let ds = vec![Declaration::Inductive {
        // Existing names force the block's duplicate-declaration error.
        types: vec![env.get(3).unwrap().clone()],
        ctors: vec![env.get(4).unwrap().clone()],
        recs: vec![],
    }];
    let report = check_all_with_fragment_report(&mut env, ds, opts());
    assert_eq!(report.failed.len(), 1);
    assert!(report.failed[0].1.contains("already declared"));
    let ds = report.fragment.unwrap().declarations;
    assert_eq!(ds.len(), 2);
    for d in ds {
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.error.as_ref(), Some(&report.failed[0].1));
        assert_eq!(d.steps, BTreeMap::from([(Step::InductiveAdmission, 1)]));
    }
}

#[test]
fn inductive_members_are_unsupported_and_false_nested_counts_are_rejected() {
    let mut env = crate_env();
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    env.names[4] = vlean_import::NameNode::Str(3, "rec".into());
    let empty = env.store.cnst(3, &[]);
    let u = env.store.levels.param(10);
    let sort_u = env.store.sort(u);
    let motive = env.store.pi(empty, sort_u);
    let b0 = env.store.bvar(0);
    let b1 = env.store.bvar(1);
    let app = env.store.app(b1, b0);
    let major = env.store.pi(empty, app);
    let rec_ty = env.store.pi(motive, major);
    let ty = ConstInfo {
        name: 3,
        lparams: vec![],
        ty: type_,
        kind: ConstKind::Induct {
            num_params: 0,
            num_indices: 0,
            all: vec![3],
            ctors: vec![],
            is_rec: false,
            num_nested: 0,
        },
    };
    let rec = ConstInfo {
        name: 4,
        lparams: vec![10],
        ty: rec_ty,
        kind: ConstKind::Rec {
            all: vec![3],
            num_params: 0,
            num_indices: 0,
            num_motives: 1,
            num_minors: 0,
            rules: vec![],
            k: false,
        },
    };
    let mut nested = ty.clone();
    nested.name = 5;
    if let ConstKind::Induct {
        num_nested, all, ..
    } = &mut nested.kind
    {
        *num_nested = 1;
        *all = vec![5];
    }
    let ds = vec![
        Declaration::Inductive {
            types: vec![ty],
            ctors: vec![],
            recs: vec![rec],
        },
        Declaration::Inductive {
            types: vec![nested],
            ctors: vec![],
            recs: vec![],
        },
    ];
    let report = check_all_with_fragment_report(&mut env, ds, opts());
    assert_eq!(report.failed.len(), 1);
    assert!(report.failed[0].1.contains("nested type count"));
    assert_eq!(report.checked_blocks, 1);
    assert_eq!(report.unchecked_blocks, 0);
    let ds = report.fragment.unwrap().declarations;
    assert_eq!(ds.len(), 3);
    assert_eq!(ds[0].name, "c3");
    assert_eq!(ds[1].name, "c3.rec");
    for d in &ds[..2] {
        assert_eq!(d.status, Status::Unsupported);
        assert_eq!(d.steps, BTreeMap::from([(Step::InductiveAdmission, 1)]));
    }
    assert_eq!(ds[2].status, Status::Rejected);
    assert_eq!(ds[2].steps, BTreeMap::from([(Step::InductiveAdmission, 1)]));
}

#[test]
fn structure_eta_and_unit_like_equality_are_reported_from_successful_checks() {
    let (mut env, _, _, _) = structure();
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    let s = env.store.cnst(3, &[]);
    ax(&mut env, 6, s);
    let x = env.store.cnst(6, &[]);
    let field = env.store.mk(ExprNode::Proj(3, 0, x));
    let mk = env.store.cnst(4, &[]);
    let eta = env.store.app(mk, field);
    let family_ty = env.store.pi(s, type_);
    ax(&mut env, 7, family_ty);
    let family = env.store.cnst(7, &[]);
    let left = env.store.app(family, x);
    let right = env.store.app(family, eta);
    ax(&mut env, 8, left);
    let value = env.store.cnst(8, &[]);
    let report = check_all_with_fragment_report(&mut env, vec![def(10, right, value)], opts());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    assert!(report.fragment.unwrap().declarations[0].steps[&Step::StructureEta] > 0);
    let mut env = crate_env();
    let one = env.store.levels.one();
    let type_ = env.store.sort(one);
    let unit = env.store.cnst(3, &[]);
    env.add(ConstInfo {
        name: 3,
        lparams: vec![],
        ty: type_,
        kind: ConstKind::Induct {
            num_params: 0,
            num_indices: 0,
            all: vec![3],
            ctors: vec![4],
            is_rec: false,
            num_nested: 0,
        },
    });
    env.add(ConstInfo {
        name: 4,
        lparams: vec![],
        ty: unit,
        kind: ConstKind::Ctor {
            induct: 3,
            cidx: 0,
            num_params: 0,
            num_fields: 0,
        },
    });
    ax(&mut env, 5, unit);
    ax(&mut env, 6, unit);
    let a = env.store.cnst(5, &[]);
    let b = env.store.cnst(6, &[]);
    let family_ty = env.store.pi(unit, type_);
    ax(&mut env, 7, family_ty);
    let family = env.store.cnst(7, &[]);
    let left = env.store.app(family, a);
    let right = env.store.app(family, b);
    ax(&mut env, 8, left);
    let value = env.store.cnst(8, &[]);
    let report = check_all_with_fragment_report(&mut env, vec![def(10, right, value)], opts());
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    assert!(report.fragment.unwrap().declarations[0].steps[&Step::UnitLike] > 0);
}
