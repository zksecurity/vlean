//! Regression witnesses for typing and reduction in exported declarations.
use std::io::Cursor;
mod support;
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
    tc::Options,
};
const INPUT: &str = include_str!("../../../tests/lean/InitRecorderFailures.ndjson");
#[test]
fn official_port_accepts_the_recorder_regression_fixture() {
    let (mut env, ds) = env::load(Cursor::new(INPUT)).unwrap();
    let report = vlean_trace::check_all(
        &mut env,
        ds,
        Options {
            unfold_theorems: false,
        },
    );
    assert!(report.failed.is_empty(), "{:?}", report.failed);
    assert!(report.needs_theorem_unfold.is_empty());
}
fn must_emit(name: &str) {
    must_emit_from(INPUT, name);
}
fn must_emit_from(input: &str, name: &str) {
    let (env, ds, mut source) = env::load_with_import(Cursor::new(input)).unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let cert =
        emit_selected(env, ds, boundary, &[name.into()]).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(cert.exports.len(), 1);
    support::check_ranked_premises(&cert);
}
#[test]
fn or_else_rec_on() {
    must_emit("OrElse.recOn")
}
#[test]
fn h_and_no_confusion_type() {
    must_emit("HAnd.noConfusionType")
}
#[test]
fn rci_size_eq_1() {
    must_emit("Std.Rci.size.eq_1")
}
#[test]
fn compare_lex_eq_1() {
    must_emit("compareLex.eq_1")
}

#[test]
fn nested_sort_under_binder() {
    use vlean_trace::{expr::Store, tc::TypeChecker};
    let mut env = env::Env {
        store: Store::new(),
        consts: Default::default(),
        names: vec![],
        prims: Default::default(),
        quot_initialized: false,
    };
    let u = env.store.levels.param(10);
    let u1 = env.store.levels.param(11);
    let su = env.store.levels.succ(u);
    let sort_su = env.store.sort(su);
    let sort_u1 = env.store.sort(u1);
    let prop = env.store.sort(0);
    let a2 = env.store.bvar(2);
    let d = env.store.pi(prop, a2);
    let b1 = env.store.bvar(1);
    let b = env.store.pi(d, b1);
    let inner = env.store.lam(sort_u1, b);
    let e = env.store.lam(sort_su, inner);
    let opts = Options {
        unfold_theorems: false,
    };
    TypeChecker::new(&mut env, opts)
        .check(e, &[10, 11])
        .unwrap();
    TypeChecker::new_recording(&mut env, opts)
        .check(e, &[10, 11])
        .unwrap();
}

#[test]
fn vector_attach_mk_uses_an_alternate_base_derivation() {
    must_emit_from(
        include_str!("../../../tests/lean/VectorAttach.ndjson"),
        "Vector.attach_mk",
    );
}

#[test]
fn projection_comparison_keeps_match_folded() {
    let (env, ds, mut source) = env::load_with_import(Cursor::new(include_str!(
        "../../../tests/lean/FoldedProjection.ndjson"
    )))
    .unwrap();
    let boundary = Boundary::from_export(&env, &ds, &mut source).unwrap();
    let cert = emit_selected(env, ds, boundary, &["projection_keeps_match_folded".into()]).unwrap();
    assert_eq!(vlean_refcheck::check(&cert).unwrap().exports.len(), 1);
}
