use super::*;
use crate::env::{ConstInfo, ConstKind, Env, Hints};

fn declare(env: &mut Env, text: &str, ty: E, kind: ConstKind) -> E {
    let name = env.names.len() as N;
    env.names.push(vlean_import::NameNode::Str(0, text.into()));
    env.add(ConstInfo {
        name,
        lparams: vec![],
        ty,
        kind,
    });
    env.store.cnst(name, &[])
}

fn regular(value: E) -> ConstKind {
    ConstKind::Def {
        value,
        hints: Hints::Regular(1),
    }
}

// A pair stores a regular identity function and a second, independent field.
// The definition 'boxed' hides the constructor from cheap projection reduction.
struct Fixture {
    env: Env,
    pair_name: N,
    pair: E,
    ctor: E,
    ty: E,
    x: E,
    alias: E,
    id: E,
    boxed: E,
}

impl Fixture {
    fn new() -> Self {
        let mut env = crate::env::Env::default();
        let one = env.store.levels.one();
        let type_ = env.store.sort(one);
        let ty = declare(&mut env, "T", type_, ConstKind::Axiom);
        let x = declare(&mut env, "x", ty, ConstKind::Axiom);
        let alias = declare(&mut env, "alias", ty, regular(x));
        let function = env.store.pi(ty, ty);
        let var = env.store.bvar(0);
        let identity = env.store.lam(ty, var);
        let id = declare(&mut env, "id", function, regular(identity));
        let pair_name = env.names.len() as N;
        let pair = declare(
            &mut env,
            "Pair",
            type_,
            ConstKind::Induct {
                num_params: 0,
                num_indices: 0,
                all: vec![pair_name],
                ctors: vec![pair_name + 1],
                is_rec: false,
                num_nested: 0,
            },
        );
        let rest = env.store.pi(ty, pair);
        let ctor_ty = env.store.pi(function, rest);
        let ctor = declare(
            &mut env,
            "mk",
            ctor_ty,
            ConstKind::Ctor {
                induct: pair_name,
                cidx: 0,
                num_params: 0,
                num_fields: 2,
            },
        );
        let value = env.store.apps(ctor, &[id, x]);
        let boxed = declare(&mut env, "boxed", pair, regular(value));
        Self {
            env,
            pair_name,
            pair,
            ctor,
            ty,
            x,
            alias,
            id,
            boxed,
        }
    }

    fn field(&mut self, target: E) -> E {
        self.env.store.mk(ExprNode::Proj(self.pair_name, 0, target))
    }

    fn equality(&mut self, a: E, b: E) -> Recording {
        let mut tc = TypeChecker::new(&mut self.env, Default::default());
        assert!(tc.is_def_eq(a, b).unwrap());
        let mut r = Recording::new();
        r.defeq(&mut tc, a, b).unwrap();
        r
    }

    fn unfolded(&self, r: &Recording, text: &str) -> bool {
        r.rules().iter().any(|row| row.instance.rule == "red-delta"
            && matches!(row.instance.fields.get("c"), Some(Field::Integer(n)) if self.env.name_string(*n as N) == text))
    }
}

fn rows(r: &Recording, rule: &str) -> usize {
    r.rules()
        .iter()
        .filter(|row| row.instance.rule == rule)
        .count()
}

#[test]
fn projection_comparison_reaches_regular_head_without_unfolding_it() {
    let mut f = Fixture::new();
    let field = f.field(f.boxed);
    let lhs = f.env.store.app(field, f.x);
    let rhs = f.env.store.app(field, f.alias);
    let r = f.equality(lhs, rhs);
    assert!(f.unfolded(&r, "boxed"));
    assert!(f.unfolded(&r, "alias"));
    assert!(!f.unfolded(&r, "id"));
    assert!(rows(&r, "defeq-app") > 0);

    let direct = f.env.store.app(f.id, f.x);
    for (a, b) in [(direct, lhs), (lhs, direct)] {
        let r = f.equality(a, b);
        assert!(rows(&r, "red-proj") > 0);
        assert!(!f.unfolded(&r, "id"));
    }
}

#[test]
fn full_projection_mode_continues_through_beta_and_the_recording_hook() {
    let mut f = Fixture::new();
    let field = f.field(f.boxed);
    let var = f.env.store.bvar(0);
    let use_field = f.field(var);
    let lambda = f.env.store.lam(f.pair, use_field);
    let beta = f.env.store.app(lambda, f.boxed);
    let subject = f.env.store.app(beta, f.x);
    let cheap = f.env.store.app(field, f.x);
    let exposed = f.env.store.app(f.id, f.x);
    let mut tc = TypeChecker::new_recording(&mut f.env, Default::default());
    assert_eq!(tc.whnf_core(subject, false, true).unwrap(), cheap);
    assert_eq!(tc.whnf_core(subject, false, false).unwrap(), exposed);
    let r = tc.take_recording().unwrap();
    assert!(rows(&r, "red-proj") > 0);
    assert!(rows(&r, "red-beta") > 0);
    assert!(f.unfolded(&r, "boxed"));
    assert!(!f.unfolded(&r, "id"));
    let mut tc = TypeChecker::new(&mut f.env, Default::default());
    let mut r = Recording::new();
    for (mode, expected) in [
        (Reduction::CHEAP_PROJ, cheap),
        (Reduction::FULL_PROJ, exposed),
        (Reduction::Whnf, f.x),
    ] {
        assert_eq!(
            r.reduce_mode(&mut tc, subject, mode, &mut Refusal::Other)
                .unwrap()
                .0,
            expected
        );
    }
}

#[test]
fn matching_projections_compare_regular_subject_arguments_first() {
    let mut f = Fixture::new();
    let var = f.env.store.bvar(0);
    let body = f.env.store.apps(f.ctor, &[f.id, var]);
    let value = f.env.store.lam(f.ty, body);
    let wrap_ty = f.env.store.pi(f.ty, f.pair);
    let wrap = declare(&mut f.env, "wrap", wrap_ty, regular(value));
    let x = f.env.store.app(wrap, f.x);
    let y = f.env.store.app(wrap, f.alias);
    let a = f.field(x);
    let b = f.field(y);
    let r = f.equality(a, b);
    assert_eq!(rows(&r, "defeq-proj"), 1);
    assert!(rows(&r, "defeq-app") > 0);
    assert_eq!(rows(&r, "red-proj"), 0);
    assert!(!f.unfolded(&r, "wrap"));
}

#[test]
fn different_subjects_can_agree_on_just_the_selected_field() {
    let mut f = Fixture::new();
    let other = declare(&mut f.env, "other", f.ty, ConstKind::Axiom);
    let different = f.env.store.apps(f.ctor, &[f.id, other]);
    let second_box = declare(&mut f.env, "secondBox", f.pair, regular(different));
    let a = f.field(f.boxed);
    let b = f.field(second_box);
    let r = f.equality(a, b);
    assert_eq!(rows(&r, "red-proj"), 2);
    assert_eq!(rows(&r, "defeq-proj"), 0);
    assert!(!f.unfolded(&r, "id"));
}

#[test]
fn constructors_compare_arguments_before_structure_eta() {
    let mut f = Fixture::new();
    let a = f.env.store.apps(f.ctor, &[f.id, f.x]);
    let b = f.env.store.apps(f.ctor, &[f.id, f.alias]);
    let r = f.equality(a, b);
    assert!(rows(&r, "defeq-app") > 0);
    assert_eq!(rows(&r, "defeq-struct"), 0);
    assert_eq!(rows(&r, "red-proj"), 0);
}

#[test]
fn stuck_provider_follows_the_projection_scope_and_rollback() {
    let mut f = Fixture::new();
    let opaque = declare(&mut f.env, "opaque_pair", f.pair, ConstKind::Axiom);
    let projected = f.field(opaque);
    let mut tc = TypeChecker::new(&mut f.env, Default::default());
    let mut r = Recording::for_certificate();
    let mark = r.checkpoint();
    let provider = r.stuck(&mut tc, projected).unwrap();
    assert_eq!(provider.1, 1);
    let rows = r.rules().to_vec();
    assert!(!rows.is_empty());
    assert_eq!(r.stuck(&mut tc, projected).unwrap(), provider);
    assert_eq!(r.rules(), rows);
    let key = r.key("stuck", &[], [projected as u64]);
    assert!(r.memo.contains_key(&key));
    r.set_scope(vec![f.pair_name]);
    let other = r.key("stuck", &[], [projected as u64]);
    assert!(!r.memo.contains_key(&other));
    r.rollback(mark);
    assert!(!r.memo.contains_key(&key));
    assert_eq!(r.stuck(&mut tc, projected).unwrap(), provider);
    assert_eq!(r.rules(), rows);
}

#[test]
fn a_stuck_full_projection_preserves_the_subject_refusal() {
    let mut f = Fixture::new();
    let hidden = declare(
        &mut f.env,
        "hidden",
        f.pair,
        ConstKind::Thm { value: f.boxed },
    );
    let subject = f.field(hidden);
    let mut tc = TypeChecker::new(
        &mut f.env,
        crate::tc::Options {
            unfold_theorems: true,
        },
    );
    let mut r = Recording::new();
    let mut reason = Refusal::Other;
    assert_eq!(
        r.reduce_mode(&mut tc, subject, Reduction::FULL_PROJ, &mut reason)
            .unwrap(),
        (subject, None)
    );
    assert_eq!(reason, Refusal::TheoremUnfolding);
    assert!(r.rules().is_empty());
}

fn exported_fixture(bytes: &[u8]) -> Env {
    use crate::env::Declaration;
    let (mut env, declarations) = crate::env::load(bytes).unwrap();
    for d in declarations {
        match d {
            Declaration::Simple(c) => env.add(c),
            Declaration::Inductive { types, ctors, recs } => {
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    env
}

fn recorded_equality(env: &mut Env, a: E, b: E) -> Recording {
    let mut tc = TypeChecker::new(env, Default::default());
    assert!(tc.is_def_eq(a, b).unwrap());
    let mut r = Recording::new();
    r.defeq(&mut tc, a, b).unwrap();
    r
}

#[test]
fn bool_reflection_collects_the_closed_reduction_in_either_orientation() {
    let mut env = exported_fixture(include_bytes!(
        "../../../../tests/lean/NatArithmetic.ndjson"
    ));
    let truth = env.prims.bool_true.unwrap();
    let ty = env.get(truth).unwrap().ty;
    let t = env.store.cnst(truth, &[]);
    let inner = declare(&mut env, "inner", ty, regular(t));
    let outer = declare(&mut env, "outer", ty, regular(inner));
    for (a, b) in [(outer, t), (t, outer)] {
        let r = recorded_equality(&mut env, a, b);
        assert_eq!(rows(&r, "red-delta"), 2);
        assert_eq!(rows(&r, "defeq-red"), 1);
        let reduction = r
            .rules()
            .iter()
            .find(|e| e.instance.rule == "defeq-red")
            .unwrap();
        assert_eq!(
            reduction.instance.fields["a_prime"],
            Field::Integer(t.into())
        );
    }
}

#[test]
fn closed_arithmetic_precedes_delta_on_either_operand() {
    let mut env = exported_fixture(include_bytes!(
        "../../../../tests/lean/NatArithmetic.ndjson"
    ));
    let op = *env
        .prims
        .nat_ops
        .iter()
        .find(|(_, s)| **s == "sub")
        .unwrap()
        .0;
    let head = env.store.cnst(op, &[]);
    let x = env.store.nat_lit(11u32.into());
    let y = env.store.nat_lit(4u32.into());
    let result = env.store.nat_lit(7u32.into());
    let lhs = env.store.apps(head, &[x, y]);
    let nat = env.store.cnst(env.prims.nat.unwrap(), &[]);
    let alias = declare(&mut env, "seven", nat, regular(result));
    for (a, b) in [(lhs, alias), (alias, lhs)] {
        let r = recorded_equality(&mut env, a, b);
        let first = r
            .rules()
            .iter()
            .find(|e| e.instance.rule == "red-nat-sub" || e.instance.rule == "red-delta")
            .unwrap();
        assert_eq!(first.instance.rule, "red-nat-sub");
        assert_eq!(rows(&r, "red-delta"), 1);
    }
}

#[test]
fn explicit_string_endpoint_is_available_before_delta() {
    let mut env = exported_fixture(include_bytes!("../../../../tests/lean/Step6String.ndjson"));
    let literal = env.store.str_lit("é".into());
    let mut tc = TypeChecker::new(&mut env, Default::default());
    let endpoint = tc.string_lit_to_constructor(literal).unwrap();
    assert!(tc.is_delta(endpoint).is_some());
    for (a, b) in [(literal, endpoint), (endpoint, literal)] {
        let r = recorded_equality(&mut env, a, b);
        let witness = r
            .rules()
            .iter()
            .find(|e| e.instance.rule == "defeq-string")
            .unwrap();
        assert_eq!(witness.instance.fields["a"], Field::Integer(literal.into()));
        assert_eq!(
            witness.instance.fields["b"],
            Field::Integer(endpoint.into())
        );
        assert_eq!(
            r.rules().last().unwrap().instance.rule,
            if a == literal {
                "defeq-string"
            } else {
                "defeq-symm"
            }
        );
    }
}

#[test]
fn reaching_the_other_side_needs_no_reflexive_symmetry() {
    let mut f = Fixture::new();
    // Both definitions have the same unfolding priority. The left one
    // unfolds to the original right side, which also unfolds in this step.
    let outer = declare(&mut f.env, "outer", f.ty, regular(f.alias));
    let r = recorded_equality(&mut f.env, outer, f.alias);
    assert!(f.unfolded(&r, "outer") && f.unfolded(&r, "alias"));
    assert_eq!(rows(&r, "defeq-symm"), 0);
    let last = &r.rules().last().unwrap().instance;
    assert_eq!(last.fields["a"], Field::Integer(outer.into()));
    assert_eq!(last.fields["b"], Field::Integer(f.alias.into()));
    assert!(!last.fields.contains_key("premise_1_rank"));
}

#[test]
fn nested_applications_can_keep_an_abbreviation_folded() {
    let mut f = Fixture::new();
    let ty = f.env.store.pi(f.ty, f.ty);
    let outer = declare(
        &mut f.env,
        "outer",
        ty,
        ConstKind::Def {
            value: f.id,
            hints: Hints::Abbrev,
        },
    );
    let x = f.env.store.app(f.id, f.x);
    let y = f.env.store.app(f.id, f.alias);
    let lhs = f.env.store.app(outer, x);
    let rhs = f.env.store.app(outer, y);
    for (a, b) in [(lhs, rhs), (rhs, lhs)] {
        let r = f.equality(a, b);
        assert!(!f.unfolded(&r, "outer"));
        assert!(f.unfolded(&r, "alias"));
        assert_eq!(rows(&r, "defeq-app"), 2);
    }
}

#[test]
fn an_ignored_argument_needs_no_equality_even_when_its_heads_agree() {
    for hints in [Hints::Abbrev, Hints::Opaque] {
        let mut f = Fixture::new();
        let ty = f.env.store.pi(f.ty, f.ty);
        let value = f.env.store.lam(f.ty, f.x);
        let ignore = declare(&mut f.env, "ignore", ty, ConstKind::Def { value, hints });
        let x = f.env.store.app(f.id, f.x);
        let y = f.env.store.app(f.id, f.alias);
        let lhs = f.env.store.app(ignore, x);
        for arg in [y, f.alias] {
            let rhs = f.env.store.app(ignore, arg);
            let r = f.equality(lhs, rhs);
            assert!(f.unfolded(&r, "ignore"));
            assert!(!f.unfolded(&r, "alias"));
            assert_eq!(rows(&r, "defeq-app"), 0);
        }
    }
}

#[test]
fn matching_argument_heads_do_not_imply_equal_arguments() {
    let mut f = Fixture::new();
    let ty = f.env.store.pi(f.ty, f.ty);
    let value = f.env.store.lam(f.ty, f.x);
    let ignore = declare(&mut f.env, "ignore", ty, regular(value));
    let other = declare(&mut f.env, "other", f.ty, ConstKind::Axiom);
    let x = f.env.store.app(f.id, f.x);
    let y = f.env.store.app(f.id, other);
    let lhs = f.env.store.app(ignore, x);
    let rhs = f.env.store.app(ignore, y);
    let r = f.equality(lhs, rhs);
    assert!(f.unfolded(&r, "ignore"));
    assert!(!f.unfolded(&r, "id"));
    assert_eq!(rows(&r, "defeq-app"), 0);
}

#[test]
fn repeated_failed_arguments_return_to_the_outer_comparison() {
    let mut f = Fixture::new();
    let ty = f.env.store.pi(f.ty, f.ty);
    let value = f.env.store.lam(f.ty, f.x);
    let ignore = declare(&mut f.env, "ignore", ty, regular(value));
    let mut ty = f.ty;
    let mut value = f.x;
    let mut left = vec![];
    let mut right = vec![];
    let mut cheap_left = vec![];
    let mut cheap_right = vec![];
    // Both versions have the same number of unequal argument pairs.
    // Unfolding 'ignore' proves each equality. Trying congruence first
    // discards many more reductions for the long chains of identities.
    for i in 0..24 {
        let other = declare(&mut f.env, &format!("other{i}"), f.ty, ConstKind::Axiom);
        let mut x = f.x;
        let mut y = other;
        for depth in 1..=12 {
            x = f.env.store.app(f.id, x);
            y = f.env.store.app(f.id, y);
            if depth == 1 {
                cheap_left.push(f.env.store.app(ignore, x));
                cheap_right.push(f.env.store.app(ignore, y));
            }
        }
        left.push(f.env.store.app(ignore, x));
        right.push(f.env.store.app(ignore, y));
        ty = f.env.store.pi(f.ty, ty);
        value = f.env.store.lam(f.ty, value);
    }
    // Give the abbreviation a common first argument so the shortcut can
    // run. Ordinary reduction of the abbreviation drops all arguments.
    ty = f.env.store.pi(f.ty, ty);
    value = f.env.store.lam(f.ty, value);
    let outer = declare(
        &mut f.env,
        "outer",
        ty,
        ConstKind::Def {
            value,
            hints: Hints::Abbrev,
        },
    );
    let outer = f.env.store.app(outer, f.x);
    let a = f.env.store.apps(outer, &cheap_left);
    let b = f.env.store.apps(outer, &cheap_right);
    let cheap = f.equality(a, b);
    assert!(!f.unfolded(&cheap, "outer"));
    assert!(f.unfolded(&cheap, "ignore"));

    let a = f.env.store.apps(outer, &left);
    let b = f.env.store.apps(outer, &right);
    let mut r = f.equality(a, b);
    assert!(r.discarded_in_congruence.is_none());
    assert!(f.unfolded(&r, "outer"));
    assert!(!f.unfolded(&r, "ignore"));

    let mut counted = Recording::new();
    counted.counts = Some(Default::default());
    let mut tc = TypeChecker::new(&mut f.env, Default::default());
    tc.is_def_eq(a, b).unwrap();
    counted.defeq(&mut tc, a, b).unwrap();
    let mut histogram = std::collections::BTreeMap::new();
    for row in r.rules() {
        *histogram.entry(row.instance.rule.clone()).or_default() += 1;
    }
    assert_eq!(counted.counts.unwrap().histogram(), histogram);

    // A discarded comparison is still available for an independent goal.
    let mut tc = TypeChecker::new(&mut f.env, Default::default());
    r.defeq(&mut tc, left[0], right[0]).unwrap();
    assert!(f.unfolded(&r, "ignore"));
}

#[test]
fn failed_congruence_survives_rollback_without_caching_a_verdict() {
    let mut f = Fixture::new();
    let ty = f.env.store.pi(f.ty, f.ty);
    let value = f.env.store.lam(f.ty, f.x);
    let ignore = declare(&mut f.env, "ignore", ty, regular(value));
    let other = declare(&mut f.env, "other", f.ty, ConstKind::Axiom);
    let x = f.env.store.app(f.id, f.x);
    let y = f.env.store.app(f.id, other);
    let a = f.env.store.app(ignore, x);
    let b = f.env.store.app(ignore, y);
    let mut tc = TypeChecker::new(&mut f.env, Default::default());
    tc.refused_arguments = Some(Default::default());
    let mut r = Recording::for_certificate();
    r.set_row_limit(Some(0));
    assert!(r.defeq(&mut tc, a, b).is_err());
    assert!(r.row_limit_hit());
    assert!(tc.refused_arguments.as_ref().unwrap().is_empty());

    r.set_row_limit(None);
    let mark = r.checkpoint();
    r.defeq(&mut tc, a, b).unwrap();
    let first = r.rules().to_vec();
    r.rollback(mark);
    let refused = tc.refused_arguments.as_ref().unwrap();
    assert!(refused.contains(&(x, y, false)));
    assert!(!refused.contains(&(y, x, false)));
    assert!(!refused.contains(&(x, y, true)));
    r.defeq(&mut tc, a, b).unwrap();
    assert_eq!(r.rules(), first);
    assert!(f.unfolded(&r, "ignore"));
}

#[test]
fn regular_head_with_unequal_arguments_unfolds() {
    let mut f = Fixture::new();
    let ty = f.env.store.pi(f.ty, f.ty);
    let value = f.env.store.lam(f.ty, f.x);
    let head = declare(&mut f.env, "ignore", ty, regular(value));
    let mut other = declare(&mut f.env, "other", f.ty, ConstKind::Axiom);
    for i in 0..48 {
        other = declare(&mut f.env, &format!("alias{i}"), f.ty, regular(other));
    }
    let lhs = f.env.store.app(head, f.x);
    let rhs = f.env.store.app(head, other);
    assert!(!TypeChecker::new(&mut f.env, Default::default())
        .regular_args_equal(lhs, rhs)
        .unwrap());
    // Trying to emit equality for the arguments reaches this cap before
    // discovering they differ. The port gate lets the outer equality fit.
    let mut tc = TypeChecker::new(&mut f.env, Default::default());
    let mut failed_args = Recording::new();
    failed_args.set_row_limit(Some(40));
    assert!(failed_args.defeq(&mut tc, f.x, other).is_err());
    assert!(failed_args.row_limit_hit());

    let mut r = Recording::new();
    r.set_row_limit(Some(40));
    r.defeq(&mut tc, lhs, rhs).unwrap();
    assert!(f.unfolded(&r, "ignore"));
    assert_eq!(rows(&r, "defeq-app"), 0);
}

#[test]
fn iota_rule_carries_the_surplus_argument_in_the_original_spine() {
    let mut env = exported_fixture(include_bytes!(
        "../../../../tests/lean/NatArithmetic.ndjson"
    ));
    let lookup = |name: &str| {
        *env.consts
            .keys()
            .find(|&&n| env.name_string(n) == name)
            .unwrap()
    };
    let (rec, bool_name) = (lookup("Bool.rec"), lookup("Bool"));
    let one = env.store.levels.one();
    let head = env.store.cnst(rec, &[one]);
    let boolean = env.store.cnst(bool_name, &[]);
    let truth = env.store.cnst(env.prims.bool_true.unwrap(), &[]);
    let nat = env.store.cnst(env.prims.nat.unwrap(), &[]);
    let fn_ty = env.store.pi(nat, nat);
    let motive = env.store.lam(boolean, fn_ty);
    let var = env.store.bvar(0);
    let id = env.store.lam(nat, var);
    let x = env.store.nat_lit(7u32.into());
    let e = env.store.apps(head, &[motive, id, id, truth, x]);
    let mut tc = TypeChecker::new(&mut env, Default::default());
    assert_eq!(tc.whnf_core(e, false, false).unwrap(), x);
    let mut r = Recording::new();
    assert_eq!(r.reduce(&mut tc, e, false).unwrap().0, x);
    let witness = r
        .rules()
        .iter()
        .find(|e| e.instance.rule == "red-iota")
        .unwrap();
    assert_eq!(witness.instance.fields["e"], Field::Integer(e.into()));
    let Field::Integer(tail) = witness.instance.fields["tail"] else {
        panic!("tail array")
    };
    assert_eq!(r.expression_arrays()[tail as usize], Some((0, x)));
}
