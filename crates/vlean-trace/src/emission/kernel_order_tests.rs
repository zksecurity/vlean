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
        let (mut env, _) = crate::env::load(std::io::Cursor::new("")).unwrap();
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
