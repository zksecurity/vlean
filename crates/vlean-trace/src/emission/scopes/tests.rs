use super::*;
use crate::{env::Env, tc::Options};

fn validation_modes(test: impl Fn(&mut Recording)) {
    for counted in [false, true] {
        for cached in [false, true] {
            let mut r = Recording::new();
            r.cache_validation = cached;
            r.counts = counted.then(Default::default);
            test(&mut r);
        }
    }
}

fn validate(
    r: &mut Recording,
    tc: &TypeChecker<'_>,
    emit: impl FnOnce(&mut Recording) -> R<()>,
) -> R<()> {
    r.attempt(|r| {
        let start = r.scope_mark();
        emit(r)?;
        r.validate_scopes(tc, start)
    })
}

fn inst(r: &mut Recording, e: E, array: u64) -> R<()> {
    r.structural("inst-skip", &[("e", e.into()), ("s", array), ("k", 0)])
}

fn error(result: R<()>, expected: &str) {
    let e = result.unwrap_err();
    assert_eq!(e.0, expected);
    assert!(!e.is_not_applicable());
    assert_eq!(e.refusal(), Refusal::Other);
}

#[test]
fn checks_carried_types_again_after_local_changes() {
    validation_modes(|r| {
        let mut env = Env::default();
        let ty = env.store.sort(0);
        let one = env.store.levels.succ(0);
        let other_ty = env.store.sort(one);
        let local = env.store.mk_fvar(ty, None);
        let subject = env.store.app(local, ty);
        let tc = TypeChecker::new(&mut env, Options::default());
        r.register_fvar(&tc, local, 0).unwrap();
        let array = r.expression_array(&[local]);
        let check =
            |r: &mut Recording, tc: &TypeChecker<'_>| validate(r, tc, |r| inst(r, subject, array));
        check(r, &tc).unwrap();

        tc.env.store.lctx[0].value = Some(ty);
        error(check(r, &tc), "invalid carried free-variable type");
        tc.env.store.lctx[0].value = None;
        tc.env.store.lctx[0].ty = other_ty;
        error(check(r, &tc), "invalid carried free-variable type");
        tc.env.store.lctx[0].ty = ty;
        check(r, &tc).unwrap();
        tc.env.store.lctx.pop().unwrap();
        error(check(r, &tc), "missing free-variable declaration");
    });
}

#[test]
fn rechecks_carried_types_after_expression_handles_are_reused() {
    validation_modes(|r| {
        let mut env = Env::default();
        let ty = env.store.sort(0);
        let one = env.store.levels.succ(0);
        let other_ty = env.store.sort(one);
        let checkpoint = env.store.checkpoint();
        let local = env.store.mk_fvar(ty, None);
        let tc = TypeChecker::new(&mut env, Options::default());
        r.register_fvar(&tc, local, 0).unwrap();
        validate(r, &tc, |r| inst(r, local, 0)).unwrap();

        tc.env.store.rollback(checkpoint);
        assert_eq!(tc.env.store.mk_fvar(other_ty, None), local);
        error(
            validate(r, &tc, |r| inst(r, local, 0)),
            "invalid carried free-variable type",
        );
    });
}

#[test]
fn validates_each_target_and_source_scope() {
    validation_modes(|r| {
        let mut env = Env::default();
        let u = env.store.levels.param(10);
        let v = env.store.levels.param(20);
        let ty = env.store.sort(u);
        let closed = env.store.sort(0);
        let local = env.store.mk_fvar(ty, None);
        let tc = TypeChecker::new(&mut env, Options::default());
        r.set_scope(vec![10, 20]);
        r.register_fvar(&tc, local, 0).unwrap();
        let array = r.expression_array(&[local]);
        let levels = r.level_array(&[v]);
        let linst = |r: &mut Recording, source: &[N], e| {
            r.structural_scoped(&tc, source, "linst-skip", &[("e", e), ("us", levels)])
        };

        validate(r, &tc, |r| {
            inst(r, local, array)?;
            linst(r, &[10], ty.into())?;
            r.set_scope(vec![20, 10]);
            inst(r, local, array)?;
            linst(r, &[], closed.into())
        })
        .unwrap();
        error(
            validate(r, &tc, |r| {
                inst(r, local, array)?;
                r.set_scope(vec![20]);
                inst(r, local, array)
            }),
            "undeclared universe parameter in recorded operation",
        );
        error(
            validate(r, &tc, |r| {
                linst(r, &[10], ty.into())?;
                linst(r, &[], ty.into())
            }),
            "undeclared universe parameter in recorded operation",
        );
        error(
            validate(r, &tc, |r| {
                linst(r, &[10], ty.into())?;
                r.set_scope(vec![10]);
                linst(r, &[10], ty.into())
            }),
            "undeclared universe parameter in recorded operation",
        );
        error(
            validate(r, &tc, |r| {
                inst(r, local, array)?;
                r.set_scope(vec![10, 20, 10]);
                inst(r, local, array)
            }),
            "duplicate universe level parameter",
        );
    });
}

#[test]
fn rollback_rechecks_reused_arrays_and_unregistered_locals() {
    validation_modes(|r| {
        let mut env = Env::default();
        let ty = env.store.sort(0);
        let local = env.store.mk_fvar(ty, None);
        let tc = TypeChecker::new(&mut env, Options::default());
        let checkpoint = r.checkpoint();
        r.register_fvar(&tc, local, 0).unwrap();
        let array = r.expression_array(&[local]);
        validate(r, &tc, |r| inst(r, local, array)).unwrap();
        r.rollback(checkpoint);

        let new_local = tc.env.store.mk_fvar(ty, None);
        let new_array = r.expression_array(&[new_local]);
        assert_eq!(array, new_array);
        error(
            validate(r, &tc, |r| inst(r, ty, new_array)),
            &format!("unmapped kernel free variable {new_local}"),
        );
        error(
            validate(r, &tc, |r| inst(r, local, 0)),
            &format!("unmapped kernel free variable {local}"),
        );
        r.register_fvar(&tc, new_local, 0).unwrap();
        validate(r, &tc, |r| inst(r, ty, new_array)).unwrap();
    });
}

#[test]
fn rechecks_universes_after_level_handles_are_reused() {
    validation_modes(|r| {
        let mut env = Env::default();
        let closed = env.store.sort(0);
        let cp = env.store.levels.checkpoint();
        let u = env.store.levels.param(10);
        let tc = TypeChecker::new(&mut env, Options::default());
        let levels = r.level_array(&[u]);
        r.set_scope(vec![10]);
        let check = |r: &mut Recording, tc: &TypeChecker<'_>| {
            validate(r, tc, |r| {
                r.structural_scoped(
                    tc,
                    &[],
                    "linst-skip",
                    &[("e", closed.into()), ("us", levels)],
                )
            })
        };
        check(r, &tc).unwrap();
        tc.env.store.levels.rollback(cp);
        assert_eq!(tc.env.store.levels.param(20), u);
        error(
            check(r, &tc),
            "undeclared universe parameter in recorded operation",
        );
        r.set_scope(vec![20]);
        check(r, &tc).unwrap();
    });
}

#[test]
fn rejects_cycles_and_invalid_bounds_after_successful_checks() {
    validation_modes(|r| {
        let mut env = Env::default();
        let ty = env.store.sort(0);
        let loose = env.store.bvar(0);
        let a = env.store.mk_fvar(ty, None);
        let b = env.store.mk_fvar(a, None);
        let tc = TypeChecker::new(&mut env, Options::default());
        r.register_fvar(&tc, a, 0).unwrap();
        r.register_fvar(&tc, b, 1).unwrap();
        let array = r.expression_array(&[a, b]);
        let check =
            |r: &mut Recording, tc: &TypeChecker<'_>| validate(r, tc, |r| inst(r, a, array));
        check(r, &tc).unwrap();

        for (level, expected) in [
            (0, "free-variable type exceeds its level"),
            (u64::MAX, "free-variable bound overflow"),
        ] {
            r.fvar_insert(b, FreeVariable { level, ty: a });
            error(check(r, &tc), expected);
        }
        r.fvar_insert(b, FreeVariable { level: 1, ty: a });
        tc.env.store.lctx[0].ty = loose;
        r.fvar_insert(
            a,
            FreeVariable {
                level: 0,
                ty: loose,
            },
        );
        error(check(r, &tc), "invalid carried free-variable type");
        tc.env.store.lctx[0].ty = b;
        r.fvar_insert(a, FreeVariable { level: 0, ty: b });
        error(check(r, &tc), "cyclic free-variable type");
    });
}

#[cfg(feature = "recorder-metrics")]
#[test]
fn shared_subexpressions_need_fewer_validation_visits() {
    use super::super::metrics;

    for counted in [false, true] {
        let mut env = Env::default();
        let u = env.store.levels.param(10);
        let ty = env.store.sort(u);
        let local = env.store.mk_fvar(ty, None);
        let a = env.store.app(local, ty);
        let b = env.store.app(a, local);
        let tc = TypeChecker::new(&mut env, Options::default());
        let mut r = Recording::new();
        r.set_scope(vec![10]);
        r.register_fvar(&tc, local, 0).unwrap();
        let array = r.expression_array(&[a, b]);
        let measure = |cached| {
            let mut r = r.clone();
            r.cache_validation = cached;
            r.counts = counted.then(Default::default);
            metrics::reset();
            validate(&mut r, &tc, |r| inst(r, b, array)).unwrap();
            metrics::snapshot()
        };
        let uncached = measure(false);
        let cached = measure(true);
        assert_eq!(cached.row_scope_fields, uncached.row_scope_fields);
        assert!(cached.fvb_nodes < uncached.fvb_nodes);
        assert!(cached.scope_expression_nodes < uncached.scope_expression_nodes);
    }
}
