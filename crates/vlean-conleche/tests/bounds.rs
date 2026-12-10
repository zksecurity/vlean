//! The mirror refuses, with its own panic, every input whose con-leche result leaves `u64`/`i64`
//! (the sites the reviews list), in every build profile; and `validate` refuses the reserved
//! anonymous name as a slot or level position.

use vlean_conleche::classes::{class_key_of, class_read, BlockShape, ClassKey, RecShape};
use vlean_conleche::env::{ConstantInfo, ConstantVal, Env};
use vlean_conleche::expr::*;
use vlean_conleche::iota::iota_frame;
use vlean_conleche::level::{self, Level};
use vlean_conleche::positivity::*;
use vlean_conleche::valid::validate;
use vlean_conleche::ANONYMOUS;

const MAX: u64 = u64::MAX;

fn ctx(n_p: u64, names: Vec<u64>, formers: Vec<ConstantVal>) -> NestCtx {
    NestCtx {
        names,
        lps: vec![],
        n_p,
        n_idxs: vec![],
        params: vec![],
        sort: Level::Zero,
        find: env_find(&Env::default()),
        formers,
    }
}

fn cv(name: u64, ty: Expr) -> ConstantVal {
    ConstantVal {
        name,
        level_params: vec![],
        ty,
    }
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k15_bvar_bound_at_the_top() {
    bvar_b(&bvar(MAX));
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k15_fvar_range_at_the_top() {
    fvar_b(&fvar(MAX, sort0()));
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k3_lift_past_the_top() {
    lift_loose_bvars(1, 0, &bvar(MAX));
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k4_instantiate_lift_through_k3() {
    instantiate_lift(&lam(sort0(), bvar(1)), &[bvar(MAX)], 0);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k20_struct_used_later_count() {
    struct_used_later(&bvar(0), MAX, 0);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k20_has_loose_bvar_through_k15() {
    has_loose_bvar_b(MAX, &bvar(MAX));
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k32_diff_below_the_bottom() {
    // `r = zero ∧ diff < 0` answers before any step; a parameter on the right reaches `diff - 1`.
    level::leq_core(2, &level::succ(level::param(0)), &level::param(0), i64::MIN);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k32_diff_above_the_top() {
    level::leq_core(2, &level::param(0), &level::succ(level::param(0)), i64::MAX);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k38_hi_at() {
    hi_at(&ctx(MAX, vec![10], vec![]), 0);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k39_nest_ctor_entry_counts() {
    let ci = ConstantInfo::CtorInfo(cv(1, cnst(0, vec![])), MAX, 1, 0);
    nest_ctor_entry(0, &ci);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k45_nest_walk_stack_through_k15() {
    nest_walk_stack(&ctx(0, vec![], vec![]), &[], &[fvar(MAX, sort0())]);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k53_nest_holes_positions() {
    let formers = vec![cv(10, sort0()), cv(11, sort0())];
    nest_holes(&ctx(MAX, vec![10, 11], formers));
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k63_class_read_major_index() {
    let rec = |m_i| RecShape {
        cv_r: cv(
            5,
            pi(
                pi(cnst(7, vec![]), sort(level::param(0))),
                app(bvar(0), sort0()),
            ),
        ),
        r_p: 1,
        m_i,
        ..RecShape::default()
    };
    class_read(0, &|_| 0, &[rec(0), rec(MAX)]);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k65_class_key_of_through_k15() {
    let k = ClassKey {
        ind: 1,
        lvls: vec![],
        ds: vec![bvar(MAX)],
    };
    let _ = class_key_of(0, &[], &k);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k91_iota_frame_counts() {
    iota_frame(&cv(1, sort0()), MAX, 0);
}

#[test]
#[should_panic(expected = "out of the mirror's range")]
fn k92_minors_of_through_k91() {
    // A loose bound variable at the top makes the abstraction cursor leave the range.
    abstract_prefix(1, MAX, &fvar(0, sort0()));
    abstract1(&lam(sort0(), fvar(0, sort0())), 0, MAX);
}

#[test]
fn validate_refuses_the_anonymous_name() {
    assert!(validate(&cnst(ANONYMOUS, vec![])).is_err());
    assert!(validate(&sort(level::param(ANONYMOUS))).is_err());
    assert!(validate(&proj(ANONYMOUS, 0, bvar(0))).is_err());
    assert!(validate(&fvar(0, cnst(ANONYMOUS, vec![]))).is_err());
    assert!(validate(&cv(ANONYMOUS, sort0())).is_err());
    assert!(validate(&cv(1, app(cnst(2, vec![level::param(3)]), bvar(0)))).is_ok());
    let env = Env {
        consts: vec![ConstantInfo::CtorInfo(cv(1, sort0()), 0, 0, ANONYMOUS)],
        tables: vec![],
    };
    assert!(validate(&env).is_err());
}

#[test]
fn validate_reads_the_elimination_name_only_when_large() {
    let small = BlockShape {
        members: vec![],
        recs: vec![],
        n_p: 0,
        elim: ANONYMOUS,
        res_sort: Level::Zero,
        large: false,
        is_prop: true,
    };
    assert!(validate(&small).is_ok());
    assert!(validate(&BlockShape {
        large: true,
        ..small
    })
    .is_err());
}
