//! The install, projection-table and iota functions, on a `List`-like block `L` (`nil`, `cons`,
//! one parameter) with its recursor, a pair and a dependent pair, plus the failure branches.

use vlean_conleche::classes::*;
use vlean_conleche::env::*;
use vlean_conleche::expr::*;
use vlean_conleche::install::*;
use vlean_conleche::iota::*;
use vlean_conleche::level::{self, param, Level, PropWhen};
use vlean_conleche::positivity::env_find;
use vlean_conleche::CheckError;

const L: u64 = 1;
const NIL: u64 = 2;
const CONS: u64 = 3;
const REC: u64 = 4;
const P: u64 = 5;
const MK: u64 = 6;
const B: u64 = 7;

fn c(n: u64) -> Expr {
    cnst(n, vec![])
}

fn ty0() -> Expr {
    sort(level::succ(Level::Zero))
}

fn l_of(x: Expr) -> Expr {
    app(c(L), x)
}

fn cv(name: u64, ty: Expr) -> ConstantVal {
    ConstantVal {
        name,
        level_params: vec![],
        ty,
    }
}

/// `(a : α) → (t : L α) → motive t → motive (cons α a t)` under `α, motive, nil-minor`.
fn cons_minor() -> Expr {
    let concl = app(bvar(4), mk_app_n(c(CONS), &[bvar(5), bvar(2), bvar(1)]));
    pi(bvar(2), pi(l_of(bvar(3)), pi(app(bvar(3), bvar(0)), concl)))
}

fn rec_ty() -> Expr {
    let major = pi(l_of(bvar(3)), app(bvar(3), bvar(0)));
    let nil_minor = app(bvar(0), app(c(NIL), bvar(1)));
    pi(
        ty0(),
        pi(
            pi(l_of(bvar(0)), sort(param(0))),
            pi(nil_minor, pi(cons_minor(), major)),
        ),
    )
}

fn rec_cv() -> ConstantVal {
    ConstantVal {
        name: REC,
        level_params: vec![0],
        ty: rec_ty(),
    }
}

fn cons_ty() -> Expr {
    pi(ty0(), pi(bvar(0), pi(l_of(bvar(1)), l_of(bvar(2)))))
}

fn rule(ctor: u64, nfields: u64) -> RecRule {
    RecRule {
        ctor,
        nfields,
        fire: RecRuleFire::Plain,
        rhs: c(0),
    }
}

fn shape() -> BlockShape {
    let former = cv(L, pi(ty0(), ty0()));
    BlockShape {
        members: vec![MemberShape {
            cv_t: former.clone(),
            declared: former,
            n_idx: 0,
            ctors: vec![
                (cv(NIL, pi(ty0(), l_of(bvar(0)))), 0),
                (cv(CONS, cons_ty()), 2),
            ],
        }],
        recs: vec![RecShape {
            cv_r: rec_cv(),
            r_p: 4,
            m_i: 4,
            tgt: 0,
            rules: vec![rule(NIL, 0), rule(CONS, 2)],
            is_k: false,
        }],
        n_p: 1,
        elim: 0,
        res_sort: level::succ(Level::Zero),
        large: true,
        is_prop: false,
    }
}

#[test]
fn iota_frame_and_minors() {
    let (pre, doms, body, u) = iota_frame(&rec_cv(), 4, 4).unwrap();
    assert_eq!(pre.len(), 4);
    assert_eq!(doms, vec![l_of(bvar(3))]);
    assert_eq!(body, app(bvar(3), bvar(0)));
    assert_eq!(u, param(0));
    assert_eq!(minors_of(&pre, 1), vec![2, 3]);
    assert_eq!(minors_of(&pre, 0), vec![]);
    assert_eq!(iota_frame(&rec_cv(), 5, 4), None);
    assert_eq!(iota_frame(&rec_cv(), 4, 6), None);
    assert_eq!(pi_tele(&cons_minor()).0, 3);
    assert_eq!(pi_tele(&c(0)), (0, c(0)));
}

#[test]
fn motive_level_branches() {
    let pre = [ty0(), pi(c(L), sort(param(0))), c(0)];
    assert_eq!(
        motive_level(&pre, 0, &app(bvar(2), bvar(0))),
        Some(param(0))
    );
    assert_eq!(motive_level(&pre, 0, &app(bvar(1), bvar(0))), None);
    assert_eq!(motive_level(&pre, 0, &bvar(0)), None);
    assert_eq!(motive_level(&pre, 0, &bvar(4)), None);
    assert_eq!(motive_level(&pre, 0, &app(c(0), bvar(0))), None);
}

#[test]
fn the_two_readings_of_the_cons_rule_agree() {
    let want = IotaParts {
        field_doms: vec![bvar(3), l_of(bvar(4))],
        idx: vec![],
        us: vec![],
        params: vec![bvar(3)],
    };
    assert_eq!(
        iota_parts_of(&rec_cv(), 4, 4, 1, &rule(CONS, 2)),
        Some(want.clone())
    );
    assert_eq!(
        iota_parts_at(&cv(CONS, cons_ty()), 1, 4, 4, &rule(CONS, 2)),
        Some(want)
    );
    let nil = IotaParts {
        field_doms: vec![],
        idx: vec![],
        us: vec![],
        params: vec![bvar(3)],
    };
    assert_eq!(
        iota_parts_of(&rec_cv(), 4, 4, 0, &rule(NIL, 0)),
        Some(nil.clone())
    );
    let nil_ty = pi(ty0(), l_of(bvar(0)));
    assert_eq!(
        iota_parts_at(&cv(NIL, nil_ty), 1, 4, 4, &rule(NIL, 0)),
        Some(nil)
    );
}

#[test]
fn iota_parts_failures() {
    // No third minor; too many fields for the minor; a major that is no constant application.
    assert_eq!(iota_parts_of(&rec_cv(), 4, 4, 2, &rule(CONS, 2)), None);
    assert_eq!(iota_parts_of(&rec_cv(), 4, 4, 0, &rule(NIL, 1)), None);
    let major = pi(bvar(3), app(bvar(3), bvar(0)));
    let nil_minor = app(bvar(0), app(c(NIL), bvar(1)));
    let motive = pi(l_of(bvar(0)), sort(param(0)));
    let ty = pi(ty0(), pi(motive, pi(nil_minor, pi(cons_minor(), major))));
    assert_eq!(
        iota_parts_of(&ConstantVal { ty, ..rec_cv() }, 4, 4, 0, &rule(NIL, 0)),
        None
    );
    // Through the constructor: too few binders, a prefix past the major, an index count off.
    assert_eq!(
        iota_parts_at(&cv(CONS, cons_ty()), 2, 4, 4, &rule(CONS, 2)),
        None
    );
    assert_eq!(
        iota_parts_at(&cv(CONS, cons_ty()), 1, 4, 5, &rule(CONS, 2)),
        None
    );
    assert_eq!(
        iota_parts_at(&cv(CONS, cons_ty()), 1, 5, 4, &rule(CONS, 2)),
        None
    );
    assert_eq!(
        iota_parts_at(&cv(CONS, cons_ty()), 1, 4, 4, &rule(CONS, 3)),
        None
    );
}

#[test]
fn rule_levels_and_parameters() {
    let nested = RecRule {
        fire: RecRuleFire::Nested(vec![param(2)], vec![c(9)]),
        ..rule(CONS, 2)
    };
    let levels = RecRule {
        fire: RecRuleFire::Levels(vec![param(3)]),
        ..rule(CONS, 2)
    };
    assert_eq!(rec_rule_ctor_levels(&nested, &[0]), vec![param(2)]);
    assert_eq!(rec_rule_ctor_levels(&levels, &[0]), vec![param(3)]);
    assert_eq!(
        rec_rule_ctor_levels(&rule(CONS, 2), &[0, 1]),
        vec![param(0), param(1)]
    );
    assert_eq!(rec_rule_iota_params(&nested, 4, 1), vec![c(9)]);
    assert_eq!(rec_rule_iota_params(&levels, 4, 2), vec![bvar(3), bvar(2)]);
    assert_eq!(rec_rule_iota_params(&rule(CONS, 2), 1, 3), vec![bvar(0)]);
    // A nested rule applies the constructor to its pins.
    let parts = iota_parts_at(&cv(CONS, cons_ty()), 1, 4, 4, &nested).unwrap();
    assert_eq!(parts.params, vec![c(9)]);
    assert_eq!(parts.field_doms, vec![c(9), l_of(c(9))]);
    assert_eq!(parts.us, vec![param(2)]);
}

#[test]
fn push_delta_puts_the_newest_first() {
    let env = Env {
        consts: vec![ConstantInfo::AxiomInfo(cv(1, c(0)))],
        tables: vec![],
    };
    let l = [
        ConstantInfo::AxiomInfo(cv(2, c(0))),
        ConstantInfo::AxiomInfo(cv(3, c(0))),
    ];
    let out = push_delta(&env, &l, &[]);
    assert_eq!(
        out.consts.iter().map(|c| c.name()).collect::<Vec<_>>(),
        vec![3, 2, 1]
    );
}

#[test]
fn former_z_and_caps() {
    assert_eq!(former_z(&cv(L, pi(ty0(), ty0()))), PropWhen::Never);
    assert_eq!(
        former_z(&cv(L, sort(level::max(param(0), param(1))))),
        PropWhen::IfAllZero(vec![0, 1])
    );
    assert_eq!(former_z(&cv(L, c(0))), PropWhen::IfAllZero(vec![]));
    let p = shape();
    let caps = block_caps_at(&p, 0, true);
    assert_eq!(
        caps,
        IndCaps {
            eta: false,
            all: vec![L],
            nparams: 1,
            n_idx: 0,
            ctors: vec![NIL, CONS],
            never_zero: true
        }
    );
    let mut one = shape();
    one.members[0].ctors.truncate(1);
    assert!(block_caps_at(&one, 0, false).eta);
    assert!(!block_caps_at(&one, 0, true).eta);
    one.members[0].n_idx = 1;
    assert!(!block_caps_at(&one, 0, false).eta);
    // Past the end: the default member.
    let past = block_caps_at(&p, 5, false);
    assert_eq!(
        past,
        IndCaps {
            all: vec![L],
            nparams: 1,
            ..IndCaps::default()
        }
    );
}

#[test]
fn recursiveness() {
    assert!(pi_doms_mention_any(&[L], &cons_ty()));
    assert!(!pi_doms_mention_any(&[L], &pi(ty0(), l_of(bvar(0)))));
    assert!(block_is_rec(&shape()));
    let mut p = shape();
    p.members[0].ctors.truncate(1);
    assert!(!block_is_rec(&p));
}

#[test]
fn block_constants_in_push_order() {
    let p = shape();
    let consts = block_constants(&p);
    assert_eq!(
        consts.iter().map(|c| c.name()).collect::<Vec<_>>(),
        vec![L, NIL, CONS, REC]
    );
    assert!(matches!(&consts[0], ConstantInfo::IndInfo(_, caps) if caps.ctors == vec![NIL, CONS]));
    assert!(matches!(&consts[2], ConstantInfo::CtorInfo(_, 1, 2, induct) if *induct == L));
    match &consts[3] {
        ConstantInfo::RecInfo(_, 4, 4, false, rules) => {
            assert!(rules.iter().all(|r| r.fire == RecRuleFire::Plain))
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(block_formers(&p, false).len(), 1);
    assert_eq!(block_ctors(&p).len(), 2);
    assert_eq!(block_recs(&p, &[]).len(), 0);
}

#[test]
fn rec_fire_branches() {
    let p = shape();
    let rc = p.recs[0].clone();
    assert_eq!(rec_fire(&p, &rc), RecRuleFire::Plain);
    // An outside major `B.{u} (α) (i)` after one index binder: the parameter, moved out.
    let dom = mk_app_n(cnst(B, vec![param(1)]), &[bvar(3), bvar(0)]);
    let ty = pi(c(0), pi(c(0), pi(c(0), pi(dom, c(0)))));
    let aux = RecShape {
        cv_r: ConstantVal { ty, ..rec_cv() },
        r_p: 2,
        m_i: 3,
        tgt: 1,
        ..rc.clone()
    };
    assert_eq!(
        rec_fire(&p, &aux),
        RecRuleFire::Nested(vec![param(1)], vec![bvar(2)])
    );
    let fired = block_recs(&p, std::slice::from_ref(&aux));
    assert!(
        matches!(&fired[0], ConstantInfo::RecInfo(.., rules) if rules[0].fire == rec_fire(&p, &aux))
    );
    let headless = RecShape {
        cv_r: ConstantVal {
            ty: pi(c(0), pi(app(bvar(0), c(1)), c(0))),
            ..rec_cv()
        },
        m_i: 1,
        ..aux.clone()
    };
    assert_eq!(rec_fire(&p, &headless), RecRuleFire::Plain);
    let short = RecShape {
        m_i: 9,
        ..aux.clone()
    };
    assert_eq!(rec_fire(&p, &short), RecRuleFire::Plain);
    let not_pi = RecShape { m_i: 4, ..aux };
    assert_eq!(rec_fire(&p, &not_pi), RecRuleFire::Plain);
}

#[test]
fn projection_bodies() {
    // mk : (α β : Type) → α → β → P α β
    let pair = pi(
        ty0(),
        pi(
            ty0(),
            pi(bvar(1), pi(bvar(1), mk_app_n(c(P), &[bvar(3), bvar(2)]))),
        ),
    );
    assert_eq!(
        struct_proj_bodies(P, 2, 2, &pair),
        Some(vec![bvar(2), bvar(1)])
    );
    // mk : (α : Type) → (x : α) → B x → S α: the second body reads the first projection.
    let sigma = pi(
        ty0(),
        pi(bvar(0), pi(app(c(B), bvar(0)), app(c(P), bvar(2)))),
    );
    let bodies = vec![bvar(1), app(c(B), proj(P, 0, bvar(0)))];
    assert_eq!(struct_proj_bodies(P, 1, 2, &sigma), Some(bodies));
    assert_eq!(struct_proj_bodies(P, 1, 3, &sigma), None);
    assert_eq!(struct_proj_bodies(P, 5, 0, &sigma), None);
    assert_eq!(struct_proj_ps(2), vec![bvar(2), bvar(1)]);
    assert_eq!(struct_proj_arg_p(P, 1), proj(P, 1, bvar(0)));
    assert_eq!(struct_proj_bodies_go(P, &[], 0, 0, &c(0)), Some(vec![]));
}

#[test]
fn block_tables_branches() {
    let pair = pi(ty0(), pi(bvar(0), app(c(P), bvar(1))));
    let st = MemberShape {
        cv_t: cv(P, pi(ty0(), ty0())),
        declared: cv(P, pi(ty0(), ty0())),
        n_idx: 0,
        ctors: vec![(cv(MK, pair), 1)],
    };
    let mut p = shape();
    p.members.push(st.clone());
    let tables = block_tables(&p, &p.members).unwrap();
    assert_eq!(tables.len(), 1);
    assert_eq!(
        tables[0],
        ProjTable {
            struct_name: P,
            level_params: vec![],
            num_params: 1,
            ctor: MK,
            num_fields: 1,
            bodies: vec![bvar(1)]
        }
    );
    let mut short = st;
    short.ctors[0].1 = 2;
    p.members[1] = short;
    assert_eq!(block_tables(&p, &p.members), None);
}

#[test]
fn block_nest_ctx_branches() {
    let p = shape();
    let (ctx, holes) = block_nest_ctx(&p, env_find(&Env::default())).unwrap();
    assert_eq!(ctx.params, vec![fvar(0, ty0())]);
    assert_eq!(ctx.names, vec![L]);
    assert_eq!(holes, vec![fvar(1, ty0())]);
    let mut none = shape();
    none.members.clear();
    assert!(matches!(
        block_nest_ctx(&none, env_find(&Env::default())),
        Err(CheckError::Internal(_))
    ));
    let mut wide = shape();
    wide.n_p = 3;
    assert!(matches!(
        block_nest_ctx(&wide, env_find(&Env::default())),
        Err(CheckError::Internal(_))
    ));
    let mut second = shape();
    let mut m = second.members[0].clone();
    m.cv_t.ty = ty0();
    second.members.push(m);
    assert!(matches!(
        block_nest_ctx(&second, env_find(&Env::default())),
        Err(CheckError::Internal(_))
    ));
}
