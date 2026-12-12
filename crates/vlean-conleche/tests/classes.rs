//! The class reader and the generator, on a `Nat`-like block `N` (`zero`, `succ`) with its
//! recursor `N.rec.{u}`, plus one test per failure branch.

use vlean_conleche::classes::*;
use vlean_conleche::env::*;
use vlean_conleche::expr::*;
use vlean_conleche::generator::*;
use vlean_conleche::level::{self, param, Level};
use vlean_conleche::positivity::{env_find, NestCtx, NestKey};
use vlean_conleche::{CheckError, ANONYMOUS};

const N: u64 = 1;
const ZERO: u64 = 2;
const SUCC: u64 = 3;
const REC: u64 = 4;
const LIST: u64 = 10;

fn c(n: u64) -> Expr {
    cnst(n, vec![])
}

fn n() -> Expr {
    c(N)
}

fn fv(i: u64) -> Expr {
    fvar(i, sort0())
}

fn apps(f: Expr, args: &[Expr]) -> Expr {
    mk_app_n(f, args)
}

fn motive_ty() -> Expr {
    pi(n(), sort(param(0)))
}

/// `(n : N) → motive n → motive (succ n)`, with the motive at `bvar k` outside it.
fn succ_minor(k: u64) -> Expr {
    pi(
        n(),
        pi(
            app(bvar(k + 1), bvar(0)),
            app(bvar(k + 2), app(c(SUCC), bvar(1))),
        ),
    )
}

/// `N.rec.{u} : {motive : N → Sort u} → motive zero → (succ minor) → (t : N) → motive t`.
fn rec_ty() -> Expr {
    pi(
        motive_ty(),
        pi(
            app(bvar(0), c(ZERO)),
            pi(succ_minor(1), pi(n(), app(bvar(3), bvar(0)))),
        ),
    )
}

fn rec_shape() -> RecShape {
    RecShape {
        cv_r: ConstantVal {
            name: REC,
            level_params: vec![0],
            ty: rec_ty(),
        },
        r_p: 3,
        m_i: 3,
        tgt: 0,
        rules: vec![],
        is_k: false,
    }
}

fn read() -> ClassRead {
    class_read(0, &|_| 0, &[rec_shape()]).unwrap()
}

fn slots() -> Vec<ClassSlot> {
    vec![
        ClassSlot::Motive(ClassKey {
            ind: N,
            lvls: vec![],
            ds: vec![],
        }),
        ClassSlot::Minor(0, ZERO, vec![]),
        ClassSlot::Minor(0, SUCC, vec![(0, 0)]),
    ]
}

fn cv(name: u64, ty: Expr) -> ConstantVal {
    ConstantVal {
        name,
        level_params: vec![],
        ty,
    }
}

fn major() -> TargetMajor {
    TargetMajor {
        ind: N,
        ctors: vec![(cv(ZERO, n()), 0), (cv(SUCC, pi(n(), n())), 1)],
        member: Some(0),
        ..TargetMajor::default()
    }
}

fn ctors() -> Vec<ClassCtor> {
    vec![
        ClassCtor {
            cv: cv(ZERO, n()),
            n_f: 0,
            kinds: vec![],
            ty_d: n(),
            ty_n: n(),
        },
        ClassCtor {
            cv: cv(SUCC, pi(n(), n())),
            n_f: 1,
            kinds: vec![ClassField::Recursive(0, 0)],
            ty_d: pi(n(), n()),
            ty_n: pi(n(), n()),
        },
    ]
}

fn gen() -> ClassGen {
    let mut g = ClassGen {
        n_p: 0,
        params: vec![],
        cls: vec![major()],
        former_tys: vec![sort(level::succ(Level::Zero))],
        slots: slots(),
        ctors: vec![ctors()],
        elim: param(0),
        pre: vec![],
    };
    g.pre = g.prefix_binders().unwrap();
    g
}

fn shape() -> BlockShape {
    let member = MemberShape {
        cv_t: cv(N, sort(level::succ(Level::Zero))),
        declared: cv(N, sort(level::succ(Level::Zero))),
        n_idx: 0,
        ctors: major().ctors,
    };
    BlockShape {
        members: vec![member],
        recs: vec![rec_shape()],
        n_p: 0,
        elim: 0,
        res_sort: level::succ(Level::Zero),
        large: true,
        is_prop: false,
    }
}

#[test]
fn class_read_reads_the_recursor() {
    let rd = read();
    assert_eq!(rd.slots, slots());
    assert_eq!(rd.rec_cls, vec![0]);
    assert_eq!(
        classes(&rd),
        vec![ClassKey {
            ind: N,
            lvls: vec![],
            ds: vec![]
        }]
    );
    assert_eq!(motive_slot(&rd, 0), Some(0));
    assert_eq!(motive_slot(&rd, 1), None);
}

#[test]
fn class_read_failures() {
    assert_eq!(class_read(0, &|_| 0, &[]), None);
    // The prefix is longer than the type's binders.
    let mut rc = rec_shape();
    rc.r_p = 9;
    assert_eq!(class_read(0, &|_| 0, &[rc]), None);
    // The conclusion is not headed by a motive variable.
    let mut rc = rec_shape();
    rc.m_i = 2;
    assert_eq!(class_read(0, &|_| 0, &[rc]), None);
    let mut rc = rec_shape();
    rc.m_i = 7;
    assert_eq!(class_read(0, &|_| 0, &[rc]), None);
    // Too few parameter binders.
    let mut rc = rec_shape();
    rc.cv_r.ty = c(N);
    assert_eq!(class_read(1, &|_| 0, &[rc]), None);
}

#[test]
fn class_of_motive_var_branches() {
    assert_eq!(class_of_motive_var(2, &[0, 3], 5), Some(1));
    assert_eq!(class_of_motive_var(2, &[0, 3], 3), None);
    assert_eq!(class_of_motive_var(2, &[0, 3], 1), None);
}

#[test]
fn class_read_minor_branches() {
    let mot = fvar(0, motive_ty());
    // The succ minor at depth 2: one IH, for field 0.
    let dom = instantiate1(&succ_minor(1), &mot, 1);
    let dom = instantiate1(&dom, &mot, 0);
    assert_eq!(
        class_read_minor(0, &[0], 2, &dom),
        Some(ClassSlot::Minor(0, SUCC, vec![(0, 0)]))
    );
    // An IH whose argument lies below the minor's depth is not counted.
    let dom = pi(app(mot.clone(), fv(1)), app(mot.clone(), c(ZERO)));
    assert_eq!(
        class_read_minor(0, &[0], 2, &dom),
        Some(ClassSlot::Minor(0, ZERO, vec![]))
    );
    // Not a motive at the head, not a motive variable, no argument, no constant.
    assert_eq!(class_read_minor(0, &[0], 1, &app(c(N), c(ZERO))), None);
    assert_eq!(class_read_minor(0, &[0], 1, &app(fv(1), c(ZERO))), None);
    assert_eq!(class_read_minor(0, &[0], 1, &mot), None);
    assert_eq!(class_read_minor(0, &[0], 1, &app(mot, fv(0))), None);
}

#[test]
fn class_read_slots_branches() {
    assert_eq!(class_read_slots(&|_| 0, 0, 0, &[], 0, &c(N)), Some(vec![]));
    assert_eq!(class_read_slots(&|_| 0, 0, 1, &[], 0, &c(N)), None);
    // A motive whose domain has no binder, or whose last binder is not a constant.
    assert_eq!(
        class_read_slots(&|_| 0, 0, 1, &[], 0, &pi(sort(param(0)), c(N))),
        None
    );
    let e = pi(pi(fv(9), sort(param(0))), c(N));
    assert_eq!(class_read_slots(&|_| 0, 0, 1, &[], 0, &e), None);
    // The key takes the parameters off the last binder: `nPc` of them, at most all.
    let e = pi(pi(apps(c(LIST), &[c(N), c(ZERO)]), sort(param(0))), c(N));
    let key = |k| {
        ClassSlot::Motive(ClassKey {
            ind: LIST,
            lvls: vec![],
            ds: k,
        })
    };
    assert_eq!(
        class_read_slots(&|_| 1, 0, 1, &[], 0, &e),
        Some(vec![key(vec![c(N)])])
    );
    assert_eq!(
        class_read_slots(&|_| 5, 0, 1, &[], 0, &e),
        Some(vec![key(vec![c(N), c(ZERO)])])
    );
}

#[test]
fn class_keys_and_parameter_counts() {
    let p = shape();
    let mut env = Env::default();
    env.consts.push(ConstantInfo::IndInfo(
        cv(LIST, c(0)),
        IndCaps {
            nparams: 1,
            ..IndCaps::default()
        },
    ));
    env.consts.push(ConstantInfo::AxiomInfo(cv(5, c(0))));
    assert_eq!(class_n_pc_of(&p, &env, N), 0);
    assert_eq!(class_n_pc_of(&p, &env, LIST), 1);
    assert_eq!(class_n_pc_of(&p, &env, 5), 0);
    assert_eq!(class_n_pc_of(&p, &env, 6), 0);
    let k = ClassKey {
        ind: LIST,
        lvls: vec![],
        ds: vec![fvar(0, c(9))],
    };
    let canon = class_key_canon(&[fv(0)], &k);
    assert_eq!(canon.ds, vec![fv(0)]);
    assert_eq!(class_key_of(1, &[fv(0)], &k), Ok(canon));
    let k2 = ClassKey {
        ds: vec![fv(1)],
        ..k.clone()
    };
    assert!(matches!(
        class_key_of(1, &[fv(0)], &k2),
        Err(CheckError::Invalid(_))
    ));
    let k3 = ClassKey {
        ds: vec![bvar(0)],
        ..k
    };
    assert!(matches!(
        class_key_of(1, &[fv(0)], &k3),
        Err(CheckError::Invalid(_))
    ));
}

#[test]
fn class_seeds_keep_outside_classes() {
    let ctx = NestCtx {
        names: vec![N],
        lps: vec![],
        n_p: 0,
        n_idxs: vec![0],
        params: vec![],
        sort: level::succ(Level::Zero),
        find: env_find(&Env::default()),
        formers: vec![],
    };
    let outside = TargetMajor {
        ind: LIST,
        ds: vec![c(N)],
        n_pc: 1,
        ..TargetMajor::default()
    };
    let seeds = class_seeds(&ctx, &[], &[major(), outside]);
    assert_eq!(
        seeds,
        vec![(
            NestKey {
                cname: LIST,
                lvls: vec![],
                ds: vec![fv(0)]
            },
            1
        )]
    );
}

#[test]
fn target_helpers() {
    assert_eq!(
        target_canon_params(&[c(7)], &app(fv(0), fv(1))),
        app(c(7), fv(1))
    );
    let lv = [param(0)];
    let e = app(
        cnst(N, vec![param(0)]),
        app(cnst(N, vec![]), cnst(LIST, vec![param(0)])),
    );
    let holes = [fv(5)];
    let abs = app(fv(5), app(cnst(N, vec![]), cnst(LIST, vec![param(0)])));
    assert_eq!(target_abs(&[N, LIST], &lv, &holes, &e), abs);
    assert_eq!(
        target_abs(&[N], &lv, &holes, &fvar(0, cnst(N, vec![param(0)]))),
        fvar(0, cnst(N, vec![param(0)]))
    );
    assert_eq!(
        target_holes(&[c(1), c(2)], 3),
        vec![fvar(3, c(1)), fvar(4, c(2))]
    );
    let ctor = ConstantVal {
        name: ZERO,
        level_params: vec![0],
        ty: sort(param(0)),
    };
    let outside = TargetMajor {
        lvls: vec![Level::Zero],
        ..TargetMajor::default()
    };
    assert_eq!(target_ctor_at(&major(), &ctor), sort(param(0)));
    assert_eq!(target_ctor_at(&outside, &ctor), sort(Level::Zero));
}

#[test]
fn struct_ctor_branches() {
    let mut ms = shape().members[0].clone();
    assert_eq!(struct_ctor(&ms), None);
    ms.ctors.truncate(1);
    assert_eq!(struct_ctor(&ms).map(|c| c.0.name), Some(ZERO));
    ms.n_idx = 1;
    assert_eq!(struct_ctor(&ms), None);
}

#[test]
fn generated_type_and_rule_reproduce_the_recursor() {
    let g = gen();
    assert_eq!(
        g.pre,
        vec![motive_ty(), app(fv(0), c(ZERO)), {
            // The succ minor over the motive variable.
            let m = fv(0);
            pi(
                n(),
                pi(app(m.clone(), bvar(0)), app(m, app(c(SUCC), bvar(1)))),
            )
        }]
    );
    assert_eq!(class_gen_rec_ty(&g, 0), Some(rec_ty()));
    // λ motive z s (n : N), s n (N.rec motive z s n)
    let rule = class_gen_rule(&g, &|_| Some(REC), &[param(0)], 0, &ctors()[1]).unwrap();
    let call = apps(
        cnst(REC, vec![param(0)]),
        &[bvar(3), bvar(2), bvar(1), bvar(0)],
    );
    let body = apps(bvar(1), &[bvar(0), call]);
    let want = lam(
        motive_ty(),
        lam(app(bvar(0), c(ZERO)), lam(succ_minor(1), lam(n(), body))),
    );
    assert_eq!(rule, want);
    // The zero rule: λ motive z s, z.
    let rule = class_gen_rule(&g, &|_| Some(REC), &[param(0)], 0, &ctors()[0]).unwrap();
    assert_eq!(
        rule,
        lam(
            motive_ty(),
            lam(app(bvar(0), c(ZERO)), lam(succ_minor(1), bvar(1)))
        )
    );
}

#[test]
fn generator_failures_and_defaults() {
    let g = gen();
    // No callee, no slot for the constructor, a declared type with too few fields.
    assert_eq!(class_gen_rule(&g, &|_| None, &[], 0, &ctors()[1]), None);
    assert_eq!(
        class_gen_rule(&g, &|_| Some(REC), &[], 1, &ctors()[1]),
        None
    );
    let mut short = ctors()[1].clone();
    short.ty_d = n();
    assert_eq!(class_gen_rule(&g, &|_| Some(REC), &[], 0, &short), None);
    assert_eq!(g.minor_ty(0, &short, 1), None);
    let mut short_n = ctors()[1].clone();
    short_n.ty_n = n();
    assert_eq!(g.minor_ty(0, &short_n, 1), None);
    // A class past the end reads the defaults: no parameter, `bvar 0`, the anonymous name.
    assert_eq!(g.major(5, 0), Some((vec![], cnst(ANONYMOUS, vec![]))));
    assert_eq!(g.mot_var(7), fv(0));
    // A minor naming a missing constructor.
    let mut g2 = gen();
    g2.slots[1] = ClassSlot::Minor(0, 99, vec![]);
    assert_eq!(g2.prefix_binders(), None);
    // Too few index binders in the former.
    let mut g3 = gen();
    g3.cls[0].n_idx = 1;
    assert_eq!(g3.motive_ty(0, 0), None);
    assert_eq!(class_gen_rec_ty(&g3, 0), None);
    assert_eq!(g.ih_parts(0, 1, &n(), 0), None);
    assert_eq!(
        g.ih_parts(0, 1, &pi(n(), app(c(LIST), bvar(0))), 4),
        Some((vec![fvar(4, n())], vec![fvar(4, n())]))
    );
}

#[test]
fn minor_slots_and_fields() {
    let rd = read();
    assert_eq!(class_minor_slot(&rd, 0, SUCC), Ok((2, vec![(0, 0)])));
    assert!(class_minor_slot(&rd, 1, SUCC).is_err());
    let mut twice = rd.clone();
    twice.slots.push(ClassSlot::Minor(0, SUCC, vec![]));
    assert!(class_minor_slot(&twice, 0, SUCC).is_err());
    assert!(is_minor(&rd.slots[1]));
    assert!(!is_minor(&rd.slots[0]));
    let p = shape();
    let fs = [fvar(0, n()), fvar(1, c(LIST)), fvar(2, pi(c(LIST), n()))];
    assert_eq!(
        class_fields_of(&p, SUCC, &[(0, 0), (2, 0)], 0, &fs),
        Ok(vec![
            ClassField::Recursive(0, 0),
            ClassField::Ordinary,
            ClassField::Recursive(0, 1)
        ])
    );
    // A recursive field without an IH, an ordinary one with one, one with two.
    assert!(class_fields_of(&p, SUCC, &[], 0, &fs).is_err());
    assert!(class_fields_of(&p, SUCC, &[(0, 0), (1, 0), (2, 0)], 0, &fs).is_err());
    assert!(class_fields_of(&p, SUCC, &[(0, 0), (0, 0), (2, 0)], 0, &fs).is_err());
    assert_eq!(class_fields_of(&p, SUCC, &[], 0, &[]), Ok(vec![]));
}

#[test]
fn class_rec_of_branches() {
    let cvs = [cv(20, c(0)), cv(21, c(0)), cv(22, c(0))];
    assert_eq!(class_rec_of(&[1, 0, 0], &cvs, 0), Some(21));
    assert_eq!(class_rec_of(&[1, 0, 0], &cvs, 2), None);
    // A recursor without a recorded class reads class 0.
    assert_eq!(class_rec_of(&[1], &cvs, 0), Some(21));
}

#[test]
fn elimination_level_and_k() {
    assert_eq!(struct_elim_level(3, true), param(3));
    assert_eq!(struct_elim_level(3, false), Level::Zero);
    let mut p = shape();
    p.is_prop = true;
    let one = TargetMajor {
        ctors: vec![(cv(ZERO, n()), 0)],
        ..major()
    };
    assert!(rec_k_expected(&p, &one));
    assert!(!rec_k_expected(&p, &major()));
    assert!(!rec_k_expected(
        &p,
        &TargetMajor {
            member: None,
            ..one.clone()
        }
    ));
    let fields = TargetMajor {
        ctors: vec![(cv(ZERO, n()), 1)],
        ..major()
    };
    assert!(!rec_k_expected(&p, &fields));
    p.is_prop = false;
    assert!(!rec_k_expected(&p, &one));
}

#[test]
fn firing_modes() {
    let outside = TargetMajor {
        lvls: vec![param(1)],
        ds: vec![fv(0), fv(2)],
        ..TargetMajor::default()
    };
    let fire = aux_rule_fire(&outside, 3);
    assert_eq!(
        fire,
        RecRuleFire::Nested(vec![param(1)], vec![bvar(2), bvar(0)])
    );
    assert_eq!(generated_fire(&outside, 3), fire);
    assert_eq!(generated_fire(&major(), 3), RecRuleFire::Plain);
}

#[test]
fn stream_nested_ok_branches() {
    assert!(stream_nested_ok(&c(0), 0, 0, &RecRuleFire::Plain));
    assert!(stream_nested_ok(&c(0), 0, 0, &RecRuleFire::Levels(vec![])));
    // One parameter binder, one index binder, then the major `L.{u} (pin) i`.
    let dom = apps(cnst(LIST, vec![param(0)]), &[bvar(1), bvar(0)]);
    let ty = pi(c(5), pi(c(6), pi(dom, c(7))));
    let fire = |lv: Level, pin: Expr| RecRuleFire::Nested(vec![lv], vec![pin]);
    assert!(stream_nested_ok(&ty, 2, 1, &fire(param(0), bvar(0))));
    assert!(!stream_nested_ok(&ty, 2, 1, &fire(param(1), bvar(0))));
    assert!(!stream_nested_ok(&ty, 2, 1, &fire(param(0), bvar(1))));
    assert!(!stream_nested_ok(&ty, 1, 1, &fire(param(0), bvar(0))));
    assert!(!stream_nested_ok(&ty, 4, 1, &fire(param(0), bvar(0))));
    let ty2 = pi(c(5), pi(c(6), pi(app(fv(0), bvar(0)), c(7))));
    assert!(!stream_nested_ok(&ty2, 2, 1, &fire(param(0), bvar(0))));
}

#[test]
fn large_elimination() {
    let mut p = shape();
    assert!(block_large_elim_allowed(&p, true));
    p.res_sort = Level::Zero;
    // Two constructors.
    assert!(!block_large_elim_allowed(&p, false));
    p.members[0].ctors.truncate(1);
    assert!(block_large_elim_allowed(&p, false));
    assert!(!block_large_elim_allowed(&p, true));
    p.large = false;
    assert!(!block_large_elim_allowed(&p, false));
    p.large = true;
    p.members[0].ctors.clear();
    assert!(block_large_elim_allowed(&p, false));
    p.members.push(p.members[0].clone());
    assert!(!block_large_elim_allowed(&p, false));
}
