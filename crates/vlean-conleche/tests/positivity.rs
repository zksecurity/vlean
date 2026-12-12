//! One test per result and failure branch of the positivity helpers, over a small environment: a
//! container `List`, a block `Tree` nested through it, and odd entries for the failure cases.

use vlean_conleche::env::*;
use vlean_conleche::expr::*;
use vlean_conleche::level::{self, param, Level};
use vlean_conleche::positivity::*;

const LIST: u64 = 10;
const NIL: u64 = 11;
const CONS: u64 = 12;
const EMPTY: u64 = 20;
const DEF: u64 = 30;
const ODD: u64 = 40;
const MIXED: u64 = 50;
const MATES: u64 = 60;
const TREE: u64 = 100;
const NODE: u64 = 101;

fn c(n: u64) -> Expr {
    cnst(n, vec![])
}

fn s1() -> Expr {
    sort(level::succ(param(0)))
}

fn list_of(x: Expr) -> Expr {
    app(cnst(LIST, vec![param(0)]), x)
}

fn tree_of(x: Expr) -> Expr {
    app(cnst(TREE, vec![param(0)]), x)
}

fn cv(name: u64, ty: Expr) -> ConstantVal {
    ConstantVal {
        name,
        level_params: vec![0],
        ty,
    }
}

fn ind(name: u64, ty: Expr, caps: IndCaps) -> ConstantInfo {
    ConstantInfo::IndInfo(cv(name, ty), caps)
}

fn ctor(name: u64, ty: Expr, n_p: u64, n_f: u64, induct: u64) -> ConstantInfo {
    ConstantInfo::CtorInfo(cv(name, ty), n_p, n_f, induct)
}

fn node_ty() -> Expr {
    pi(s1(), pi(list_of(tree_of(bvar(0))), tree_of(bvar(1))))
}

fn env() -> Env {
    let list_ty = pi(s1(), s1());
    let nil_ty = pi(s1(), list_of(bvar(0)));
    let cons_ty = pi(s1(), pi(bvar(0), pi(list_of(bvar(1)), list_of(bvar(2)))));
    let caps = |ctors: Vec<u64>, nparams| IndCaps {
        ctors,
        nparams,
        ..IndCaps::default()
    };
    Env {
        consts: vec![
            ind(
                LIST,
                list_ty,
                IndCaps {
                    all: vec![LIST],
                    ..caps(vec![NIL, CONS], 1)
                },
            ),
            ctor(NIL, nil_ty, 1, 0, LIST),
            ctor(CONS, cons_ty.clone(), 1, 2, LIST),
            ind(EMPTY, pi(s1(), pi(s1(), s1())), caps(vec![], 2)),
            ConstantInfo::DefnInfo(cv(DEF, s1()), c(0), ReducibilityHint::Abbrev),
            // Its listed constructors: one whose result is another family, one missing, one an
            // axiom.
            ind(ODD, s1(), caps(vec![41, 42, 43], 3)),
            ctor(41, cons_ty, 1, 2, ODD),
            ConstantInfo::AxiomInfo(cv(43, c(ODD))),
            // Two constructors with different parameter counts: the first one's is read.
            ind(MIXED, s1(), caps(vec![51, 52], 9)),
            ctor(51, pi(s1(), pi(s1(), c(MIXED))), 2, 0, MIXED),
            ctor(52, pi(s1(), pi(s1(), pi(s1(), c(MIXED)))), 3, 0, MIXED),
            ind(
                MATES,
                s1(),
                IndCaps {
                    all: vec![MATES, 61, MATES, 62, 61],
                    ..IndCaps::default()
                },
            ),
            ind(
                TREE,
                pi(s1(), s1()),
                IndCaps {
                    all: vec![TREE],
                    ..caps(vec![NODE], 1)
                },
            ),
            ctor(NODE, node_ty(), 1, 1, TREE),
        ],
        tables: vec![],
    }
}

fn ctx() -> NestCtx {
    NestCtx {
        names: vec![TREE],
        lps: vec![0],
        n_p: 1,
        n_idxs: vec![0],
        params: vec![fvar(0, s1())],
        sort: level::succ(param(0)),
        find: env_find(&env()),
        formers: vec![cv(TREE, pi(s1(), s1()))],
    }
}

fn p0() -> Expr {
    fvar(0, s1())
}

/// The frame of `List (Tree α)`, its hole the variable 2.
fn list_hole() -> NestHole {
    NestHole {
        key: NestKey {
            cname: LIST,
            lvls: vec![param(0)],
            ds: vec![fvar(1, s1())],
        },
        base: 2,
        n_idx: 0,
    }
}

#[test]
fn nest_ctor_entry_branches() {
    let e = env();
    let nil = e.find(NIL).unwrap();
    assert_eq!(
        nest_ctor_entry(LIST, &nil),
        Some((nil.to_constant_val().clone(), 1, 0))
    );
    // The result names another family, is not headed by a constant, or is too short.
    assert_eq!(nest_ctor_entry(TREE, &nil), None);
    assert_eq!(
        nest_ctor_entry(LIST, &ctor(1, pi(s1(), bvar(0)), 1, 0, LIST)),
        None
    );
    assert_eq!(
        nest_ctor_entry(LIST, &ctor(1, pi(s1(), list_of(bvar(0))), 1, 1, LIST)),
        None
    );
    assert_eq!(nest_ctor_entry(LIST, &e.find(LIST).unwrap()), None);
}

#[test]
fn nest_container_branches() {
    let ctx = ctx();
    let (n_p, cs) = nest_container(&ctx, LIST).unwrap();
    assert_eq!(
        (
            n_p,
            cs.iter()
                .map(|(cv, n_f)| (cv.name, *n_f))
                .collect::<Vec<_>>()
        ),
        (1, vec![(NIL, 0), (CONS, 2)])
    );
    assert_eq!(nest_container(&ctx, EMPTY), Some((2, vec![])));
    // Every listed constructor is dropped: the recorded count.
    assert_eq!(nest_container(&ctx, ODD), Some((3, vec![])));
    assert_eq!(
        nest_container(&ctx, MIXED).map(|(n, cs)| (n, cs.len())),
        Some((2, 2))
    );
    assert_eq!(nest_container(&ctx, DEF), None);
    assert_eq!(nest_container(&ctx, 999), None);
    assert_eq!(target_ctors_of(&env(), EMPTY), Some((2, vec![])));
    assert_eq!(target_ctors_of(&env(), DEF), None);
}

#[test]
fn holes_and_their_images() {
    let ctx = ctx();
    assert_eq!(hi_at(&ctx, 0), 2);
    assert_eq!(hi_at(&ctx, 3), 5);
    let prog = [list_hole()];
    assert_eq!(nest_hole_at(&ctx, &prog, 0), None);
    assert_eq!(
        nest_hole_at(&ctx, &prog, 1).map(|h| h.key.cname),
        Some(TREE)
    );
    assert_eq!(nest_hole_at(&ctx, &prog, 2), Some(list_hole()));
    assert_eq!(nest_hole_at(&ctx, &prog, 3), None);
    assert_eq!(nest_hole_img(&ctx, &[], 1), Some(tree_of(p0())));
    assert_eq!(nest_hole_img(&ctx, &[], 0), None);
    assert_eq!(nest_hole_img(&ctx, &[], 2), None);
    // The frame hole reads back to its container at its read-back parameters.
    assert_eq!(nest_hole_img(&ctx, &prog, 2), Some(list_of(tree_of(p0()))));
    assert_eq!(nest_hole_img(&ctx, &prog, 1), Some(tree_of(p0())));
    assert_eq!(nest_hole_img(&ctx, &prog, 3), None);
}

#[test]
fn ph_app_and_app_hole() {
    let e = app(app(c(5), fv(3)), fv(4));
    assert_eq!(ph_app(3, &e, 2), Some((5, vec![])));
    assert_eq!(ph_app(3, &c(5), 0), Some((5, vec![])));
    assert_eq!(ph_app(4, &e, 2), None);
    assert_eq!(ph_app(3, &e, 1), None);
    assert_eq!(ph_app(3, &e, 3), None);
    assert_eq!(ph_app(0, &app(c(5), c(6)), 1), None);
    let f = |n: u64, _: &[Level]| if n == 5 { Some(c(9)) } else { None };
    assert_eq!(app_hole(&f, 3, 2, &e), Some(c(9)));
    assert_eq!(app_hole(&f, 3, 1, &app(c(6), fv(3))), None);
}

fn fv(i: u64) -> Expr {
    fvar(i, sort0())
}

#[test]
fn replace_apps_branches() {
    let f = |n: u64, _: &[Level]| if n == 5 { Some(c(9)) } else { None };
    // A whole application is replaced and not entered; others are entered.
    let e = app(c(6), app(c(5), fv(0)));
    assert_eq!(replace_apps(&f, 0, 1, &e), app(c(6), c(9)));
    assert_eq!(replace_apps(&f, 0, 0, &c(5)), c(9));
    assert_eq!(replace_apps(&f, 0, 1, &c(5)), c(5));
    let e = let_e(
        lam(app(c(5), fv(0)), bvar(0)),
        pi(c(1), c(2)),
        proj(5, 0, app(c(5), fv(0))),
    );
    let r = let_e(lam(c(9), bvar(0)), pi(c(1), c(2)), proj(5, 0, c(9)));
    assert_eq!(replace_apps(&f, 0, 1, &e), r);
    // An annotation is not entered.
    let e = fvar(1, app(c(5), fv(0)));
    assert_eq!(replace_apps(&f, 0, 1, &e), e);
}

#[test]
fn canonical_substitution_and_crest() {
    assert_eq!(nest_phs(2), vec![fv(0), fv(1)]);
    let sub = nest_canon_sub(&[7, 8], &[param(0)], 3);
    assert_eq!(sub(8, &[param(0)]), Some(fv(4)));
    assert_eq!(sub(9, &[param(0)]), None);
    assert_eq!(sub(8, &[param(1)]), None);
    let crest = pi(list_of(fv(1)), fv(1));
    assert_eq!(
        nest_canon_crest(&[TREE], &[param(0)], 1, &node_ty()),
        Some(crest)
    );
    assert_eq!(nest_canon_crest(&[TREE], &[param(0)], 3, &node_ty()), None);
    assert_eq!(nest_key_map(&[c(1)], &[c(2)], 0), Some(c(1)));
    assert_eq!(nest_key_map(&[c(1)], &[c(2)], 1), Some(c(2)));
    assert_eq!(nest_key_map(&[c(1)], &[c(2)], 2), None);
    let crest = nest_crest(&[TREE], &[param(0)], &[c(1)], &[c(2)], &node_ty());
    assert_eq!(crest, Some(pi(list_of(c(2)), c(2))));
    assert_eq!(
        nest_crest(&[TREE], &[param(0)], &[c(1), c(1), c(1)], &[], &node_ty()),
        None
    );
}

#[test]
fn nest_res_head_branches() {
    assert!(nest_res_head(&app(fv(1), c(0))));
    assert!(!nest_res_head(&app(c(1), fv(0))));
}

#[test]
fn nest_ctor_nf_reads_back() {
    let ctx = ctx();
    let cur = app(fvar(2, c(0)), fvar(3, c(5)));
    let nf = nest_ctor_nf(
        &ctx,
        &[list_hole()],
        3,
        &[param(0)],
        &[fvar(2, c(0))],
        &cv(CONS, c(0)),
        &[c(5)],
        &cur,
    );
    assert_eq!(nf.ctor, CONS);
    assert_eq!(nf.lvls, vec![param(0)]);
    assert_eq!(nf.ds, vec![list_of(tree_of(p0()))]);
    assert_eq!(nf.ty, pi(c(5), app(list_of(tree_of(p0())), bvar(0))));
}

#[test]
fn block_and_frame_mates() {
    let ctx = ctx();
    assert_eq!(nest_block_of(&ctx, MATES), vec![MATES, 61, MATES, 62, 61]);
    assert_eq!(nest_block_of(&ctx, DEF), vec![]);
    assert_eq!(nest_frame_mates(&ctx, MATES), vec![61, 62]);
    assert_eq!(nest_frame_mates(&ctx, LIST), vec![]);
}

#[test]
fn nest_walk_stack_branches() {
    let ctx = ctx();
    let prog = [list_hole()];
    assert_eq!(nest_walk_stack(&ctx, &prog, &[fvar(1, s1())]), vec![]);
    assert_eq!(
        nest_walk_stack(&ctx, &prog, &[fvar(2, s1())]),
        prog.to_vec()
    );
}

#[test]
fn nest_holes_branches() {
    let mut ctx = ctx();
    assert_eq!(nest_holes(&ctx), Some(vec![fvar(1, s1())]));
    ctx.formers = vec![cv(TREE, s1())];
    assert_eq!(nest_holes(&ctx), None);
    ctx.formers = vec![];
    assert_eq!(nest_holes(&ctx), None);
}

#[test]
fn uniform_occurrences() {
    let ctx = ctx();
    assert_eq!(
        nest_root_canon(&ctx, &cv(NODE, node_ty())),
        Some(pi(list_of(fv(1)), fv(1)))
    );
    assert!(nest_uniform_ok(&ctx, &cv(NODE, node_ty())));
    // A member applied to something else than the parameters is left over.
    let bad = pi(s1(), pi(tree_of(list_of(bvar(0))), tree_of(bvar(1))));
    assert!(!nest_uniform_ok(&ctx, &cv(NODE, bad)));
    // A parameter's domain names a member.
    let bad = pi(tree_of(c(0)), tree_of(bvar(0)));
    assert!(pi_doms_occ(&[TREE], 1, 2, 1, &bad));
    assert!(!nest_uniform_ok(&ctx, &cv(NODE, bad)));
    // Too few binders.
    assert!(!nest_uniform_ok(&ctx, &cv(NODE, c(TREE))));
    assert!(!pi_doms_occ(&[TREE], 1, 2, 0, &node_ty()));
    assert!(!pi_doms_occ(&[TREE], 1, 2, 3, &pi(c(0), c(1))));
    assert!(pi_doms_occ(&[], 1, 2, 2, &pi(c(0), pi(fv(1), c(0)))));
}

#[test]
fn nest_seed_of_moves_a_class() {
    let ctx = ctx();
    let holes = nest_holes(&ctx).unwrap();
    let ds = [tree_of(fvar(0, c(77)))];
    let (key, n_pc) = nest_seed_of(&ctx, &holes, LIST, &[param(0)], &ds, 1);
    assert_eq!(
        key,
        NestKey {
            cname: LIST,
            lvls: vec![param(0)],
            ds: vec![fvar(1, s1())]
        }
    );
    assert_eq!(n_pc, 1);
    // A parameter variable becomes the canonical one.
    let (key, _) = nest_seed_of(&ctx, &holes, LIST, &[param(0)], &[fvar(0, c(77))], 1);
    assert_eq!(key.ds, vec![p0()]);
}

#[test]
fn group_entries() {
    let grp = [(LIST, pi(c(1), s1())), (EMPTY, s1())];
    let news = grp_news(&[param(0)], &[c(3)], 4, &grp);
    assert_eq!(
        news.iter()
            .map(|h| (h.key.cname, h.base, h.n_idx))
            .collect::<Vec<_>>(),
        vec![(LIST, 4, 1), (EMPTY, 4, 0)]
    );
    assert_eq!(
        grp_holes(4, &grp),
        vec![fvar(4, pi(c(1), s1())), fvar(5, s1())]
    );
    let keys = grp_keys(&[param(0)], &[c(3)], &grp);
    assert_eq!(
        keys[1],
        NestKey {
            cname: EMPTY,
            lvls: vec![param(0)],
            ds: vec![c(3)]
        }
    );
}

#[test]
fn group_ctors_branches() {
    let ctx = ctx();
    let names = |r: Option<Vec<(ConstantVal, u64)>>| {
        r.map(|cs| cs.iter().map(|c| c.0.name).collect::<Vec<_>>())
    };
    assert_eq!(names(group_ctors(&ctx, 1, &[])), Some(vec![]));
    assert_eq!(names(group_ctors(&ctx, 1, &[LIST])), Some(vec![NIL, CONS]));
    assert_eq!(names(group_ctors(&ctx, 2, &[LIST])), None);
    // A container without constructors fits any count.
    assert_eq!(
        names(group_ctors(&ctx, 1, &[EMPTY, LIST])),
        Some(vec![NIL, CONS])
    );
    assert_eq!(names(group_ctors(&ctx, 5, &[EMPTY, LIST])), None);
    assert_eq!(names(group_ctors(&ctx, 1, &[LIST, DEF])), None);
}

#[test]
fn prog_scoped_branches() {
    let ctx = ctx();
    assert!(prog_scoped(&ctx, &[]));
    assert!(prog_scoped(&ctx, &[list_hole()]));
    let mut h = list_hole();
    h.key.ds = vec![fvar(3, s1())];
    assert!(!prog_scoped(&ctx, &[h.clone()]));
    h.key.ds = vec![fvar(2, fvar(2, s1()))];
    assert!(!prog_scoped(&ctx, &[h]));
}

#[test]
fn erase_dups_keeps_first_occurrences() {
    assert_eq!(erase_dups(&[3, 1, 3, 2, 1]), vec![3, 1, 2]);
    let _ = Level::Zero;
}
