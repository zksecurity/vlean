//! One test per result and failure branch of the expression functions.

use vlean_conleche::env::ConstantVal;
use vlean_conleche::expr::*;
use vlean_conleche::level::{self, param, Level};

fn c(n: u64) -> Expr {
    cnst(n, vec![])
}

fn fv(i: u64) -> Expr {
    fvar(i, sort0())
}

fn ty() -> Expr {
    sort(level::succ(Level::Zero))
}

#[test]
fn instantiate1_replaces_lowers_and_keeps() {
    let v = fv(7);
    assert_eq!(instantiate1(&bvar(0), &v, 0), v);
    assert_eq!(instantiate1(&bvar(3), &v, 1), bvar(2));
    assert_eq!(instantiate1(&bvar(0), &v, 1), bvar(0));
    // Under a binder the target index moves up; the value is not shifted.
    let e = lam(bvar(0), app(bvar(1), bvar(0)));
    assert_eq!(
        instantiate1(&e, &bvar(5), 0),
        lam(bvar(5), app(bvar(5), bvar(0)))
    );
    // fvar annotations are not entered.
    let e = fvar(0, bvar(0));
    assert_eq!(instantiate1(&e, &v, 0), e);
    let e = let_e(bvar(0), bvar(0), proj(1, 0, bvar(1)));
    assert_eq!(
        instantiate1(&e, &v, 0),
        let_e(v.clone(), v.clone(), proj(1, 0, v.clone()))
    );
    for leaf in [sort0(), c(1), Expr::Lit(Literal::StrVal("s".into()))] {
        assert_eq!(instantiate1(&leaf, &v, 0), leaf);
    }
}

#[test]
fn loose_bvars_and_fvars() {
    assert!(loose_bvars_bounded(1, &bvar(0)));
    assert!(!loose_bvars_bounded(0, &bvar(0)));
    assert!(loose_bvars_bounded(0, &lam(c(0), bvar(0))));
    assert!(!loose_bvars_bounded(0, &let_e(c(0), bvar(0), bvar(0))));
    assert!(loose_bvars_bounded(0, &fvar(0, bvar(4))));
    assert!(!has_fvar(&lam(bvar(0), c(0))));
    assert!(has_fvar(&proj(0, 0, fv(3))));
    assert_eq!(bvar_bound(&lam(bvar(0), bvar(2))), 2);
    assert_eq!(bvar_bound(&let_e(bvar(0), bvar(3), bvar(0))), 4);
    assert_eq!(bvar_bound(&fvar(0, bvar(9))), 0);
    assert_eq!(fvar_range(&app(fv(2), fvar(0, fv(9)))), 3);
    assert_eq!(fvar_range(&c(0)), 0);
    assert_eq!(bvar_b(&bvar(2)), 3);
    assert_eq!(fvar_b(&fv(4)), 5);
}

#[test]
fn instantiate_list_branches() {
    let vs = [c(10), c(11)];
    assert_eq!(instantiate_list(&bvar(0), &vs, 1), bvar(0));
    assert_eq!(instantiate_list(&bvar(1), &vs, 1), c(10));
    assert_eq!(instantiate_list(&bvar(2), &vs, 1), c(11));
    assert_eq!(instantiate_list(&bvar(3), &vs, 1), bvar(1));
    // A value is re-instantiated by the entries before it.
    assert_eq!(instantiate_list(&bvar(1), &[c(10), bvar(0)], 0), c(10));
    assert_eq!(
        instantiate_list(&pi(bvar(0), bvar(1)), &vs, 0),
        pi(c(10), c(10))
    );
}

#[test]
fn lift_and_instantiate_lift() {
    assert_eq!(lift_loose_bvars(2, 1, &bvar(0)), bvar(0));
    assert_eq!(lift_loose_bvars(2, 1, &bvar(1)), bvar(3));
    assert_eq!(
        lift_loose_bvars(2, 0, &lam(bvar(0), bvar(0))),
        lam(bvar(2), bvar(0))
    );
    assert_eq!(lift_loose_bvars(2, 0, &fvar(0, bvar(0))), fvar(0, bvar(0)));
    let vs = [bvar(0), c(1)];
    assert_eq!(instantiate_lift(&bvar(0), &vs, 1), bvar(0));
    assert_eq!(instantiate_lift(&bvar(1), &vs, 1), bvar(1));
    assert_eq!(instantiate_lift(&bvar(2), &vs, 1), c(1));
    assert_eq!(instantiate_lift(&bvar(4), &vs, 1), bvar(2));
    assert_eq!(
        instantiate_lift(&lam(c(0), bvar(1)), &vs, 0),
        lam(c(0), bvar(1))
    );
}

#[test]
fn drop_vars_branches() {
    assert_eq!(drop_vars(0, &bvar(0)), bvar(0));
    assert_eq!(drop_vars(2, &app(bvar(1), bvar(3))), app(sort0(), bvar(1)));
}

#[test]
fn abstract1_branches() {
    assert_eq!(abstract1(&fvar(2, c(0)), 2, 0), bvar(0));
    assert_eq!(abstract1(&fv(1), 2, 0), fv(1));
    assert_eq!(abstract1(&lam(fv(2), fv(2)), 2, 0), lam(bvar(0), bvar(1)));
    assert_eq!(abstract1(&bvar(4), 2, 0), bvar(4));
    // Annotations are not entered.
    assert_eq!(abstract1(&fvar(3, fv(2)), 2, 0), fvar(3, fv(2)));
}

#[test]
fn spines() {
    let e = mk_app_n(c(0), &[c(1), c(2)]);
    assert_eq!(e, app(app(c(0), c(1)), c(2)));
    assert_eq!(get_app_fn(&e), &c(0));
    assert_eq!(get_app_args(&e), vec![c(1), c(2)]);
    assert_eq!(get_app_args(&c(0)), vec![]);
    assert_eq!(mk_app_n(c(0), &[]), c(0));
}

#[test]
fn strip_and_pi_result() {
    let t = pi(c(0), pi(bvar(0), c(1)));
    assert_eq!(strip_pis(0, &t), Some((vec![], t.clone())));
    assert_eq!(strip_pis(2, &t), Some((vec![c(0), bvar(0)], c(1))));
    assert_eq!(strip_pis(3, &t), None);
    let l = lam(c(0), lam(bvar(0), c(1)));
    assert_eq!(strip_lams(1, &l), Some((vec![c(0)], lam(bvar(0), c(1)))));
    assert_eq!(strip_lams(1, &t), None);
    assert_eq!(pi_result(&t), &c(1));
    assert_eq!(pi_result(&l), &l);
    assert_eq!(pi_binders(&t), (vec![c(0), bvar(0)], c(1)));
    assert_eq!(pi_binders(&c(3)), (vec![], c(3)));
}

#[test]
fn fvar_type_d_branches() {
    assert_eq!(fvar_type_d(&fvar(0, c(5))), c(5));
    assert_eq!(fvar_type_d(&c(5)), c(5));
}

#[test]
fn mentions_any_const_branches() {
    assert!(mentions_any_const(&[1], &app(c(0), c(1))));
    assert!(!mentions_any_const(&[2], &app(c(0), c(1))));
    // Annotations and projection structure names count.
    assert!(mentions_any_const(&[1], &fvar(0, c(1))));
    assert!(mentions_any_const(&[1], &proj(1, 0, bvar(0))));
    assert!(!mentions_any_const(&[1], &sort0()));
}

#[test]
fn wscoped_b_branches() {
    assert!(wscoped_b(1, &fv(0)));
    assert!(!wscoped_b(1, &fv(1)));
    assert!(wscoped_b(2, &fvar(1, fv(0))));
    assert!(!wscoped_b(3, &fvar(1, fv(1))));
    assert!(wscoped_b(0, &lam(bvar(0), c(0))));
}

#[test]
fn open_pis_at_fvars_branches() {
    let t = pi(c(0), pi(bvar(0), app(bvar(0), bvar(1))));
    let a = fvar(3, c(0));
    let b = fvar(4, a.clone());
    assert_eq!(
        open_pis_at_fvars(2, &t, 3),
        Some((vec![a.clone(), b.clone()], app(b, a)))
    );
    assert_eq!(open_pis_at_fvars(0, &t, 3), Some((vec![], t.clone())));
    assert_eq!(open_pis_at_fvars(3, &t, 3), None);
}

#[test]
fn struct_used_later_branches() {
    // (p : P) → (x : A) → B x: field 0 is used by the result.
    let t = pi(c(0), pi(c(1), app(c(2), bvar(0))));
    assert!(struct_used_later(&t, 1, 0));
    let t = pi(c(0), pi(c(1), app(c(2), bvar(1))));
    assert!(!struct_used_later(&t, 1, 0));
    assert!(!struct_used_later(&t, 1, 1));
    assert!(has_loose_bvar_b(1, &lam(c(0), bvar(2))));
    assert!(!has_loose_bvar_b(0, &fvar(0, bvar(0))));
}

#[test]
fn former_def_headed_branches() {
    let cv = |ty| ConstantVal {
        name: 0,
        level_params: vec![0],
        ty,
    };
    assert!(!former_def_headed(&cv(pi(c(0), sort(param(0))))));
    assert!(former_def_headed(&cv(pi(c(0), c(1)))));
    assert_eq!(former_res_sort(&pi(c(0), sort(param(0)))), Some(param(0)));
}

#[test]
fn close_telescope_and_lams() {
    let doms = [c(0), app(c(1), fvar(5, c(0)))];
    let body = app(fvar(5, c(0)), fvar(6, c(1)));
    assert_eq!(
        close_telescope(&doms, 5, &body),
        pi(c(0), pi(app(c(1), bvar(0)), app(bvar(1), bvar(0))))
    );
    assert_eq!(
        close_lams(&doms, 5, &body),
        lam(c(0), lam(app(c(1), bvar(0)), app(bvar(1), bvar(0))))
    );
    assert_eq!(close_telescope(&[], 5, &body), body);
    assert_eq!(close_lams(&[], 5, &body), body);
}

#[test]
fn depth_and_fuel() {
    assert_eq!(depth(&c(0)), 1);
    assert_eq!(depth(&fvar(0, app(c(0), c(1)))), 1);
    assert_eq!(depth(&app(c(0), lam(c(1), c(2)))), 3);
    assert_eq!(depth(&let_e(c(0), proj(0, 0, c(1)), c(2))), 3);
    assert_eq!(whnf_walk_fuel(&c(0)), 1025);
}

#[test]
fn replace_and_erase_fvars() {
    let f = |i: u64| if i == 1 { Some(c(9)) } else { None };
    assert_eq!(
        replace_fvars(&f, &app(fv(1), fvar(2, fv(1)))),
        app(c(9), fvar(2, fv(1)))
    );
    assert_eq!(
        erase_fvar_tys(&lam(fvar(1, c(3)), bvar(0))),
        lam(fv(1), bvar(0))
    );
}

#[test]
fn nest_occ_branches() {
    assert!(nest_occ(&[3], 0, 0, &app(c(0), c(3))));
    assert!(!nest_occ(&[3], 0, 0, &proj(3, 0, c(0))));
    assert!(nest_occ(&[], 2, 4, &fv(3)));
    assert!(!nest_occ(&[], 2, 4, &fv(4)));
    assert!(!nest_occ(&[3], 2, 4, &fvar(5, c(3))));
    assert!(!nest_occ(&[3], 0, 9, &sort0()));
}

#[test]
fn inst_pis_with_and_target_pi_doms_with() {
    let t = pi(c(0), pi(app(c(1), bvar(0)), app(bvar(1), bvar(0))));
    assert_eq!(
        inst_pis_with(&[c(7)], &t),
        Some(pi(app(c(1), c(7)), app(c(7), bvar(0))))
    );
    assert_eq!(inst_pis_with(&[], &t), Some(t.clone()));
    assert_eq!(inst_pis_with(&[c(7), c(8), c(9)], &t), None);
    assert_eq!(
        target_pi_doms_with(&[c(7), c(8)], &t),
        Some(vec![c(0), app(c(1), c(7))])
    );
    assert_eq!(target_pi_doms_with(&[], &c(0)), Some(vec![]));
    assert_eq!(target_pi_doms_with(&[c(7)], &c(0)), None);
}

#[test]
fn abstract_prefix_branches() {
    let e = app(fv(0), fv(1));
    assert_eq!(abstract_prefix(0, 0, &e), e);
    // fvar i becomes bvar (c + k - 1 - i).
    assert_eq!(abstract_prefix(2, 3, &e), app(bvar(4), bvar(3)));
}

#[test]
fn level_params() {
    let e = fvar(0, sort(param(0)));
    let e = app(cnst(1, vec![param(1)]), e);
    assert_eq!(
        instantiate_level_params(&[0, 1], &[Level::Zero, param(2)], &e),
        app(cnst(1, vec![param(2)]), fvar(0, sort(Level::Zero)))
    );
    assert!(all_level_params_defined(&[0, 1], &e));
    assert!(!all_level_params_defined(&[1], &e));
    assert!(!all_level_params_defined(&[0], &e));
    assert!(all_level_params_defined(&[], &bvar(0)));
}

#[test]
fn lvl_eq_branches() {
    let m = level::max(param(0), param(1));
    let n = level::max(param(1), param(0));
    assert!(lvl_eq(&fv(0), &fv(0)));
    assert!(!lvl_eq(&fv(0), &fvar(0, c(1))));
    assert!(lvl_eq(&sort(m.clone()), &sort(n.clone())));
    assert!(!lvl_eq(&sort(param(0)), &sort(param(1))));
    assert!(lvl_eq(&cnst(0, vec![m.clone()]), &cnst(0, vec![n.clone()])));
    assert!(!lvl_eq(
        &cnst(0, vec![m.clone()]),
        &cnst(1, vec![n.clone()])
    ));
    assert!(lvl_eq(
        &app(sort(m.clone()), c(0)),
        &app(sort(n.clone()), c(0))
    ));
    assert!(lvl_eq(
        &lam(sort(m.clone()), c(0)),
        &lam(sort(n.clone()), c(0))
    ));
    assert!(lvl_eq(
        &pi(sort(m.clone()), c(0)),
        &pi(sort(n.clone()), c(0))
    ));
    assert!(!lvl_eq(
        &pi(sort(m.clone()), c(0)),
        &lam(sort(n.clone()), c(0))
    ));
    assert!(lvl_eq(
        &let_e(c(0), sort(m.clone()), c(0)),
        &let_e(c(0), sort(n.clone()), c(0))
    ));
    assert!(lvl_eq(
        &proj(0, 1, sort(m.clone())),
        &proj(0, 1, sort(n.clone()))
    ));
    assert!(!lvl_eq(
        &proj(0, 1, sort(m.clone())),
        &proj(0, 2, sort(n.clone()))
    ));
    assert!(!lvl_eq(&bvar(0), &bvar(1)));
    assert!(lvl_eq(&ty(), &ty()));
}

#[test]
fn list_rel_branches() {
    let eq = |a: &u8, b: &u8| a == b;
    assert!(list_rel(&eq, &[], &[]));
    assert!(list_rel(&eq, &[1, 2], &[1, 2]));
    assert!(!list_rel(&eq, &[1, 2], &[1, 3]));
    assert!(!list_rel(&eq, &[1], &[1, 2]));
    assert!(!list_rel(&eq, &[1, 2], &[1]));
}

#[test]
fn nat_literals_compare_by_value() {
    assert_eq!(NatLit::from_u128(0).limbs(), &[] as &[u32]);
    assert_eq!(NatLit::from_u128(1 << 40), NatLit::from_u128(1 << 40));
    assert_ne!(NatLit::from_u128(1 << 40), NatLit::from_u128(1 << 41));
}
