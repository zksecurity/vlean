//! Mutations of apartness, class majors, key matching and row selection, each rejected at the
//! premise it breaks.

mod common;

use common::vlean::*;
use common::*;

use vlean_conleche::classes::TargetMajor;
use vlean_conleche::context::{self, Context, Provider};
use vlean_conleche::env::{ConstantInfo, ConstantVal, Env};
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::judgment::apart::*;
use vlean_conleche::judgment::compare::LevelShape;
use vlean_conleche::judgment::select::*;
use vlean_conleche::judgment::At;
use vlean_conleche::layout;
use vlean_conleche::level::{self, Level};
use vlean_conleche::positivity::NestCtorNf;
use vlean_conleche::premise::PremiseId;
use vlean_conleche::search::core::Fuel;
use vlean_conleche::search::select as search;
use vlean_conleche::vlean::{Expr as V, Level as VL};

fn j(a: &'static str, b: &'static str, c: &'static str) -> Result<(), PremiseId> {
    Err(PremiseId::J(a, b, c))
}

fn sort1() -> Expr {
    Expr::Sort(level::succ(Level::Zero))
}

fn c(i: u64) -> Expr {
    Expr::Const(i, vec![])
}

/// Families 1, 2 : Sort 1 and 3, 4 : Sort 1 → Sort 1, all inductive at the stage.
fn fixture() -> (Context, Env) {
    let mut ctx = Context::empty();
    let vs1 = V::Sort(VL::Succ(Box::new(VL::Zero)));
    for i in [1, 2, 3, 4] {
        ctx.decls.is_ind.set(i, true);
        ctx.env
            .const_type
            .push((i, 0, vs1.clone(), Provider::At(0)));
    }
    let thm = |c, ty| {
        ConstantInfo::ThmInfo(ConstantVal {
            name: c,
            level_params: vec![],
            ty,
        })
    };
    let arrow = expr::pi(sort1(), sort1());
    let view = Env {
        consts: vec![
            thm(1, sort1()),
            thm(2, sort1()),
            thm(3, arrow.clone()),
            thm(4, arrow),
        ],
        tables: vec![],
    };
    (ctx, view)
}

fn at<'a>(ctx: &'a Context, view: &'a Env) -> At<'a> {
    At {
        source: &ctx.env,
        stage: ctx,
        ps: &[],
        view,
    }
}

#[test]
fn apartness_constructors() {
    let (ctx, view) = fixture();
    let at = at(&ctx, &view);
    let fuel = Fuel::default();
    // direct
    let t = search::apart(at, fuel, 0, 4, &c(1), &c(2)).expect("direct");
    assert!(matches!(t, ApartAt::Direct(..)));
    assert_eq!(apart_at(at, 0, &c(1), &c(2), &t), Ok(()));
    assert_eq!(
        apart_at(at, 0, &c(1), &c(1), &t),
        j("ApartPairAt", "", "different")
    );
    // heads
    let (x, y) = (expr::app(c(3), c(1)), expr::app(c(4), c(1)));
    let t = search::apart(at, fuel, 0, 4, &x, &y).expect("heads");
    assert!(matches!(t, ApartAt::Heads(..)), "{t:?}");
    assert_eq!(apart_at(at, 0, &x, &y, &t), Ok(()));
    assert_eq!(
        apart_at(at, 0, &c(1), &c(2), &t),
        j("ApartAt", "heads", "conclusion")
    );
    let y2 = expr::app(expr::app(c(4), c(1)), c(1));
    assert_eq!(
        apart_at(at, 0, &x, &y2, &t),
        j("ApartInert", "family", "conclusion")
    );
    // spine
    let (x, y) = (expr::app(c(3), c(1)), expr::app(c(3), c(2)));
    let t = search::apart(at, fuel, 0, 4, &x, &y).expect("spine");
    let ApartAt::Spine(pair, args) = &t else {
        panic!("{t:?}")
    };
    assert_eq!(apart_at(at, 0, &x, &y, &t), Ok(()));
    let y3 = expr::app(c(4), c(2));
    let spine3 = ApartAt::Spine(
        Box::new(search::pair(at, fuel, 0, &x, &y3).unwrap()),
        args.clone(),
    );
    assert_eq!(
        apart_at(at, 0, &x, &y3, &spine3),
        j("ApartAt", "spine", "heads")
    );
    let pair_l = *pair.clone();
    let x4 = expr::app(expr::app(c(3), c(1)), c(1));
    let short = ApartAt::Spine(Box::new(pair_l.clone()), args.clone());
    let r = apart_at(at, 0, &x4, &y, &short);
    assert!(r.is_err(), "{r:?}");
    // args
    let skip = ApartArgsAt::Skip(LevelShape::Refl, args.clone());
    assert_eq!(
        apart_args_at(at, 0, &[c(1), c(1)], &[c(1), c(2)], &skip),
        Ok(())
    );
    assert_eq!(
        apart_args_at(at, 0, &[], &[], &skip),
        j("ApartArgsAt", "skip", "conclusion")
    );
    assert_eq!(
        apart_args_at(at, 0, &[c(1)], &[], args),
        j("ApartArgsAt", "here", "conclusion")
    );
    // pair: nonProof. Heads whose declared types are beta-redexes of arrows are typed, but their
    // types do not end in a sort, so neither side is a non-proof head.
    let mut redex_view = view.clone();
    let redex = expr::app(
        expr::lam(
            Expr::Sort(level::succ(level::succ(Level::Zero))),
            Expr::BVar(0),
        ),
        expr::pi(sort1(), sort1()),
    );
    for k in [2, 3] {
        let ConstantInfo::ThmInfo(cv) = &view.consts[k] else {
            panic!()
        };
        redex_view.consts[k] = ConstantInfo::ThmInfo(ConstantVal {
            ty: redex.clone(),
            ..cv.clone()
        });
    }
    let at0 = At {
        view: &redex_view,
        ..at
    };
    let (x, y) = (expr::app(c(3), c(1)), expr::app(c(4), c(1)));
    let mut forced = search::pair(at, fuel, 0, &x, &y).unwrap();
    let lt = vlean_conleche::search::core::infer(at0, fuel, 64, 0, &x)
        .unwrap()
        .1;
    let rt = vlean_conleche::search::core::infer(at0, fuel, 64, 0, &y)
        .unwrap()
        .1;
    forced.left_typed = lt;
    forced.right_typed = rt;
    assert_eq!(
        apart_pair_at(at0, 0, &x, &y, &forced),
        j("ApartPairAt", "", "nonProof")
    );
}

#[test]
fn apart_atoms_and_direct_shapes() {
    let (ctx, _) = fixture();
    let st = &ctx;
    let fv = |i| expr::fvar(i, sort1());
    let fam = |ty: u64| {
        ApartInert::Family(vlean_conleche::judgment::norm::Typed {
            arity: 0,
            provider: 0,
            template: V::Sort(VL::Succ(Box::new(VL::Zero))),
        })
        .with(ty)
    };
    assert_eq!(apart_inert(st, &fv(0), &ApartInert::Fvar), Ok(()));
    assert_eq!(
        apart_inert(st, &c(1), &ApartInert::Fvar),
        j("ApartInert", "fvar", "conclusion")
    );
    assert_eq!(apart_inert(st, &c(1), &fam(1)), Ok(()));
    assert_eq!(
        apart_inert(st, &fv(0), &fam(1)),
        j("ApartInert", "family", "conclusion")
    );
    assert_eq!(
        apart_inert(st, &c(9), &fam(1)),
        j("ApartInert", "family", "typed")
    );
    let mut st2 = ctx.clone();
    st2.decls.is_ind.set(1, false);
    assert_eq!(
        apart_inert(&st2, &c(1), &fam(1)),
        j("ApartInert", "family", "inductiveSlot")
    );
    let app = ApartInert::App(Box::new(fam(3)));
    assert_eq!(apart_inert(st, &expr::app(c(3), c(1)), &app), Ok(()));
    assert_eq!(
        apart_inert(st, &c(3), &app),
        j("ApartInert", "app", "conclusion")
    );
    use DirectApart as D;
    let a = expr::app(c(3), c(1));
    let a2 = expr::app(a.clone(), c(1));
    let cases = [
        (D::Fvars, fv(0), fv(1), fv(0), "fvars", "different"),
        (D::Consts, c(1), c(2), c(1), "consts", "different"),
        (D::FvarConst, fv(0), c(1), fv(1), "fvarConst", "conclusion"),
        (D::ConstFvar, c(1), fv(0), c(2), "constFvar", "conclusion"),
        (D::FvarApp, fv(0), a.clone(), fv(1), "fvarApp", "conclusion"),
        (
            D::AppFvar,
            a.clone(),
            fv(0),
            a.clone(),
            "appFvar",
            "conclusion",
        ),
        (D::ConstApp, c(1), a.clone(), c(2), "constApp", "conclusion"),
        (
            D::AppConst,
            a.clone(),
            c(1),
            a.clone(),
            "appConst",
            "conclusion",
        ),
        (
            D::Lengths,
            a.clone(),
            a2.clone(),
            a.clone(),
            "lengths",
            "different",
        ),
    ];
    for (t, x, y, y_bad, r, p) in cases {
        assert_eq!(direct_apart(&x, &y, t), Ok(()), "{t:?}");
        assert_eq!(direct_apart(&x, &y_bad, t), j("DirectApart", r, p), "{t:?}");
    }
    // heads data: a sort-typed atom whose sort is Prop is refused.
    let (ctx, mut view) = fixture();
    let at_ = at(&ctx, &view);
    let fuel = Fuel::default();
    let data = search::head_data(at_, fuel, 0, &c(1)).unwrap();
    assert_eq!(apart_head_data(at_, 0, &c(1), &data), Ok(()));
    let bad = ApartHeadData {
        u: Level::Zero,
        ..data.clone()
    };
    assert_eq!(
        apart_head_data(at_, 0, &c(1), &bad),
        j("InferAt", "sort", "conclusion")
    );
    view.consts[0] = ConstantInfo::ThmInfo(ConstantVal {
        name: 1,
        level_params: vec![],
        ty: c(2),
    });
    let at_ = at(&ctx, &view);
    let bad = ApartHeadData {
        ty: c(2),
        ..data.clone()
    };
    assert_eq!(
        apart_head_data(at_, 0, &c(1), &bad),
        j("ApartHeadData", "", "endsInSort")
    );
    // `nonProp` follows from the other premises: a type ending in a sort has a sort
    // `imax … (succ …)`, never equivalent to zero. It has no separate mutation.
    // heads: equal atoms
    let (ctx, view) = fixture();
    let at_ = at(&ctx, &view);
    let h = search::heads(at_, fuel, 0, &c(3), &c(4)).unwrap();
    assert_eq!(apart_heads_at(at_, 0, &c(3), &c(4), &h), Ok(()));
    assert_eq!(
        apart_heads_at(at_, 0, &c(3), &c(3), &h),
        j("ApartHeadsAt", "", "different")
    );
    let empty = Env::default();
    let at0 = At {
        view: &empty,
        ..at_
    };
    assert_eq!(
        apart_heads_at(at0, 0, &c(3), &c(4), &h),
        j("ApartHeadsAt", "", "nonProof")
    );
}

trait With {
    fn with(self, slot: u64) -> Self;
}

impl With for ApartInert {
    fn with(self, _: u64) -> Self {
        self
    }
}

struct Example {
    src: layout::Sources,
    p: vlean_conleche::block::PublicBlock,
    w: layout::RelaxedWitness,
    before: Context,
}

fn example(id: &str) -> Example {
    let defs = load_defs(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/nested.sexp"
    ));
    let d = D { defs: &defs };
    Example {
        src: d.sources(&defs[&format!("src-{id}")]),
        p: d.public(&defs[&format!("pb-{id}")]),
        w: d.witness(&defs[&format!("w-{id}")]),
        before: d.context(&defs[&format!("ctx-{id}")]),
    }
}

#[test]
fn major_literal_premises() {
    let x = example("rose");
    let sh = layout::shape(&x.p, &x.w.sort);
    let fe = x.src.environment();
    let keys = vlean_conleche::classes::classes(&x.w.read);
    let mut kinds = vec![];
    for (key, m) in keys.iter().zip(&x.w.classes) {
        let key = vlean_conleche::classes::class_key_of(sh.n_p, &x.w.params, key).unwrap();
        let t = if m.member.is_some() {
            MajorLiteral::Member
        } else {
            MajorLiteral::Outside
        };
        kinds.push(t);
        assert_eq!(
            major_literal(&fe, &sh, &x.w.params, &key, &strip_m(m), t),
            Ok(())
        );
        let wrong = TargetMajor {
            n_idx: m.n_idx + 1,
            ..strip_m(m)
        };
        let r = if m.member.is_some() {
            "member"
        } else {
            "outside"
        };
        assert_eq!(
            major_literal(&fe, &sh, &x.w.params, &key, &wrong, t),
            j("MajorLiteral", r, "conclusion")
        );
        let other = if m.member.is_some() {
            MajorLiteral::Outside
        } else {
            MajorLiteral::Member
        };
        let p = if m.member.is_some() {
            "notMember"
        } else {
            "member"
        };
        let r2 = if m.member.is_some() {
            "outside"
        } else {
            "member"
        };
        assert_eq!(
            major_literal(&fe, &sh, &x.w.params, &key, m, other),
            j("MajorLiteral", r2, p)
        );
        if m.member.is_some() {
            let k2 = vlean_conleche::classes::ClassKey {
                lvls: vec![Level::Zero],
                ..key.clone()
            };
            assert_eq!(
                major_literal(&fe, &sh, &x.w.params, &k2, m, t),
                j("MajorLiteral", "member", "levels")
            );
        } else {
            let k2 = vlean_conleche::classes::ClassKey {
                ind: 9999,
                ..key.clone()
            };
            assert_eq!(
                major_literal(&fe, &sh, &x.w.params, &k2, m, t),
                j("MajorLiteral", "outside", "constructors")
            );
            let k3 = vlean_conleche::classes::ClassKey {
                ds: vec![],
                ..key.clone()
            };
            assert_eq!(
                major_literal(&fe, &sh, &x.w.params, &k3, m, t),
                j("MajorLiteral", "outside", "arity")
            );
            let k4 = vlean_conleche::classes::ClassKey {
                ds: vec![Expr::BVar(0)],
                ..key.clone()
            };
            assert_eq!(
                major_literal(&fe, &sh, &x.w.params, &k4, m, t),
                j("MajorLiteral", "outside", "scope")
            );
            let k5 = vlean_conleche::classes::ClassKey {
                ds: vec![sort1()],
                ..key.clone()
            };
            assert_eq!(
                major_literal(&fe, &sh, &x.w.params, &k5, m, t),
                j("MajorLiteral", "outside", "nested")
            );
            let mut sh2 = sh.clone();
            sh2.res_sort = Level::Zero;
            assert_eq!(
                major_literal(&fe, &sh2, &x.w.params, &key, m, t),
                j("MajorLiteral", "outside", "sameLevel")
            );
        }
    }
    assert!(kinds.contains(&MajorLiteral::Member) && kinds.contains(&MajorLiteral::Outside));
}

#[test]
fn row_selection_premises() {
    let x = example("rose");
    let sh = layout::shape(&x.p, &x.w.sort);
    let roles: vlean_conleche::block::Roles = &context::no_roles;
    let b = layout::ctor_row_bundle(&x.before, roles, &x.src, &x.p);
    let at = At {
        source: &x.before.env,
        stage: &b.stage,
        ps: &b.formals,
        view: &b.view,
    };
    let fuel = Fuel::default();
    let former_tys: Vec<Expr> = sh.formers().iter().map(|f| f.ty.clone()).collect();
    let mut rows = 0;
    for (c_, (xs, m)) in x.w.gen.ctors.iter().zip(&x.w.classes).enumerate() {
        for k in xs {
            let e = NestCtorNf {
                ctor: k.cv.name,
                lvls: m.lvls.clone(),
                ds: m.ds.clone(),
                ty: k.ty_n.clone(),
            };
            let t = search::row_select(at, fuel, &sh, &x.w.classes, &e).expect("select");
            assert_eq!(
                row_select_at(at, &sh, &x.w.gen, &x.w.read, &x.w.classes, &e, &t),
                Ok(())
            );
            let c_ = c_ as u64;
            assert_eq!(
                row_ref_at(&sh, &x.w.gen, &x.w.read, c_, k, &k.ty_n, &e),
                Ok(())
            );
            let e2 = NestCtorNf {
                ctor: 9999,
                ..e.clone()
            };
            assert_eq!(
                row_ref_at(&sh, &x.w.gen, &x.w.read, c_, k, &k.ty_n, &e2),
                j("RowRefAt", "", "ctor")
            );
            let e3 = NestCtorNf {
                ty: Expr::Sort(Level::Zero),
                ..e.clone()
            };
            let r = row_ref_at(&sh, &x.w.gen, &x.w.read, c_, k, &k.ty_n, &e3);
            if k.n_f > 0 {
                assert_eq!(r, j("RowRefAt", "", "tele"));
            }
            let k2 = vlean_conleche::generator::ClassCtor {
                kinds: vec![],
                ..k.clone()
            };
            if !k.kinds.is_empty() {
                assert_eq!(
                    row_ref_at(&sh, &x.w.gen, &x.w.read, c_, &k2, &k.ty_n, &e),
                    j("RowRefAt", "", "kinds")
                );
            }
            assert_eq!(
                row_match(at.view, &sh, &former_tys, &x.w.gen, k, &e),
                Ok(())
            );
            rows += 1;
        }
    }
    assert!(rows >= 2);
    // A non-matching class carrying the row's constructor needs its apartness.
    let m0 = &x.w.classes[0];
    let k0 = &x.w.gen.ctors[0][0];
    let e = NestCtorNf {
        ctor: k0.cv.name,
        lvls: vec![Level::Zero, Level::Zero],
        ds: m0.ds.clone(),
        ty: k0.ty_n.clone(),
    };
    let none = RowSelectAt {
        apart: vec![None; x.w.classes.len()],
    };
    assert_eq!(
        row_select_at(at, &sh, &x.w.gen, &x.w.read, &x.w.classes, &e, &none),
        j("RowSelectAt", "", "keys")
    );
    let t = search::row_select(at, fuel, &sh, &x.w.classes, &e).expect("levels apart");
    assert_eq!(
        row_select_at(at, &sh, &x.w.gen, &x.w.read, &x.w.classes, &e, &t),
        Ok(())
    );
    let wrong = RowSelectAt {
        apart: vec![Some(KeyApartAt::Params(ParamsApartAt::ShortL)); x.w.classes.len()],
    };
    assert_eq!(
        row_select_at(at, &sh, &x.w.gen, &x.w.read, &x.w.classes, &e, &wrong),
        j("KeyApartAt", "", "levels")
    );
    let lv = RowSelectAt {
        apart: vec![Some(KeyApartAt::Levels); x.w.classes.len()],
    };
    let e_same = NestCtorNf {
        ds: vec![Expr::BVar(7)],
        lvls: m0.lvls.clone(),
        ..e.clone()
    };
    assert_eq!(
        row_select_at(at, &sh, &x.w.gen, &x.w.read, &x.w.classes, &e_same, &lv),
        j("KeyApartAt", "", "levels")
    );
}

#[test]
fn parameter_apartness_premises() {
    let (ctx, view) = fixture();
    let at = at(&ctx, &view);
    let id = |e: &Expr| e.clone();
    let pf = [expr::fvar(0, sort1())];
    let open = ParamApartAt::Open;
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &Expr::BVar(0), &c(1), &open),
        Ok(())
    );
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &c(2), &c(1), &open),
        j("ParamApartAt", "open_", "scope")
    );
    let rigid =
        ParamApartAt::Rigid(search::apart(at, Fuel::default(), 1, 4, &c(1), &c(2)).unwrap());
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &c(1), &c(2), &rigid),
        Ok(())
    );
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &Expr::BVar(0), &c(2), &rigid),
        j("ParamApartAt", "rigid", "leftBound")
    );
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &c(1), &Expr::BVar(0), &rigid),
        j("ParamApartAt", "rigid", "rightBound")
    );
    let far = expr::fvar(3, sort1());
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &far, &c(2), &rigid),
        j("ParamApartAt", "rigid", "leftFree")
    );
    assert_eq!(
        param_apart_at(at, &id, &pf, 1, &c(1), &far, &rigid),
        j("ParamApartAt", "rigid", "rightFree")
    );
    let here = ParamsApartAt::Here(open.clone());
    assert_eq!(
        params_apart_at(at, &id, &pf, 1, &[Expr::BVar(0)], &[c(1)], &here),
        Ok(())
    );
    assert_eq!(
        params_apart_at(at, &id, &pf, 1, &[], &[c(1)], &here),
        j("ParamsApartAt", "here", "conclusion")
    );
    let skip = ParamsApartAt::Skip(Box::new(here.clone()));
    assert_eq!(
        params_apart_at(
            at,
            &id,
            &pf,
            1,
            &[c(1), Expr::BVar(0)],
            &[c(1), c(1)],
            &skip
        ),
        Ok(())
    );
    assert_eq!(
        params_apart_at(
            at,
            &id,
            &pf,
            1,
            &[c(2), Expr::BVar(0)],
            &[c(1), c(1)],
            &skip
        ),
        j("ParamsApartAt", "skip", "same")
    );
    assert_eq!(
        params_apart_at(at, &id, &pf, 1, &[], &[c(1)], &ParamsApartAt::ShortL),
        Ok(())
    );
    assert_eq!(
        params_apart_at(at, &id, &pf, 1, &[c(1)], &[c(1)], &ParamsApartAt::ShortL),
        j("ParamsApartAt", "shortL", "conclusion")
    );
    assert_eq!(
        params_apart_at(at, &id, &pf, 1, &[c(1)], &[], &ParamsApartAt::ShortR),
        Ok(())
    );
    assert_eq!(
        params_apart_at(at, &id, &pf, 1, &[], &[], &ParamsApartAt::ShortR),
        j("ParamsApartAt", "shortR", "conclusion")
    );
}

#[test]
fn recursive_leaf_premises_of_row_reference_and_match() {
    let x = example("rose");
    let sh = layout::shape(&x.p, &x.w.sort);
    let roles: vlean_conleche::block::Roles = &context::no_roles;
    let b = layout::ctor_row_bundle(&x.before, roles, &x.src, &x.p);
    let former_tys: Vec<Expr> = sh.formers().iter().map(|f| f.ty.clone()).collect();
    // A constructor with a recursive field, and its row.
    let (c, k, m) =
        x.w.gen
            .ctors
            .iter()
            .enumerate()
            .find_map(|(c, xs)| {
                xs.iter()
                    .find(|k| {
                        k.kinds.iter().any(|f| {
                            matches!(f, vlean_conleche::generator::ClassField::Recursive(..))
                        })
                    })
                    .map(|k| (c, k.clone(), x.w.classes[c].clone()))
            })
            .expect("a recursive field");
    let row = NestCtorNf {
        ctor: k.cv.name,
        lvls: m.lvls.clone(),
        ds: m.ds.clone(),
        ty: k.ty_n.clone(),
    };
    assert_eq!(
        row_match(&b.view, &sh, &former_tys, &x.w.gen, &k, &row),
        Ok(())
    );
    assert_eq!(
        row_ref_at(&sh, &x.w.gen, &x.w.read, c as u64, &k, &k.ty_n, &row),
        Ok(())
    );
    // The recursive field's type, rewritten: `f` maps the field's leaf `I args` to a new leaf.
    let field = k
        .kinds
        .iter()
        .position(|f| matches!(f, vlean_conleche::generator::ClassField::Recursive(..)))
        .unwrap();
    let rewrite = |f: &dyn Fn(&Expr) -> Expr| {
        let (mut doms, res) = expr::pi_binders(&k.ty_n);
        doms[field] = f(&doms[field]);
        doms.iter()
            .rev()
            .fold(res, |acc, d| expr::pi(d.clone(), acc))
    };
    // `keyMatch`: the leaf's parameter is a sort, not the class's.
    let ty = rewrite(&|d| {
        let args = expr::get_app_args(d);
        let mut args2 = args.clone();
        args2[0] = Expr::Sort(Level::Zero);
        expr::mk_app_n(expr::get_app_fn(d).clone(), &args2)
    });
    let e = NestCtorNf {
        ty: ty.clone(),
        ..row.clone()
    };
    assert_eq!(
        row_match(&b.view, &sh, &former_tys, &x.w.gen, &k, &e),
        j("RowMatch", "", "keyMatch")
    );
    // `head`: the leaf's head is not the class's family.
    let ty = rewrite(&|d| expr::mk_app_n(Expr::Const(999, vec![]), &expr::get_app_args(d)));
    let e = NestCtorNf {
        ty: ty.clone(),
        ..row.clone()
    };
    assert_eq!(
        row_match(&b.view, &sh, &former_tys, &x.w.gen, &k, &e),
        j("RowMatch", "", "head")
    );
    // `leaf`: the field has fewer binders than the recursive telescope claims.
    let mut k2 = k.clone();
    k2.kinds[field] = match k2.kinds[field] {
        vlean_conleche::generator::ClassField::Recursive(t, tele) => {
            vlean_conleche::generator::ClassField::Recursive(t, tele + 1)
        }
        ref other => other.clone(),
    };
    assert_eq!(
        row_match(&b.view, &sh, &former_tys, &x.w.gen, &k2, &row),
        j("RowMatch", "", "leaf")
    );
    // `RowRefAt` leaf: the walked datum and the row agree on a head other than the class's family,
    // which still mentions a member (so the tele and kinds premises hold).
    let k3 = vlean_conleche::generator::ClassCtor {
        ty_n: ty.clone(),
        ..k.clone()
    };
    let e = NestCtorNf { ty, ..row.clone() };
    assert_eq!(
        row_ref_at(&sh, &x.w.gen, &x.w.read, c as u64, &k3, &k3.ty_n, &e),
        j("RowRefAt", "", "leaf")
    );
}
