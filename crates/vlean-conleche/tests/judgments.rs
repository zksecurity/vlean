//! One accepted instance and one mutation per constructor of the auxiliary judgments, the
//! mutation rejected at exactly the premise it breaks.

use std::rc::Rc;

use vlean_conleche::context::{Context, Provider, SlotKind, StringPin};
use vlean_conleche::env::{ConstantInfo, ConstantVal, Env, ReducibilityHint};
use vlean_conleche::expr::{self, Expr, Literal, NatLit};
use vlean_conleche::judgment::compare::*;
use vlean_conleche::judgment::infer::*;
use vlean_conleche::judgment::norm::*;
use vlean_conleche::judgment::At;
use vlean_conleche::level::{self, Level};
use vlean_conleche::premise::PremiseId;
use vlean_conleche::search::core as search;
use vlean_conleche::vlean::{Expr as V, Level as VL};

fn j(a: &'static str, b: &'static str, c: &'static str) -> Result<(), PremiseId> {
    Err(PremiseId::J(a, b, c))
}

fn sort1() -> Expr {
    Expr::Sort(level::succ(Level::Zero))
}

fn vsort1() -> V {
    V::Sort(VL::Succ(Box::new(VL::Zero)))
}

/// Slot 1: a family `F : Sort 1`; slot 2: an axiom `A : Sort 1`; slot 3: an alias `N := F`;
/// slot 4: the wrapper `W.{u} : (α : Sort u) → α → Sort u := fun α _ => α`; slots 5, 6: the
/// `Nat` constructors; slot 7: `Nat` itself; slot 8: `String`.
struct Fixture {
    ctx: Context,
    view: Env,
}

fn fixture() -> Fixture {
    let mut ctx = Context::empty();
    let s = &mut ctx.env;
    for c in [1, 2, 5, 6, 7, 8] {
        s.const_type.push((c, 0, vsort1(), Provider::At(0)));
    }
    ctx.decls.is_ind.set(1, true);
    s.kind.set(2, SlotKind::AxiomSlot);
    s.nat_ctor_address.set(5, Some(false));
    s.nat_ctor_address.set(6, Some(true));
    s.nat_address.set(7, true);
    s.string_address.set(8, Some(StringPin::StringType));
    let thm = |c, ty| {
        ConstantInfo::ThmInfo(ConstantVal {
            name: c,
            level_params: vec![],
            ty,
        })
    };
    let u = Expr::Sort(Level::Param(0));
    let wrapper = ConstantInfo::DefnInfo(
        ConstantVal {
            name: 4,
            level_params: vec![0],
            ty: expr::pi(u.clone(), expr::pi(Expr::BVar(0), u.clone())),
        },
        expr::lam(u, expr::lam(Expr::BVar(0), Expr::BVar(1))),
        ReducibilityHint::Abbrev,
    );
    let alias = ConstantInfo::DefnInfo(
        ConstantVal {
            name: 3,
            level_params: vec![],
            ty: sort1(),
        },
        Expr::Const(1, vec![]),
        ReducibilityHint::Abbrev,
    );
    Fixture {
        ctx,
        view: Env {
            consts: vec![thm(1, sort1()), thm(2, sort1()), alias, wrapper],
            tables: vec![],
        },
    }
}

impl Fixture {
    fn at(&self) -> At<'_> {
        At {
            source: &self.ctx.env,
            stage: &self.ctx,
            ps: &[0],
            view: &self.view,
        }
    }
}

fn c(i: u64) -> Expr {
    Expr::Const(i, vec![])
}

/// The type fact of every typed fixture slot: `constType c 0 (Sort 1) 0`.
fn typed(_slot: u64) -> Typed {
    Typed {
        arity: 0,
        provider: 0,
        template: vsort1(),
    }
}

#[test]
fn head_reduction_constructors() {
    let lam = expr::lam(sort1(), Expr::BVar(0));
    let redex = expr::app(lam.clone(), c(1));
    assert_eq!(head_reduction(&c(1), &c(1), &HeadReduction::Refl), Ok(()));
    assert_eq!(
        head_reduction(&c(1), &c(2), &HeadReduction::Refl),
        j("HeadReduction", "refl", "conclusion")
    );
    assert_eq!(head_reduction(&redex, &c(1), &HeadReduction::Beta), Ok(()));
    assert_eq!(
        head_reduction(&redex, &c(2), &HeadReduction::Beta),
        j("HeadReduction", "beta", "conclusion")
    );
    let letv = expr::let_e(sort1(), c(1), Expr::BVar(0));
    assert_eq!(head_reduction(&letv, &c(1), &HeadReduction::Zeta), Ok(()));
    assert_eq!(
        head_reduction(&redex, &c(1), &HeadReduction::Zeta),
        j("HeadReduction", "zeta", "conclusion")
    );
    let outer = expr::app(redex.clone(), c(2));
    let step = HeadReduction::App(Box::new(HeadReduction::Beta));
    assert_eq!(
        head_reduction(&outer, &expr::app(c(1), c(2)), &step),
        Ok(())
    );
    assert_eq!(
        head_reduction(&outer, &expr::app(c(1), c(1)), &step),
        j("HeadReduction", "app", "conclusion")
    );
    let tr = HeadReduction::Trans(
        c(1),
        Box::new(HeadReduction::Beta),
        Box::new(HeadReduction::Refl),
    );
    assert_eq!(head_reduction(&redex, &c(1), &tr), Ok(()));
    let bad = HeadReduction::Trans(
        c(2),
        Box::new(HeadReduction::Beta),
        Box::new(HeadReduction::Refl),
    );
    assert_eq!(
        head_reduction(&redex, &c(1), &bad),
        j("HeadReduction", "beta", "conclusion")
    );
}

#[test]
fn inert_and_rigid_constructors() {
    let fx = fixture();
    let st = &fx.ctx;
    let fam = V::App(Rc::new(V::Const(1, vec![])), Rc::new(vsort1()));
    let ax = V::Const(2, vec![]);
    let fv = V::App(Rc::new(V::FVar(0, Rc::new(vsort1()))), Rc::new(vsort1()));
    let pi = V::Pi(Rc::new(vsort1()), Rc::new(vsort1()));
    let lam = V::Lam(Rc::new(vsort1()), Rc::new(vsort1()));
    assert_eq!(inert(st, &vsort1(), &Inert::Sort), Ok(()));
    assert_eq!(
        inert(st, &pi, &Inert::Sort),
        j("Inert", "sort", "conclusion")
    );
    assert_eq!(inert(st, &pi, &Inert::Pi), Ok(()));
    assert_eq!(inert(st, &lam, &Inert::Pi), j("Inert", "pi", "conclusion"));
    assert_eq!(inert(st, &lam, &Inert::Lam), Ok(()));
    assert_eq!(inert(st, &pi, &Inert::Lam), j("Inert", "lam", "conclusion"));
    assert_eq!(inert(st, &fv, &Inert::Fvar), Ok(()));
    assert_eq!(inert(st, &fam, &Inert::Fvar), j("Inert", "fvar", "spine"));
    assert_eq!(inert(st, &fam, &Inert::Family(typed(1))), Ok(()));
    assert_eq!(
        inert(st, &fv, &Inert::Family(typed(1))),
        j("Inert", "family", "spine")
    );
    let wrong = Typed {
        arity: 1,
        ..typed(1)
    };
    assert_eq!(
        inert(st, &fam, &Inert::Family(wrong.clone())),
        j("Inert", "family", "typed")
    );
    assert_eq!(
        inert(st, &ax, &Inert::Family(typed(2))),
        j("Inert", "family", "inductiveSlot")
    );
    assert_eq!(inert(st, &ax, &Inert::Constant(typed(2))), Ok(()));
    assert_eq!(
        inert(st, &fv, &Inert::Constant(typed(2))),
        j("Inert", "constant", "spine")
    );
    assert_eq!(
        inert(st, &ax, &Inert::Constant(wrong.clone())),
        j("Inert", "constant", "typed")
    );
    assert_eq!(
        inert(st, &fam, &Inert::Constant(typed(1))),
        j("Inert", "constant", "stuck")
    );
    let mut st2 = fx.ctx.clone();
    st2.env.eliminator.set(2, true);
    assert_eq!(
        inert(&st2, &ax, &Inert::Constant(typed(2))),
        j("Inert", "constant", "noEliminator")
    );
    let mut st3 = fx.ctx.clone();
    st3.env.nat_op_class.set(2, 1);
    assert_eq!(
        inert(&st3, &ax, &Inert::Constant(typed(2))),
        j("Inert", "constant", "noNatOp")
    );
    assert_eq!(rigid_term(st, &pi, &RigidTerm::Pi), Ok(()));
    assert_eq!(
        rigid_term(st, &lam, &RigidTerm::Pi),
        j("RigidTerm", "pi", "conclusion")
    );
    assert_eq!(rigid_term(st, &fv, &RigidTerm::Fvar), Ok(()));
    assert_eq!(
        rigid_term(st, &ax, &RigidTerm::Fvar),
        j("RigidTerm", "fvar", "spine")
    );
    assert_eq!(rigid_term(st, &fam, &RigidTerm::Family(typed(1))), Ok(()));
    assert_eq!(
        rigid_term(st, &fv, &RigidTerm::Family(typed(1))),
        j("RigidTerm", "family", "spine")
    );
    assert_eq!(
        rigid_term(st, &fam, &RigidTerm::Family(wrong)),
        j("RigidTerm", "family", "typed")
    );
    assert_eq!(
        rigid_term(st, &ax, &RigidTerm::Family(typed(2))),
        j("RigidTerm", "family", "inductiveSlot")
    );
    // The raw readings: the raw term must encode to the judged term.
    let raw = RawInert {
        raw: V::Const(1, vec![]),
        inert: Inert::Family(typed(1)),
    };
    assert_eq!(raw_inert(st, &[0], &c(1), &raw), Ok(()));
    assert_eq!(
        raw_inert(st, &[0], &c(2), &raw),
        j("RawInert", "", "encode")
    );
    let er = EncodedRigid {
        raw: V::Const(1, vec![]),
        rigid: RigidTerm::Family(typed(1)),
    };
    assert_eq!(encoded_rigid(st, &[0], &c(1), &er), Ok(()));
    assert_eq!(
        encoded_rigid(st, &[0], &c(2), &er),
        j("EncodedRigid", "", "encode")
    );
    let open = expr::app(c(1), Expr::BVar(0));
    assert_eq!(
        encoded_rigid(st, &[0], &open, &er),
        j("EncodedRigid", "", "looseBVarsBounded")
    );
}

#[test]
fn definition_path_and_normal_forms() {
    let fx = fixture();
    let (st, view) = (&fx.ctx, &fx.view);
    let er = EncodedRigid {
        raw: V::Const(1, vec![]),
        rigid: RigidTerm::Family(typed(1)),
    };
    let stop = DefinitionPath::Stop {
        steps: HeadReduction::Refl,
        rigid: er.clone(),
    };
    assert_eq!(
        definition_path(st, &[0], view, 0, &c(1), &c(1), &stop),
        Ok(())
    );
    assert_eq!(
        definition_path(st, &[0], view, 1, &c(1), &c(1), &stop),
        j("DefinitionPath", "stop", "conclusion")
    );
    let Some(ConstantInfo::DefnInfo(cv, value, hint)) = view.find(3) else {
        panic!()
    };
    let delta = |c_: u64, us: Vec<Level>, cv: ConstantVal| DefinitionPath::Delta {
        h: Expr::Const(c_, us.clone()),
        steps: HeadReduction::Refl,
        c: c_,
        us,
        args: vec![],
        cv,
        value: value.clone(),
        hint: hint.clone(),
        rest: Box::new(stop.clone()),
    };
    let ok = delta(3, vec![], cv.clone());
    assert_eq!(
        definition_path(st, &[0], view, 1, &c(3), &c(1), &ok),
        Ok(())
    );
    assert_eq!(
        definition_path(st, &[0], view, 0, &c(3), &c(1), &ok),
        j("DefinitionPath", "delta", "conclusion")
    );
    let DefinitionPath::Delta {
        steps,
        c: c3,
        us,
        cv: cv3,
        value: v3,
        hint: h3,
        rest,
        ..
    } = ok.clone()
    else {
        panic!()
    };
    let bad_head = DefinitionPath::Delta {
        h: c(3),
        steps,
        c: c3,
        us,
        args: vec![c(1)],
        cv: cv3.clone(),
        value: v3,
        hint: h3,
        rest,
    };
    assert_eq!(
        definition_path(st, &[0], view, 1, &c(3), &c(1), &bad_head),
        j("DefinitionPath", "delta", "head")
    );
    let bad_cv = ConstantVal { ty: c(1), ..cv3 };
    assert_eq!(
        definition_path(st, &[0], view, 1, &c(3), &c(1), &delta(3, vec![], bad_cv)),
        j("DefinitionPath", "delta", "stored")
    );
    let poly = delta(3, vec![Level::Zero], cv);
    let Expr::Const(..) = c(3) else { panic!() };
    assert_eq!(
        definition_path(
            st,
            &[0],
            view,
            1,
            &Expr::Const(3, vec![Level::Zero]),
            &c(1),
            &poly
        ),
        j("DefinitionPath", "delta", "arity")
    );
    let at = fx.at();
    assert_eq!(
        normal_at(at, &c(3), &c(1), &NormalAt::Path(1, ok.clone())),
        Ok(())
    );
    assert_eq!(
        normal_at(
            at,
            &c(3),
            &c(1),
            &NormalAt::Path(NORMALIZATION_LIMIT + 1, ok)
        ),
        j("NormalAt", "", "limit")
    );
}

#[test]
fn comparison_constructors() {
    let fx = fixture();
    let at = fx.at();
    let s0 = Expr::Sort(Level::Zero);
    let smax = Expr::Sort(level::max(Level::Zero, Level::Zero));
    assert_eq!(level_shape(&s0, &s0, &LevelShape::Refl), Ok(()));
    assert_eq!(
        level_shape(&s0, &sort1(), &LevelShape::Refl),
        j("LevelShape", "refl", "conclusion")
    );
    assert_eq!(level_shape(&s0, &smax, &LevelShape::Sort), Ok(()));
    assert_eq!(
        level_shape(&s0, &sort1(), &LevelShape::Sort),
        j("LevelShape", "sort", "levels")
    );
    let p = LevelShape::Pi(Box::new(LevelShape::Sort), Box::new(LevelShape::Refl));
    assert_eq!(
        level_shape(
            &expr::pi(s0.clone(), c(1)),
            &expr::pi(smax.clone(), c(1)),
            &p
        ),
        Ok(())
    );
    assert_eq!(
        level_shape(&s0, &smax, &p),
        j("LevelShape", "pi", "conclusion")
    );

    let er = |i| EncodedRigid {
        raw: V::Const(i, vec![]),
        rigid: RigidTerm::Family(typed(i)),
    };
    let w = wrapper_app(4, &level::succ(Level::Zero), &c(1), &c(9));
    let wr = |rev| {
        let args = (4, 0, Expr::BVar(0), level::succ(Level::Zero), c(9), er(1));
        if rev {
            ScalarCompare::WrapperRev(args.0, args.1, args.2, args.3, args.4, args.5)
        } else {
            ScalarCompare::Wrapper(args.0, args.1, args.2, args.3, args.4, args.5)
        }
    };
    assert_eq!(scalar_compare(at, &c(1), &w, &wr(false)), Ok(()));
    assert_eq!(
        scalar_compare(at, &c(2), &w, &wr(false)),
        j("ScalarCompare", "wrapper", "conclusion")
    );
    assert_eq!(scalar_compare(at, &w, &c(1), &wr(true)), Ok(()));
    let wrapped = wrapper_app(4, &level::succ(Level::Zero), &c(3), &c(9));
    for (left, right, rule) in [
        (&c(3), &wrapped, "wrapperAlias"),
        (&wrapped, &c(3), "wrapperAliasRev"),
    ] {
        let mut witness = search::scalar(at, left, right).unwrap();
        assert_eq!(scalar_compare(at, left, right, &witness), Ok(()));
        for (params, ty) in [(vec![0], sort1()), (vec![], c(1))] {
            let mut view = fx.view.clone();
            let ConstantInfo::DefnInfo(cv, _, _) = &mut view.consts[2] else {
                unreachable!()
            };
            cv.level_params = params;
            cv.ty = ty;
            let bad = At { view: &view, ..at };
            assert!(search::scalar(bad, left, right).is_none());
            assert_eq!(
                scalar_compare(bad, left, right, &witness),
                j("ScalarCompare", rule, "alias")
            );
        }
        let ty = Expr::Const(3, vec![Level::Zero]);
        let app = wrapper_app(4, &level::succ(Level::Zero), &ty, &c(9));
        let (x, y) = if left == &wrapped {
            (&app, &ty)
        } else {
            (&ty, &app)
        };
        assert!(search::scalar(at, x, y).is_none());
        assert_eq!(
            scalar_compare(at, x, y, &witness),
            j("ScalarCompare", rule, "conclusion")
        );
        match &mut witness {
            ScalarCompare::WrapperAlias(_, _, _, _, _, body, _)
            | ScalarCompare::WrapperAliasRev(_, _, _, _, _, body, _) => *body = c(2),
            _ => panic!("expected {rule}"),
        }
        assert_eq!(
            scalar_compare(at, left, right, &witness),
            j("ScalarCompare", rule, "alias")
        );
    }
    let bad = ScalarCompare::Wrapper(4, 0, c(1), level::succ(Level::Zero), c(9), er(1));
    assert_eq!(
        scalar_compare(at, &c(1), &w, &bad),
        j("ScalarCompare", "wrapper", "stored")
    );
    let bad_rev =
        ScalarCompare::WrapperRev(3, 0, Expr::BVar(0), level::succ(Level::Zero), c(9), er(1));
    let w3 = wrapper_app(3, &level::succ(Level::Zero), &c(1), &c(9));
    assert_eq!(
        scalar_compare(at, &w3, &c(1), &bad_rev),
        j("ScalarCompare", "wrapperRev", "stored")
    );
    assert_eq!(
        scalar_compare(at, &c(3), &c(1), &ScalarCompare::Alias(3, er(1))),
        Ok(())
    );
    assert_eq!(
        scalar_compare(at, &c(2), &c(1), &ScalarCompare::Alias(3, er(1))),
        j("ScalarCompare", "alias", "conclusion")
    );
    assert_eq!(
        scalar_compare(at, &c(4), &c(1), &ScalarCompare::Alias(4, er(1))),
        j("ScalarCompare", "alias", "stored")
    );
    assert_eq!(
        scalar_compare(at, &c(1), &c(3), &ScalarCompare::AliasRev(3, er(1))),
        Ok(())
    );
    assert_eq!(
        scalar_compare(at, &c(2), &c(3), &ScalarCompare::AliasRev(3, er(1))),
        j("ScalarCompare", "aliasRev", "stored")
    );
    let redex = expr::app(expr::lam(sort1(), Expr::BVar(0)), c(1));
    let head = ScalarCompare::Head(c(1), er(1), HeadReduction::Beta, HeadReduction::Refl);
    assert_eq!(scalar_compare(at, &redex, &c(1), &head), Ok(()));
    let open = ScalarCompare::Head(
        Expr::BVar(0),
        er(1),
        HeadReduction::Refl,
        HeadReduction::Refl,
    );
    assert_eq!(
        scalar_compare(at, &Expr::BVar(0), &Expr::BVar(0), &open),
        j("EncodedRigid", "", "looseBVarsBounded")
    );
    // Neither side has a non-proof head: an unknown constant 9 reduces to itself.
    let mut st = fx.ctx.clone();
    st.decls.is_ind.set(9, true);
    st.env.const_type.push((9, 0, vsort1(), Provider::At(0)));
    let at9 = At {
        stage: &st,
        source: &st.env,
        ..at
    };
    let h9 = ScalarCompare::Head(
        c(9),
        EncodedRigid {
            raw: V::Const(9, vec![]),
            rigid: RigidTerm::Family(typed(9)),
        },
        HeadReduction::Refl,
        HeadReduction::Refl,
    );
    assert_eq!(
        scalar_compare(at9, &c(9), &c(9), &h9),
        j("ScalarCompare", "head", "nonProof")
    );

    // Pi telescopes.
    let pi2 = |a: Expr, b: Expr, r: Expr| expr::pi(a, expr::pi(b, r));
    let x = pi2(c(1), c(1), c(1));
    let y = pi2(c(3), c(1), c(1));
    let alias = CompareDerivation::Scalar(ScalarCompare::Alias(3, er(1)));
    let refl = || {
        Box::new(CompareDerivation::Scalar(ScalarCompare::Levels(
            LevelShape::Refl,
        )))
    };
    let tele = TelescopeComparison::Next(
        Box::new(CompareDerivation::Scalar(ScalarCompare::AliasRev(3, er(1)))),
        Box::new(TelescopeComparison::Last(refl(), refl())),
    );
    let cmp = CompareDerivation::Pi(Box::new(tele.clone()));
    assert_eq!(compare_derivation(at, 2, 0, &x, &y, &cmp), Ok(()));
    assert_eq!(
        compare_derivation(at, 0, 0, &x, &y, &cmp),
        j("CompareDerivation", "pi", "conclusion")
    );
    assert_eq!(
        compare_derivation(at, 1, 0, &x, &y, &cmp),
        j("TelescopeComparison", "next", "conclusion")
    );
    let early = CompareDerivation::Pi(Box::new(TelescopeComparison::Last(refl(), refl())));
    assert_eq!(
        compare_derivation(at, 2, 0, &x, &x, &early),
        j("TelescopeComparison", "last", "terminal")
    );
    assert_eq!(
        compare_at(
            at,
            0,
            &c(3),
            &c(1),
            &CompareAt {
                fuel: 0,
                deriv: alias.clone()
            }
        ),
        Ok(())
    );
    assert_eq!(
        compare_at(
            at,
            0,
            &c(3),
            &c(1),
            &CompareAt {
                fuel: COMPARISON_LIMIT + 1,
                deriv: alias
            }
        ),
        j("CompareAt", "", "limit")
    );
}

#[test]
fn inference_constructors() {
    let fx = fixture();
    let at = fx.at();
    let ok = |d, e: &Expr| {
        let (ty, t) = search::infer(at, search::Fuel::default(), 64, d, e).expect("search");
        assert_eq!(infer_at(at, d, e, &ty, &t), Ok(()), "{e:?}");
        (ty, t)
    };
    // sort, const, fvar, pi, lam, let, app
    let (_, t) = ok(0, &sort1());
    assert_eq!(
        infer_at(at, 0, &sort1(), &sort1(), &t),
        j("InferAt", "sort", "conclusion")
    );
    let fv = expr::fvar(0, c(1));
    let (_, t) = ok(1, &fv);
    assert_eq!(
        infer_at(at, 0, &fv, &c(1), &t),
        j("InferAt", "fvar", "scope")
    );
    let (_, t) = ok(0, &c(1));
    assert_eq!(
        infer_at(at, 0, &c(9), &sort1(), &t),
        j("InferAt", "const", "stored")
    );
    assert_eq!(
        infer_at(at, 0, &Expr::Const(1, vec![Level::Zero]), &sort1(), &t),
        j("InferAt", "const", "arity")
    );
    let pi = expr::pi(c(1), c(1));
    let (ty, t) = ok(0, &pi);
    assert_eq!(
        infer_at(at, 0, &pi, &sort1(), &t),
        j("InferAt", "pi", "conclusion")
    );
    let InferAt::Pi {
        td,
        tr,
        u,
        v,
        domain,
        dn,
        range,
        ..
    } = t
    else {
        panic!()
    };
    let rn = HeadNormal {
        red: HeadReduction::Beta,
        inert: dn.inert.clone(),
    };
    let bad_rn = InferAt::Pi {
        td,
        tr,
        u,
        v,
        domain,
        dn,
        range,
        rn,
    };
    assert_eq!(
        infer_at(at, 0, &pi, &ty, &bad_rn),
        j("HeadReduction", "beta", "conclusion")
    );
    let lam = expr::lam(c(1), Expr::BVar(0));
    let (ty, t) = ok(0, &lam);
    assert_eq!(
        infer_at(at, 0, &lam, &c(1), &t),
        j("InferAt", "lam", "conclusion")
    );
    let _ = ty;
    let x = expr::fvar(0, c(1));
    let app = expr::app(lam.clone(), x.clone());
    let (ty, t) = ok(1, &app);
    assert_eq!(
        infer_at(at, 1, &app, &c(2), &t),
        j("InferAt", "app", "conclusion")
    );
    // The argument `c 9` is not the fvar the argument's tree types.
    assert_eq!(
        infer_at(at, 1, &expr::app(lam.clone(), c(9)), &ty, &t),
        j("InferAt", "fvar", "conclusion")
    );
    let InferAt::App {
        tf,
        dom,
        body,
        ta,
        fun,
        norm,
        arg,
        ..
    } = t
    else {
        panic!()
    };
    let alias = CompareAt {
        fuel: 0,
        deriv: CompareDerivation::Scalar(ScalarCompare::Alias(
            3,
            EncodedRigid {
                raw: V::Const(1, vec![]),
                rigid: RigidTerm::Family(typed(1)),
            },
        )),
    };
    let bad = InferAt::App {
        tf,
        dom,
        body,
        ta,
        fun,
        norm,
        arg,
        agree: alias,
    };
    assert_eq!(
        infer_at(at, 1, &app, &ty, &bad),
        j("ScalarCompare", "alias", "conclusion")
    );
    let letx = expr::let_e(sort1(), c(1), Expr::BVar(0));
    let (ty, t) = ok(0, &letx);
    assert_eq!(
        infer_at(at, 0, &expr::lam(sort1(), c(1)), &ty, &t),
        j("InferAt", "letE", "conclusion")
    );
    // Literals.
    let n = Expr::Lit(Literal::NatVal(NatLit::from_u128(7)));
    let (ty, t) = ok(0, &n);
    assert_eq!(ty, c(7));
    let mut src = fx.ctx.clone();
    src.env.nat_address.set(7, false);
    let at2 = At {
        source: &src.env,
        ..at
    };
    assert_eq!(
        infer_at(at2, 0, &n, &ty, &t),
        j("InferAt", "nat", "address")
    );
    let mut src = fx.ctx.clone();
    src.env.nat_ctor_address.set(6, None);
    let at2 = At {
        source: &src.env,
        ..at
    };
    assert_eq!(
        infer_at(at2, 0, &n, &ty, &t),
        j("InferAt", "nat", "support")
    );
    let InferAt::Nat(l) = &t else { panic!() };
    let bad = InferAt::Nat(LitSlot {
        provider: 1,
        ..l.clone()
    });
    assert_eq!(
        infer_at(at, 0, &n, &ty, &bad),
        j("InferAt", "nat", "stored")
    );
    // `natBounded` is `literalWordCount n ≤ 2^24`; a refused literal has over 2^27 bytes, so only
    // the word count is exercised here.
    for (v, w) in [
        (0u128, 1),
        (255, 1),
        (1 << 63, 1),
        (1 << 64, 2),
        (u128::MAX, 2),
    ] {
        assert_eq!(literal_word_count(&NatLit::from_u128(v)), w, "{v}");
    }
    assert_eq!(
        infer_at(at, 0, &n, &c(8), &t),
        j("InferAt", "nat", "conclusion")
    );
    let s = Expr::Lit(Literal::StrVal("x".into()));
    let mut st = fx.ctx.clone();
    for (c_, pin, ar) in [
        (10, StringPin::OfList, 0),
        (11, StringPin::ListNil, 1),
        (12, StringPin::ListCons, 1),
        (13, StringPin::CharOfNat, 0),
    ] {
        st.env.string_address.set(c_, Some(pin));
        let ty = st.env.slot_type.at(c_);
        st.env.const_type.push((c_, ar, ty, Provider::At(0)));
    }
    let at3 = At {
        source: &st.env,
        stage: &st,
        ..at
    };
    let (ty, t) = search::infer(at3, search::Fuel::default(), 8, 0, &s).unwrap();
    assert_eq!(infer_at(at3, 0, &s, &ty, &t), Ok(()));
    assert_eq!(
        infer_at(at, 0, &s, &ty, &t),
        j("InferAt", "string", "support")
    );
    let mut st4 = st.clone();
    st4.env.string_address.set(8, None);
    let at4 = At {
        source: &st4.env,
        stage: &st4,
        ..at
    };
    assert_eq!(
        infer_at(at4, 0, &s, &ty, &t),
        j("InferAt", "string", "address")
    );
    let InferAt::String(l) = &t else { panic!() };
    let bad = InferAt::String(LitSlot {
        ty: V::BVar(0),
        ..l.clone()
    });
    assert_eq!(
        infer_at(at3, 0, &s, &ty, &bad),
        j("InferAt", "string", "stored")
    );
}

#[test]
fn spine_constructors() {
    let fx = fixture();
    let at = fx.at();
    let ty = expr::pi(c(1), expr::pi(c(1), sort1()));
    let args = [c(3), c(3)];
    // `c 3 : Sort 1` does not compare with the binder `c 1`; `fvar`s of type `c 1` do.
    let xs = [expr::fvar(0, c(1)), expr::fvar(1, c(3))];
    let t = search::spine(at, search::Fuel::default(), 2, &ty, &xs).expect("spine");
    assert_eq!(spine_at(at, 2, &ty, &xs, &t), Ok(()));
    assert_eq!(
        spine_at(at, 2, &sort1(), &xs, &t),
        j("SpineAt", "cons", "conclusion")
    );
    assert_eq!(
        spine_at(at, 2, &ty, &args, &SpineAt::Nil),
        j("SpineAt", "nil", "conclusion")
    );
    assert_eq!(spine_at(at, 2, &ty, &[], &SpineAt::Nil), Ok(()));
}
