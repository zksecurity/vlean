//! Mutations of the stream comparison and the readings, each rejected at the premise it breaks.

mod common;

use std::collections::BTreeMap;

use common::vlean::*;
use common::*;

use vlean_conleche::context::{self, Context, Provider, StringPin};
use vlean_conleche::env::{ConstantInfo, ConstantVal, Env, ProjTable, RecRuleFire};
use vlean_conleche::expr::{self, Expr, Literal, NatLit};
use vlean_conleche::install;
use vlean_conleche::judgment::compare::{CompareAt, CompareDerivation, LevelShape, ScalarCompare};
use vlean_conleche::judgment::infer::{InferAt, LitSlot};
use vlean_conleche::judgment::readings::*;
use vlean_conleche::judgment::stream::*;
use vlean_conleche::judgment::At;
use vlean_conleche::layout;
use vlean_conleche::level::{self, Level};
use vlean_conleche::premise::PremiseId;
use vlean_conleche::search::readings as search;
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

fn view() -> Env {
    let thm = |c| {
        ConstantInfo::ThmInfo(ConstantVal {
            name: c,
            level_params: vec![],
            ty: sort1(),
        })
    };
    Env {
        consts: vec![thm(1), thm(2)],
        tables: vec![],
    }
}

fn refl() -> CompareAt {
    CompareAt {
        fuel: 0,
        deriv: CompareDerivation::Scalar(ScalarCompare::Levels(LevelShape::Refl)),
    }
}

#[test]
fn stream_comparison_constructors() {
    let ctx = Context::empty();
    let v = view();
    let at = At {
        source: &ctx.env,
        stage: &ctx,
        ps: &[0],
        view: &v,
    };
    let l = |t: Expr, b: Expr| expr::lam(t, b);
    let a = l(c(1), l(c(2), sort1()));
    let stop = || {
        LambdaTeleAt::Stop(
            refl(),
            Expr::Sort(level::succ(level::succ(Level::Zero))),
            Box::new(InferAt::Sort),
        )
    };
    let tele = LambdaTeleAt::Peel(refl(), Box::new(stop()));
    let (Expr::Lam(t1, x1), Expr::Lam(t2, x2)) = (&a, &a) else {
        panic!()
    };
    assert_eq!(lambda_tele_at(at, 1, 0, &[], t1, x1, t2, x2, &tele), Ok(()));
    assert_eq!(
        lambda_tele_at(at, 0, 0, &[], t1, x1, t2, x2, &tele),
        j("LambdaTeleAt", "peel", "conclusion")
    );
    assert_eq!(
        lambda_tele_at(
            at,
            1,
            0,
            &[],
            t1,
            x1,
            t2,
            x2,
            &LambdaTeleAt::Peel(refl(), Box::new(tele.clone()))
        ),
        j("LambdaTeleAt", "peel", "conclusion")
    );
    assert_eq!(
        lambda_tele_at(at, 1, 0, &[], t1, x1, t2, x2, &stop()),
        j("LambdaTeleAt", "stop", "conclusion")
    );
    assert_eq!(
        lambda_tele_at(at, 0, 0, &[], t1, x1, t2, x2, &stop()),
        j("LambdaTeleAt", "stop", "terminal")
    );
    let b = l(c(1), l(c(2), Expr::Sort(Level::Zero)));
    let (Expr::Lam(_, y1), Expr::Lam(_, y2)) = (&a, &b) else {
        panic!()
    };
    let (Expr::Lam(_, z1), Expr::Lam(_, z2)) = (&**y1, &**y2) else {
        panic!()
    };
    assert_eq!(
        lambda_tele_at(at, 0, 1, &[], &c(2), z1, &c(2), z2, &stop()),
        j("LambdaTeleAt", "stop", "equal")
    );
    let wrong_type = LambdaTeleAt::Stop(refl(), sort1(), Box::new(InferAt::Sort));
    assert_eq!(
        lambda_tele_at(at, 0, 1, &[], &c(2), z1, &c(2), z1, &wrong_type),
        j("InferAt", "sort", "conclusion")
    );
    let ok = StreamCompareAt::Lambda(1, tele.clone());
    assert_eq!(stream_compare_at(at, 0, &a, &a, &ok), Ok(()));
    assert_eq!(
        stream_compare_at(at, 0, &a, &a, &StreamCompareAt::Lambda(5000, tele.clone())),
        j("StreamCompareAt", "", "limit")
    );
    assert_eq!(
        stream_compare_at(at, 0, &c(1), &a, &ok),
        j("StreamCompareAt", "", "lambdas")
    );
    assert_eq!(
        stream_compare_at(at, 0, &c(1), &c(1), &StreamCompareAt::Compare(refl())),
        Ok(())
    );
}

#[test]
fn resolution_and_tables() {
    let mut ctx = Context::empty();
    let s = &mut ctx.env;
    s.nat_address.set(7, true);
    s.nat_ctor_address.set(5, Some(false));
    s.nat_ctor_address.set(6, Some(true));
    s.string_address.set(8, Some(StringPin::StringType));
    let vs = V::Sort(VL::Zero);
    for c_ in [5, 6, 7, 8] {
        s.const_type.push((c_, 0, vs.clone(), Provider::At(0)));
    }
    let v = view();
    let src = &ctx.env;
    let ok = |e: &Expr| {
        let t = search::resolves(src, &v, e).expect("search");
        assert_eq!(resolves_at(src, &v, e, &t), Ok(()), "{e:?}");
        t
    };
    let terms = [
        sort1(),
        Expr::BVar(3),
        c(1),
        expr::app(c(1), c(2)),
        expr::pi(c(1), c(2)),
        expr::lam(c(1), c(2)),
        expr::let_e(c(1), c(2), c(1)),
        expr::proj(1, 0, c(2)),
        Expr::Lit(Literal::NatVal(NatLit::from_u128(3))),
    ];
    let rules = [
        "sort", "bvar", "const", "app", "pi", "lam", "letE", "proj", "nat",
    ];
    for (e, r) in terms.iter().zip(rules) {
        let t = ok(e);
        assert_eq!(
            resolves_at(src, &v, &expr::fvar(0, c(1)), &t),
            j("ResolvesAt", r, "conclusion")
        );
    }
    assert_eq!(
        resolves_at(src, &v, &c(9), &ResolvesAt::Const),
        j("ResolvesAt", "const", "stored")
    );
    let p = ok(&expr::proj(1, 0, c(2)));
    assert_eq!(
        resolves_at(src, &v, &expr::proj(9, 0, c(2)), &p),
        j("ResolvesAt", "proj", "stored")
    );
    let n = Expr::Lit(Literal::NatVal(NatLit::from_u128(3)));
    let lit = LitSlot {
        slot: 7,
        provider: 0,
        ty: vs.clone(),
    };
    let mut bad = ctx.clone();
    bad.env.nat_address.set(7, false);
    assert_eq!(
        resolves_at(&bad.env, &v, &n, &ResolvesAt::Nat(lit.clone())),
        j("ResolvesAt", "nat", "address")
    );
    let other = LitSlot {
        provider: 4,
        ..lit.clone()
    };
    assert_eq!(
        resolves_at(src, &v, &n, &ResolvesAt::Nat(other)),
        j("ResolvesAt", "nat", "stored")
    );
    let mut bad = ctx.clone();
    bad.env.nat_ctor_address.set(5, None);
    assert_eq!(
        resolves_at(&bad.env, &v, &n, &ResolvesAt::Nat(lit)),
        j("ResolvesAt", "nat", "support")
    );
    let st = Expr::Lit(Literal::StrVal("s".into()));
    let slit = LitSlot {
        slot: 8,
        provider: 0,
        ty: vs.clone(),
    };
    assert_eq!(
        resolves_at(src, &v, &st, &ResolvesAt::String(slit.clone())),
        j("ResolvesAt", "string", "support")
    );
    let mut bad = ctx.clone();
    bad.env.string_address.set(8, None);
    assert_eq!(
        resolves_at(&bad.env, &v, &st, &ResolvesAt::String(slit.clone())),
        j("ResolvesAt", "string", "address")
    );
    let other = LitSlot {
        provider: 4,
        ..slit
    };
    assert_eq!(
        resolves_at(src, &v, &st, &ResolvesAt::String(other)),
        j("ResolvesAt", "string", "stored")
    );

    let table = ProjTable {
        struct_name: 1,
        level_params: vec![0],
        num_params: 1,
        ctor: 2,
        num_fields: 1,
        bodies: vec![expr::proj(1, 0, Expr::BVar(0))],
    };
    let rs = search::projection(src, &v, &table.bodies).unwrap();
    assert_eq!(projection_at(src, &v, &table, &rs), Ok(()));
    let t = ProjTable {
        num_fields: 2,
        ..table.clone()
    };
    assert_eq!(
        projection_at(src, &v, &t, &rs),
        j("ProjectionAt", "", "bodies")
    );
    let t = ProjTable {
        bodies: vec![Expr::BVar(2)],
        ..table.clone()
    };
    assert_eq!(
        projection_at(src, &v, &t, &rs),
        j("ProjectionAt", "", "scopes")
    );
    let t = ProjTable {
        bodies: vec![Expr::Sort(Level::Param(1))],
        ..table.clone()
    };
    assert_eq!(
        projection_at(src, &v, &t, &[ResolvesAt::Sort]),
        j("ProjectionAt", "", "scopes")
    );
    let t = ProjTable {
        bodies: vec![expr::fvar(0, c(1))],
        ..table.clone()
    };
    assert_eq!(
        projection_at(src, &v, &t, &rs),
        j("ProjectionAt", "", "scopes")
    );
    let t = ProjTable {
        struct_name: 9,
        ..table
    };
    assert_eq!(
        projection_at(src, &v, &t, &rs),
        j("ProjectionAt", "", "former")
    );
}

#[test]
fn annotation_constructors() {
    let ann: Annotations = BTreeMap::from([(3, 1), (4, 2)]);
    let u = level::succ(Level::Zero);
    let un = |x: Expr| expr::app(Expr::Const(3, vec![u.clone()]), x);
    let bin = |x: Expr| expr::app(expr::app(Expr::Const(4, vec![u.clone()]), x), c(0));
    let s = c(1);
    assert_eq!(
        annotation_eq_at(&ann, &s, &s, &AnnotationEqAt::Levels),
        Ok(())
    );
    assert_eq!(
        annotation_eq_at(&ann, &s, &c(2), &AnnotationEqAt::Levels),
        j("AnnotationEqAt", "levels", "same")
    );
    let t1 = AnnotationEqAt::Unary(Box::new(AnnotationEqAt::Levels));
    assert_eq!(annotation_eq_at(&ann, &s, &un(s.clone()), &t1), Ok(()));
    assert_eq!(
        annotation_eq_at(&ann, &s, &s, &t1),
        j("AnnotationEqAt", "unary", "conclusion")
    );
    assert_eq!(
        annotation_eq_at(&ann, &s, &bin(s.clone()), &t1),
        j("AnnotationEqAt", "unary", "conclusion")
    );
    let un4 = expr::app(Expr::Const(4, vec![u.clone()]), s.clone());
    assert_eq!(
        annotation_eq_at(&ann, &s, &un4, &t1),
        j("AnnotationEqAt", "unary", "role")
    );
    let t2 = AnnotationEqAt::Binary(Box::new(AnnotationEqAt::Levels));
    assert_eq!(annotation_eq_at(&ann, &s, &bin(s.clone()), &t2), Ok(()));
    assert_eq!(
        annotation_eq_at(&ann, &s, &un(s.clone()), &t2),
        j("AnnotationEqAt", "binary", "conclusion")
    );
    let bin3 = expr::app(un(s.clone()), c(0));
    assert_eq!(
        annotation_eq_at(&ann, &s, &bin3, &t2),
        j("AnnotationEqAt", "binary", "role")
    );
    assert_eq!(
        annotation_list_at(&ann, std::slice::from_ref(&s), &[], &[]),
        j("AnnotationListAt", "", "length")
    );
    assert_eq!(
        annotation_list_at(
            &ann,
            std::slice::from_ref(&s),
            std::slice::from_ref(&s),
            &[]
        ),
        j("AnnotationListAt", "", "pointwise")
    );
}

#[test]
fn iota_constructors_on_the_lean_examples() {
    let defs = load_defs(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/nested.sexp"
    ));
    let d = D { defs: &defs };
    let mut seen = 0;
    for id in ["rose", "box", "layers"] {
        let p = d.public(&defs[&format!("pb-{id}")]);
        let src = d.sources(&defs[&format!("src-{id}")]);
        let w = d.witness(&defs[&format!("w-{id}")]);
        let sh = layout::shape(&p, &w.sort);
        let env = install::push_delta(
            &src.environment(),
            &install::block_constants(&sh),
            &w.tables,
        );
        let find = |c| env.find(c);
        let ann = Annotations::new();
        for rc in &sh.recs {
            for (i, rl) in rc.rules.iter().enumerate() {
                let rl = vlean_conleche::env::RecRule {
                    fire: install::rec_fire(&sh, rc),
                    ..rl.clone()
                };
                let i = i as u64;
                let t = search::rule_parts(&ann, 8, &find, &rc.cv_r, rc.m_i, rc.r_p, i, &rl)
                    .expect("iota");
                assert_eq!(
                    rule_parts_at(&ann, &find, &rc.cv_r, rc.m_i, rc.r_p, i, &rl, &t),
                    Ok(())
                );
                let bad = |rl2, i2, find2: Find, t2: &IotaRelationAt| {
                    rule_parts_at(&ann, find2, &rc.cv_r, rc.m_i, rc.r_p, i2, rl2, t2)
                };
                let wrong_ctor = vlean_conleche::env::RecRule {
                    ctor: 10_000,
                    ..rl.clone()
                };
                assert_eq!(bad(&wrong_ctor, i, &find, &t), j("RulePartsAt", "", "ctor"));
                assert_eq!(bad(&rl, 10_000, &find, &t), j("RulePartsAt", "", "minor"));
                let extra = vlean_conleche::env::RecRule {
                    nfields: rl.nfields + 1,
                    ..rl.clone()
                };
                let r = bad(&extra, i, &find, &t);
                assert!(matches!(r, Err(PremiseId::J(_, _, _))), "{r:?}");
                let flat = |c_| match find(c_) {
                    Some(ConstantInfo::CtorInfo(cv, np, nf, parent)) => Some(
                        ConstantInfo::CtorInfo(ConstantVal { ty: sort1(), ..cv }, np, nf, parent),
                    ),
                    other => other,
                };
                assert_eq!(bad(&rl, i, &flat, &t), j("RulePartsAt", "", "ctorParts"));
                let annotated = IotaRelationAt::Annotated(vec![], vec![]);
                let r = bad(&rl, i, &find, &annotated);
                if rl.fire != RecRuleFire::Plain {
                    assert_eq!(r, j("IotaRelationAt", "", "plain"));
                } else {
                    assert!(matches!(r, Err(PremiseId::J(_, _, _))), "{r:?}");
                }
                if i > 0 {
                    // Another constructor's rule index reads another minor.
                    let r = bad(&rl, i - 1, &find, &t);
                    assert!(r.is_err(), "{r:?}");
                }
                seen += 1;
            }
        }
    }
    assert!(seen > 5);
}

#[test]
fn iota_relation_premises() {
    use vlean_conleche::iota::IotaParts;
    let ann = Annotations::new();
    let parts = IotaParts {
        field_doms: vec![c(1)],
        idx: vec![c(2)],
        us: vec![Level::Zero],
        params: vec![c(3)],
    };
    let cv = ConstantVal {
        name: 9,
        level_params: vec![],
        ty: expr::pi(c(3), sort1()),
    };
    let rl = vlean_conleche::env::RecRule {
        ctor: 9,
        nfields: 1,
        fire: RecRuleFire::Plain,
        rhs: c(0),
    };
    let rel = |m: &IotaParts, k: &IotaParts, t: &IotaRelationAt| {
        iota_relation_at(&ann, &cv, 1, &cv, &rl, m, k, t)
    };
    assert_eq!(rel(&parts, &parts, &IotaRelationAt::Levels), Ok(()));
    let other = |f: &dyn Fn(&mut IotaParts)| {
        let mut p = parts.clone();
        f(&mut p);
        p
    };
    let lv = IotaRelationAt::Levels;
    assert_eq!(
        rel(&parts, &other(&|p| p.idx.clear()), &lv),
        j("IotaRelationAt", "", "idx")
    );
    assert_eq!(
        rel(&parts, &other(&|p| p.us.clear()), &lv),
        j("IotaRelationAt", "", "us")
    );
    assert_eq!(
        rel(&parts, &other(&|p| p.params.clear()), &lv),
        j("IotaRelationAt", "", "params")
    );
    let doms = other(&|p| p.field_doms = vec![c(2)]);
    assert_eq!(
        rel(&parts, &doms, &lv),
        j("IotaRelationAt", "", "fieldDoms")
    );
    let ann1 =
        IotaRelationAt::Annotated(vec![AnnotationEqAt::Levels], vec![AnnotationEqAt::Levels]);
    assert_eq!(rel(&parts, &parts, &ann1), Ok(()));
    let fired = vlean_conleche::env::RecRule {
        fire: RecRuleFire::Levels(vec![]),
        ..rl.clone()
    };
    assert_eq!(
        iota_relation_at(&ann, &cv, 1, &cv, &fired, &parts, &parts, &ann1),
        j("IotaRelationAt", "", "plain")
    );
    assert_eq!(
        iota_relation_at(&ann, &cv, 2, &cv, &rl, &parts, &parts, &ann1),
        j("ParamsAnnotationAt", "", "strip")
    );
    let _ = (context::no_roles, Context::empty());
}
