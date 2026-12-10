//! The witness of a public block, computed from the block and the source view as
//! `fv/Proof/Families/NestedRelaxedBuild.lean` `relaxedBuild` computes it, step by step and in
//! its order. A step that fails names itself; the result is accepted only by `check_relaxed`.

use std::cell::RefCell;

use vlean_conleche::block::{PublicBlock, Roles};
use vlean_conleche::classes::{self, class_n_pc_of, class_read, TargetMajor};
use vlean_conleche::context::Context;
use vlean_conleche::env::{mk_fenv, ConstantVal, Env};
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::generator::{class_gen_rec_ty, class_gen_rule, class_rec_of};
use vlean_conleche::install::{block_shape_nest_ctx, block_tables};
use vlean_conleche::judgment::select::{key_match, pub_gen_with_data, pub_majors, RowSelectAt};
use vlean_conleche::judgment::At;
use vlean_conleche::layout::{
    ctor_view, former_bundle, generated_consts, shape, RelaxedWitness, Sources,
};
use vlean_conleche::level::Level;
use vlean_conleche::positivity::{env_find, nest_holes, NestCtorNf};
use vlean_conleche::search::cert::Gate;
use vlean_conleche::search::core::Fuel;
use vlean_conleche::search::walk::WalkSearch;
use vlean_conleche::Nat;

/// The `relaxedBuild` step that found no value.
pub type Step = &'static str;

// fv/Proof/Families/NestedRelaxedBuild.lean dataOf
fn data_of(
    sh: &vlean_conleche::classes::BlockShape,
    view: &Env,
    rows: &[NestCtorNf],
    ms: &[TargetMajor],
) -> Option<Vec<Vec<Expr>>> {
    let former_tys: Vec<Expr> = sh.formers().iter().map(|f| f.ty.clone()).collect();
    ms.iter()
        .map(|m| {
            m.ctors
                .iter()
                .map(|ctor| {
                    rows.iter()
                        .find(|e| {
                            e.ctor == ctor.0.name
                                && key_match(view, sh, &former_tys, m, &e.lvls, &e.ds)
                        })
                        .map(|e| e.ty.clone())
                })
                .collect()
        })
        .collect()
}

// fv/Proof/Families/NestedRelaxedBuild.lean relaxedBuild
pub fn relaxed_build(
    roles: Roles,
    before: &Context,
    p: &PublicBlock,
    src: &Sources,
    g: Gate,
) -> Result<RelaxedWitness, Step> {
    let sh0 = shape(p, &Level::Zero);
    let m0 = sh0.members.first().ok_or("members")?;
    let sort = match expr::strip_pis(sh0.n_p + m0.n_idx, &m0.cv_t.ty) {
        Some((_, Expr::Sort(s))) => s,
        _ => return Err("stripPis"),
    };
    let sh = shape(p, &sort);
    let m0 = &sh.members[0];
    let (params, _) = expr::open_pis_at_fvars(sh.n_p, &m0.cv_t.ty, 0).ok_or("openPisAtFvars")?;
    let env = src.environment();
    let fe = mk_fenv(&env);
    let read = class_read(sh.n_p, &|i| class_n_pc_of(&sh, &fe, i), &sh.recs).ok_or("classRead")?;
    let ms = pub_majors(&fe, &sh, &params, &read).ok_or("pubMajors")?;
    let ctx = block_shape_nest_ctx(&sh, &params, env_find(&env));
    let holes = nest_holes(&ctx).ok_or("nestHoles")?;

    // The walk's row predicate is the build's collector: every row the walk returns, in order.
    let fb = former_bundle(before, roles, src, p);
    let fa = At {
        source: &before.env,
        stage: &fb.stage,
        ps: &fb.formals,
        view: &fb.view,
    };
    let rows: RefCell<Vec<NestCtorNf>> = RefCell::new(vec![]);
    let collect = |e: &NestCtorNf| {
        rows.borrow_mut().push(e.clone());
        Some(RowSelectAt { apart: vec![] })
    };
    let ws = WalkSearch {
        at: fa,
        fuel: Fuel {
            norm: g.nfuel,
            infer: g.ifuel,
            apart: g.afuel,
        },
        wfuel: g.wfuel,
        ctx: &ctx,
        row: &collect,
    };
    ws.root(g.gas, g.mfuel, &sh, &params, &holes)
        .ok_or("rootCertB")?;
    for s in classes::class_seeds(&ctx, &holes, &ms) {
        ws.seed(g.gas, &s).ok_or("seedB")?;
    }
    let rows = rows.into_inner();
    let data = data_of(&sh, &ctor_view(src, p), &rows, &ms).ok_or("dataOf")?;
    let gen = pub_gen_with_data(&fe, &sh, &params, &read, &data).ok_or("pubGenWithData")?;
    let tables = block_tables(&sh, &sh.members).ok_or("blockTables")?;
    let gtys = (0..sh.recs.len())
        .map(|r| read.rec_cls.get(r).and_then(|c| class_gen_rec_ty(&gen, *c)))
        .collect::<Option<Vec<_>>>()
        .ok_or("classGenRecTy")?;
    let cvs: Vec<ConstantVal> = generated_consts(&sh.recs, &gtys);
    let rec_of = |t: Nat| class_rec_of(&read.rec_cls, &cvs, t);
    let gens = sh
        .recs
        .iter()
        .enumerate()
        .map(|(r, rc)| {
            let c = *read.rec_cls.get(r)?;
            let lvls: Vec<Level> = rc
                .cv_r
                .level_params
                .iter()
                .map(|n| Level::Param(*n))
                .collect();
            gen.ctors
                .get(c as usize)
                .cloned()
                .unwrap_or_default()
                .iter()
                .map(|x| class_gen_rule(&gen, &rec_of, &lvls, c, x))
                .collect::<Option<Vec<_>>>()
        })
        .collect::<Option<Vec<_>>>()
        .ok_or("classGenRule")?;
    Ok(RelaxedWitness {
        sort,
        params,
        holes,
        read,
        classes: gen.cls.clone(),
        gen,
        tables,
        data,
        gtys,
        gens,
    })
}
