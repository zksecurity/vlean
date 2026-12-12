//! The mirror against the real con-leche: `tests/fixtures/corpus.sexp` is the output of
//! `tests/lean/Corpus.lean`, which runs the con-leche functions on a deterministic corpus. Every
//! case is replayed here on the mirror and must give the same result. The inputs are read from
//! the fixture, never restated.

mod common;

use std::collections::{BTreeMap, BTreeSet, HashMap};

use common::*;

use vlean_conleche::classes::*;
use vlean_conleche::env::*;
use vlean_conleche::expr::{self, Expr};
use vlean_conleche::generator;
use vlean_conleche::install;
use vlean_conleche::iota;
use vlean_conleche::level;
use vlean_conleche::positivity as pos;
use vlean_conleche::Nat;

/// One case: the mirror's result for `fun` on `x`.
fn run(d: &D, fun: &str, x: &[S]) -> S {
    let e = |i: usize| d.expr(&x[i]);
    let n = |i: usize| d.nat(&x[i]);
    let es = |i: usize| d.exprs(&x[i]);
    let l = |i: usize| d.level(&x[i]);
    let names = |i: usize| d.names(&x[i]);
    let ctx = || d.ctx(&x[0], &x[1]);
    match fun {
        "instantiate1" => ex(&expr::instantiate1(&e(0), &e(1), n(2))),
        "instantiateList" => ex(&expr::instantiate_list(&e(0), &es(1), n(2))),
        "liftLooseBVars" => ex(&expr::lift_loose_bvars(n(0), n(1), &e(2))),
        "instantiateLift" => ex(&expr::instantiate_lift(&e(0), &es(1), n(2))),
        "dropVars" => ex(&expr::drop_vars(n(0), &e(1))),
        "abstract1" => ex(&expr::abstract1(&e(0), n(1), n(2))),
        "closeTelescope" => ex(&expr::close_telescope(&es(0), n(1), &e(2))),
        "closeLams" => ex(&expr::close_lams(&es(0), n(1), &e(2))),
        "openPisAtFvars" => pis(expr::open_pis_at_fvars(n(0), &e(1), n(2))),
        "stripPis" => pis(expr::strip_pis(n(0), &e(1))),
        "stripLams" => pis(expr::strip_lams(n(0), &e(1))),
        "piResult" => ex(expr::pi_result(&e(0))),
        "piBinders" => {
            let (xs, b) = expr::pi_binders(&e(0));
            t2(exs(&xs), ex(&b))
        }
        "getAppFn" => ex(expr::get_app_fn(&e(0))),
        "getAppArgs" => exs(&expr::get_app_args(&e(0))),
        "mkAppN" => ex(&expr::mk_app_n(e(0), &es(1))),
        "fvarTypeD" => ex(&expr::fvar_type_d(&e(0))),
        "looseBVarsBounded" => bo(expr::loose_bvars_bounded(n(0), &e(1))),
        "hasFvar" => bo(expr::has_fvar(&e(0))),
        "bvarB" => na(expr::bvar_b(&e(0))),
        "fvarB" => na(expr::fvar_b(&e(0))),
        "depth" => na(expr::depth(&e(0))),
        "whnfWalkFuel" => na(expr::whnf_walk_fuel(&e(0))),
        "replaceFVars" => {
            let tab = d.list(&x[0], |d, y| d.pair(y, |d, z| d.nat(z), |d, z| d.expr(z)));
            let fun = |i: Nat| tab.iter().find(|(j, _)| *j == i).map(|(_, v)| v.clone());
            ex(&expr::replace_fvars(&fun, &e(1)))
        }
        "eraseFVarTys" => ex(&expr::erase_fvar_tys(&e(0))),
        "nestOcc" => bo(expr::nest_occ(&names(0), n(1), n(2), &e(3))),
        "structUsedLater" => bo(expr::struct_used_later(&e(0), n(1), n(2))),
        "hasLooseBVarB" => bo(expr::has_loose_bvar_b(n(0), &e(1))),
        "formerResSort" => op(expr::former_res_sort(&e(0)), lv),
        "formerDefHeaded" => bo(expr::former_def_headed(&d.cv(&x[0]))),
        "instantiateLevelParams" => ex(&expr::instantiate_level_params(
            &names(0),
            &d.levels(&x[1]),
            &e(2),
        )),
        "allLevelParamsDefined" => bo(expr::all_level_params_defined(&names(0), &e(1))),
        "nodup" => bo(level::name_nodup(&names(0))),
        "lvlEq" => bo(expr::lvl_eq(&e(0), &e(1))),
        "listRel" => bo(expr::list_rel(
            &|p: &Expr, q: &Expr| expr::lvl_eq(p, q),
            &es(0),
            &es(1),
        )),
        "instPisWith" => op(expr::inst_pis_with(&es(0), &e(1)), ex),
        "targetPiDomsWith" => op(expr::target_pi_doms_with(&es(0), &e(1)), |v| exs(v)),
        "abstractPrefix" => ex(&expr::abstract_prefix(n(0), n(1), &e(2))),
        "wscopedB" => bo(expr::wscoped_b(n(0), &e(1))),
        "subst" => lv(&level::subst(&names(0), &d.levels(&x[1]), &l(2))),
        "allParamsDefined" => bo(level::all_params_defined(&names(0), &l(1))),
        "combining" => lv(&level::combining(l(0), l(1))),
        "simplify" => lv(&level::simplify(&l(0))),
        "leqCore" => op(level::leq_core(n(0), &l(1), &l(2), d.int(&x[3])), |b| {
            bo(*b)
        }),
        "rest" => op(level::rest(n(0), &l(1), &l(2), d.int(&x[3])), |b| bo(*b)),
        "imaxRules" => op(level::imax_rules(n(0), &l(1), &l(2), d.int(&x[3])), |b| {
            bo(*b)
        }),
        "byCases" => op(
            level::by_cases(n(0), d.name(&x[1]), &l(2), &l(3), d.int(&x[4])),
            |b| bo(*b),
        ),
        "leq" => op(level::leq(&l(0), &l(1)), |b| bo(*b)),
        "isEquiv" => op(level::is_equiv(&l(0), &l(1)), |b| bo(*b)),
        "isEquivList" => op(
            level::is_equiv_list(&d.levels(&x[0]), &d.levels(&x[1])),
            |b| bo(*b),
        ),
        "isNeverZero" => bo(level::is_never_zero(&l(0))),
        "zeronessOf" => pw(&level::zeroness_of(&l(0))),
        "phApp" => op(pos::ph_app(n(0), &e(1), n(2)), |(c, us)| {
            t2(nm(*c), lvs(us))
        }),
        "appHole" => op(pos::app_hole(&canon_sub(d, &x[0]), n(1), n(2), &e(3)), ex),
        "replaceApps" => ex(&pos::replace_apps(&canon_sub(d, &x[0]), n(1), n(2), &e(3))),
        "nestPhs" => exs(&pos::nest_phs(n(0))),
        "nestCanonSub" => {
            let sub = pos::nest_canon_sub(&names(0), &d.levels(&x[1]), n(2));
            op(sub(d.name(&x[3]), &d.levels(&x[4])), ex)
        }
        "nestCanonCrest" => op(
            pos::nest_canon_crest(&names(0), &d.levels(&x[1]), n(2), &e(3)),
            ex,
        ),
        "nestKeyMap" => op(pos::nest_key_map(&es(0), &es(1), n(2)), ex),
        "nestCrest" => op(
            pos::nest_crest(&names(0), &d.levels(&x[1]), &es(2), &es(3), &e(4)),
            ex,
        ),
        "nestResHead" => bo(pos::nest_res_head(&e(0))),
        "piDomsOcc" => bo(pos::pi_doms_occ(&names(0), n(1), n(2), n(3), &e(4))),
        "targetCanonParams" => match d.r(&x[1]) {
            S::L(_) => exs(&es(1)
                .iter()
                .map(|y| target_canon_params(&es(0), y))
                .collect::<Vec<_>>()),
            _ => ex(&target_canon_params(&es(0), &e(1))),
        },
        "targetAbs" => ex(&target_abs(&names(0), &d.levels(&x[1]), &es(2), &e(3))),
        "targetHoles" => exs(&target_holes(&es(0), n(1))),
        "structElimLevel" => lv(&generator::struct_elim_level(d.name(&x[0]), d.bool(&x[1]))),
        "structProjPs" => exs(&install::struct_proj_ps(n(0))),
        "structProjArgP" => ex(&install::struct_proj_arg_p(d.name(&x[0]), n(1))),
        "structProjBodiesGo" => op(
            install::struct_proj_bodies_go(d.name(&x[0]), &es(1), n(2), n(3), &e(4)),
            |v| exs(v),
        ),
        "structProjBodies" => op(
            install::struct_proj_bodies(d.name(&x[0]), n(1), n(2), &e(3)),
            |v| exs(v),
        ),
        "piTele" => {
            let (k, b) = iota::pi_tele(&e(0));
            t2(na(k), ex(&b))
        }
        "motiveLevel" => op(iota::motive_level(&es(0), n(1), &e(2)), lv),
        "minorsOf" => ls(&iota::minors_of(&es(0), n(1)), |k| na(*k)),
        "piDomsMentionAny" => bo(install::pi_doms_mention_any(&names(0), &e(1))),
        "mentionsAnyConst" => bo(expr::mentions_any_const(&names(0), &e(1))),
        // install
        "pushDelta" => env_s(&install::push_delta(
            &d.env(&x[0]),
            &d.list(&x[1], |d, y| d.ci(y)),
            &d.list(&x[2], |d, y| d.table(y)),
        )),
        "blockConstants" => ls(&install::block_constants(&d.block(&x[0])), ci),
        "blockCtors" => ls(&install::block_ctors(&d.block(&x[0])), ci),
        "blockRecs" => {
            let p = d.block(&x[0]);
            ls(&install::block_recs(&p, &p.recs), ci)
        }
        "blockFormers" => ls(&install::block_formers(&d.block(&x[0]), d.bool(&x[1])), ci),
        "blockCapsAt" => caps(&install::block_caps_at(
            &d.block(&x[0]),
            n(1),
            d.bool(&x[2]),
        )),
        "blockIsRec" => bo(install::block_is_rec(&d.block(&x[0]))),
        "formerZ" => pw(&install::former_z(&d.cv(&x[0]))),
        "structCtor" => op(struct_ctor(&d.member(&x[0])), |(c, k)| t2(cv(c), na(*k))),
        "blockTables" => {
            let p = d.block(&x[0]);
            op(install::block_tables(&p, &p.members), |v| ls(v, tbl))
        }
        "recFire" => fire(&install::rec_fire(&d.block(&x[0]), &d.recshape(&x[1]))),
        "find" => op(d.env(&x[0]).find(d.name(&x[1])), ci),
        "fenvFind" => op(mk_fenv(&d.env(&x[0])).find(d.name(&x[1])), ci),
        "blockNestCtx" => er(
            install::block_nest_ctx(&d.block(&x[0]), pos::env_find(&d.env(&x[1]))),
            |(c, hs)| t2(ctx_s(c), exs(hs)),
        ),
        "nestCtx" => ctx_s(&install::block_shape_nest_ctx(
            &d.block(&x[0]),
            &es(1),
            pos::env_find(&d.env(&x[2])),
        )),
        // positivity
        "hiAt" => na(pos::hi_at(&ctx(), n(2))),
        "rootHoles" => ls(&pos::root_holes(&ctx()), hole),
        "nestHoles" => op(pos::nest_holes(&ctx()), |v| exs(v)),
        "nestContainer" => container(pos::nest_container(&ctx(), d.name(&x[2]))),
        "targetCtorsOf" => container(pos::target_ctors_of(&d.env(&x[0]), d.name(&x[1]))),
        "nestBlockOf" => ls(&pos::nest_block_of(&ctx(), d.name(&x[2])), |k| nm(*k)),
        "nestFrameMates" => ls(&pos::nest_frame_mates(&ctx(), d.name(&x[2])), |k| nm(*k)),
        "nestCtorEntry" => op(
            pos::nest_ctor_entry(d.name(&x[0]), &d.ci(&x[1])),
            |(c, p, k)| f("t", vec![cv(c), na(*p), na(*k)]),
        ),
        "nestRootCanon" => op(pos::nest_root_canon(&ctx(), &d.cv(&x[2])), ex),
        "nestUniformOk" => bo(pos::nest_uniform_ok(&ctx(), &d.cv(&x[2]))),
        "groupCtors" => op(pos::group_ctors(&ctx(), n(2), &names(3)), |v| ctors_s(v)),
        "nestHoleImg" => op(pos::nest_hole_img(&ctx(), &d.holes(&x[2]), n(3)), ex),
        "nestHoleAt" => op(pos::nest_hole_at(&ctx(), &d.holes(&x[2]), n(3)), hole),
        "nestWalkStack" => ls(&pos::nest_walk_stack(&ctx(), &d.holes(&x[2]), &es(3)), hole),
        "nestCtorNf" => nf(&pos::nest_ctor_nf(
            &ctx(),
            &d.holes(&x[2]),
            n(3),
            &d.levels(&x[4]),
            &es(5),
            &d.cv(&x[6]),
            &es(7),
            &e(8),
        )),
        "grpKeys" | "grpNews" | "grpHoles" => {
            let gi = if fun == "grpHoles" {
                1
            } else if fun == "grpNews" {
                3
            } else {
                2
            };
            let grp = d.list(&x[gi], |d, y| d.pair(y, |d, z| d.name(z), |d, z| d.expr(z)));
            match fun {
                "grpKeys" => ls(&pos::grp_keys(&d.levels(&x[0]), &es(1), &grp), key),
                "grpNews" => ls(&pos::grp_news(&d.levels(&x[0]), &es(1), n(2), &grp), hole),
                _ => exs(&pos::grp_holes(n(0), &grp)),
            }
        }
        "classSeeds" => {
            let ms = d.list(&x[3], |d, y| d.major(y));
            ls(&class_seeds(&ctx(), &es(2), &ms), |(k, c)| {
                t2(key(k), na(*c))
            })
        }
        "nestSeedOf" => {
            let (k, c) = pos::nest_seed_of(
                &ctx(),
                &es(2),
                d.name(&x[3]),
                &d.levels(&x[4]),
                &es(5),
                n(6),
            );
            t2(key(&k), na(c))
        }
        // classes
        "classNPcOf" => na(class_n_pc_of(&d.block(&x[0]), &d.env(&x[1]), d.name(&x[2]))),
        "classRead" => {
            let npc = npc_of(d, &x[1]);
            op(
                class_read(n(0), &npc, &d.list(&x[2], |d, y| d.recshape(y))),
                cread,
            )
        }
        "classes" => ls(&classes(&d.cread(&x[0])), ckey),
        "motiveSlot" => op(motive_slot(&d.cread(&x[0]), n(1)), |k| na(*k)),
        "classOfMotiveVar" => op(class_of_motive_var(n(0), &d.nats(&x[1]), n(2)), |k| na(*k)),
        "classReadMinor" => op(class_read_minor(n(0), &d.nats(&x[1]), n(2), &e(3)), slot),
        "classReadSlots" => {
            let npc = npc_of(d, &x[0]);
            op(
                class_read_slots(&npc, n(1), n(2), &d.nats(&x[3]), n(4), &e(5)),
                |v| ls(v, slot),
            )
        }
        "classKeyCanon" => ckey(&class_key_canon(&es(0), &d.ckey(&x[1]))),
        "classKeyOf" => er(class_key_of(n(0), &es(1), &d.ckey(&x[2])), ckey),
        "recKExpected" => bo(generator::rec_k_expected(&d.block(&x[0]), &d.major(&x[1]))),
        "auxRuleFire" => fire(&generator::aux_rule_fire(&d.major(&x[0]), n(1))),
        "generatedFire" => fire(&generator::generated_fire(&d.major(&x[0]), n(1))),
        "targetCtorAt" => ex(&target_ctor_at(&d.major(&x[0]), &d.cv(&x[1]))),
        "streamNestedOk" => bo(generator::stream_nested_ok(
            &e(0),
            n(1),
            n(2),
            &d.fire(&x[3]),
        )),
        "blockLargeElimAllowed" => bo(generator::block_large_elim_allowed(
            &d.block(&x[0]),
            d.bool(&x[1]),
        )),
        "classMinorSlot" => er(
            generator::class_minor_slot(&d.cread(&x[0]), n(1), d.name(&x[2])),
            |(s, ihs)| t2(na(*s), ihs_s(ihs)),
        ),
        "classFieldsOf" => {
            let ihs = d.list(&x[2], |d, y| d.pair(y, |d, z| d.nat(z), |d, z| d.nat(z)));
            er(
                generator::class_fields_of(&d.block(&x[0]), d.name(&x[1]), &ihs, n(3), &es(4)),
                |v| ls(v, field),
            )
        }
        "isMinor" => bo(generator::is_minor(&d.slot(&x[0]))),
        "prefixBinders" => op(d.gen(&x[0]).prefix_binders(), |v| exs(v)),
        "slotVar" => ex(&d.gen(&x[0]).slot_var(n(1))),
        "motVar" => ex(&d.gen(&x[0]).mot_var(n(1))),
        "binder" => ex(&d.gen(&x[0]).binder(&e(1))),
        "classBinder" => ex(&generator::class_binder(&e(0))),
        "major" => pis(d.gen(&x[0]).major(n(1), n(2))),
        "motiveTy" => op(d.gen(&x[0]).motive_ty(n(1), n(2)), ex),
        "classGenRecTy" => op(generator::class_gen_rec_ty(&d.gen(&x[0]), n(1)), ex),
        "classRecOf" => op(
            generator::class_rec_of(&d.nats(&x[0]), &d.list(&x[1], |d, y| d.cv(y)), n(2)),
            |k| nm(*k),
        ),
        "minorTy" => op(d.gen(&x[0]).minor_ty(n(1), &d.cctor(&x[2]), n(3)), ex),
        "classGenRule" => {
            let r = rec_of(d, &x[1]);
            op(
                generator::class_gen_rule(
                    &d.gen(&x[0]),
                    &r,
                    &d.levels(&x[2]),
                    n(3),
                    &d.cctor(&x[4]),
                ),
                ex,
            )
        }
        "ihParts" => op(
            d.gen(&x[0]).ih_parts(n(1), n(2), &e(3), n(4)),
            |(xs, ys)| t2(exs(xs), exs(ys)),
        ),
        // iota
        "iotaFrame" => op(
            iota::iota_frame(&d.cv(&x[0]), n(1), n(2)),
            |(p, q, b, u)| f("t", vec![exs(p), exs(q), ex(b), lv(u)]),
        ),
        "iotaPartsOf" => op(
            iota::iota_parts_of(&d.cv(&x[0]), n(1), n(2), n(3), &d.rule(&x[4])),
            parts,
        ),
        "ctorLevels" => lvs(&iota::rec_rule_ctor_levels(&d.rule(&x[0]), &names(1))),
        "iotaParams" => exs(&iota::rec_rule_iota_params(&d.rule(&x[0]), n(1), n(2))),
        "iotaPartsAt" => op(
            iota::iota_parts_at(&d.cv(&x[0]), n(1), n(2), n(3), &d.rule(&x[4])),
            parts,
        ),
        other => panic!("no mirror for {other}"),
    }
}

/// The K items no case can exercise: records only (K37, K58), and a `Prop` (K57, whose `Bool`
/// form `wscopedB` is K56).
const UNCOVERABLE: [u32; 3] = [37, 57, 58];

#[test]
fn the_mirror_agrees_with_con_leche_on_the_corpus() {
    // The corpus holds a level 10001 successors deep (fuel exhaustion); recursion needs room.
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(replay)
        .unwrap()
        .join()
        .unwrap();
}

fn replay() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/corpus.sexp");
    let text = std::fs::read_to_string(path).unwrap();
    let mut defs = HashMap::new();
    let mut per_k: BTreeMap<u32, usize> = BTreeMap::new();
    let mut mismatches: BTreeMap<String, (usize, String)> = BTreeMap::new();
    for line in text.lines() {
        let S::F(v) = parse(line) else {
            panic!("line {line}")
        };
        match &v[0] {
            S::A(t) if t == "def" => {
                let S::A(id) = &v[1] else { panic!() };
                defs.insert(id.clone(), v[2].clone());
            }
            S::A(t) if t == "case" => {
                let S::A(k) = &v[1] else { panic!() };
                let S::A(fun) = &v[2] else { panic!() };
                let S::F(args) = &v[3] else { panic!() };
                let d = D { defs: &defs };
                let got = run(&d, fun, &args[1..]);
                *per_k.entry(k[1..].parse().unwrap()).or_default() += 1;
                if got != v[4] {
                    let entry = mismatches
                        .entry(format!("{k} {fun}"))
                        .or_insert((0, String::new()));
                    if entry.0 == 0 {
                        entry.1 = format!("{line}\n  mirror: {got:?}");
                    }
                    entry.0 += 1;
                }
            }
            other => panic!("line kind {other:?}"),
        }
    }
    let missing: BTreeSet<u32> = (1..=97)
        .filter(|k| !per_k.contains_key(k) && !UNCOVERABLE.contains(k))
        .collect();
    let report: Vec<String> = mismatches
        .iter()
        .map(|(k, (n, first))| format!("{k}: {n} cases, first:\n{first}"))
        .collect();
    assert!(
        mismatches.is_empty(),
        "{} functions disagree:\n{}",
        mismatches.len(),
        report.join("\n")
    );
    assert!(missing.is_empty(), "K items without a case: {missing:?}");
}
