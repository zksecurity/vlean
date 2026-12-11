//! The vlean-side models against the Lean definitions: `tests/fixtures/nested.sexp` is the output
//! of `tests/lean/Nested.lean`, which evaluates the nested rule's executable definitions (terms,
//! blocks, sources, encoding, shape, views, stages) on generated inputs and on the Lean nested
//! examples. Every case is replayed here and must give the same result.

mod common;

use std::collections::{BTreeMap, HashMap};

use common::vlean::*;
use common::*;

use vlean_conleche::arm;
use vlean_conleche::block::*;
use vlean_conleche::context::{self, Context};
use vlean_conleche::install;
use vlean_conleche::judgment::{compare, infer, norm, readings, select, stream, walk, At};
use vlean_conleche::layout;
use vlean_conleche::layout::StageBundle;
use vlean_conleche::search::core;
use vlean_conleche::search::readings as rsearch;
use vlean_conleche::search::select as ssearch;
use vlean_conleche::search::walk as wsearch;
use vlean_conleche::vlean;

/// One case: the model's result for `fun` on `x`.
fn run(d: &D, fun: &str, x: &[S]) -> S {
    let e = |i: usize| d.vexpr(&x[i]);
    let n = |i: usize| d.nat(&x[i]);
    let b = |i: usize| d.vblock(&x[i]);
    let p = |i: usize| d.public(&x[i]);
    let src = |i: usize| d.sources(&x[i]);
    let w = |i: usize| d.witness(&x[i]);
    let ent = |i: usize| d.entry(&x[i]);
    let ents = |es: Vec<Entry>| S::L(es.iter().map(kent).collect());
    match fun {
        "lbr" => na(vlean::lbr(&e(0))),
        "fvb" => na(vlean::fvb(&e(0))),
        "exprLpb" => na(vlean::expr_lpb(&e(0))),
        "syntax" => bo(vlean::syntax(n(0), &e(1))),
        "lpb" => na(vlean::lpb(&d.vlevel(&x[0]))),
        "encodeLevel" => lv(&layout::encode_level(&d.names(&x[0]), &d.vlevel(&x[1]))),
        "encode" => ex(&layout::encode(&d.names(&x[0]), &e(1))),
        "mentionsAny" => bo(layout::mentions_any(&d.nats(&x[0]), &e(1))),
        "piDomainsMention" => bo(layout::pi_domains_mention(&d.nats(&x[0]), &e(1))),
        "fieldPiSpine" => {
            let (ds, r) = field_pi_spine(&e(0));
            t2(S::L(ds.iter().map(vex).collect()), vex(&r))
        }
        "formals" => S::L(layout::formals(n(0)).into_iter().map(nm).collect()),
        "entryIndex" => na(ent(0).index()),
        "entryArity" => na(ent(0).arity()),
        "entryType" => vex(&ent(0).ty()),
        "entryValue" => cv(&ent(0).value()),
        "entryRecord" => ci(&ent(0).record()),
        "environment" => env_s(&src(0).environment()),
        "formers" => ents(b(0).formers()),
        "constructors" => ents(b(0).constructors()),
        "recursors" => match d.r(&x[0]) {
            S::F(v) if v[0] == a("pb") => S::L(p(0).recursors().iter().map(krec).collect()),
            _ => ents(b(0).recursors()),
        },
        "entries" => ents(b(0).entries()),
        "recPrefix" => match d.r(&x[0]) {
            S::F(v) if v[0] == a("pb") => na(p(0).rec_prefix()),
            _ => na(b(0).rec_prefix()),
        },
        "entryKinds" => S::L(b(0).entries().iter().map(|e| kkind(e.kind())).collect()),
        "eta" => {
            let blk = b(0);
            S::L(blk.members.iter().map(|m| bo(m.eta(&blk))).collect())
        }
        "ofBlock" => kgroup(&SourceGroup::of_block(&b(0))),
        "recursorFormals" => S::L(
            layout::recursor_formals(&b(0))
                .into_iter()
                .map(nm)
                .collect(),
        ),
        "syntacticRecursive" => bo(layout::syntactic_recursive(&b(0))),
        "encodeConstant" => cv(&layout::encode_constant(&d.names(&x[0]), &d.konst(&x[1]))),
        "constants" => S::L(p(0).constants().iter().map(kc).collect()),
        "shape" => block_s(&layout::shape(&p(0), &d.level(&x[1]))),
        "formerView" => env_s(&layout::former_view(&src(0), &p(1))),
        "ctorView" => env_s(&layout::ctor_view(&src(0), &p(1))),
        "typedEntry" => ci(&layout::typed_entry(&d.names(&x[0]), &d.konst(&x[1]))),
        "generatedConsts" => {
            let wit = w(1);
            let gs = layout::generated_consts(&layout::shape(&p(0), &wit.sort).recs, &wit.gtys);
            S::L(gs.iter().map(cv).collect())
        }
        "rulesView" => {
            let (s, pb, wit) = (src(0), p(1), w(2));
            let gs = layout::generated_consts(&layout::shape(&pb, &wit.sort).recs, &wit.gtys);
            env_s(&layout::generated_view(&layout::ctor_view(&s, &pb), &gs))
        }
        "relaxedCtx" => ctx_s(&layout::relaxed_ctx(&src(0), &p(1), &w(2))),
        "relaxedCtxFind" => {
            let c = layout::relaxed_ctx(&src(0), &p(1), &w(2));
            op((c.find)(n(3)), ci)
        }
        "leadingParams" => S::L(layout::leading_params(n(0), n(1)).iter().map(vex).collect()),
        "columns" => columns_at(&d.context(&x[0]), n(1)),
        "constType" => {
            let g = d.context(&x[0]);
            bo(g.env.const_type_at(n(1), n(2), &e(3), n(4)))
        }
        "recData" => bo(d.context(&x[0]).env.rec_data_at(n(1), n(2), n(3), n(4))),
        "indData" => bo(d
            .context(&x[0])
            .decls
            .has_ind_data((n(1), n(2), n(3), n(4), n(5)))),
        "recK" => bo(d.context(&x[0]).decls.rec_k_at(n(1), n(2), n(3))),
        "ctorOf" => bo(d.context(&x[0]).decls.has_ctor_of((n(1), n(2), n(3)))),
        "recItem" => bo(d
            .context(&x[0])
            .decls
            .has_rec_item(n(1), n(2), n(3), n(4), &e(5))),
        "ctorData" => bo(d.context(&x[0]).decls.ctor_data_at(n(1), n(2), n(3), n(4))),
        "protectedNames" => S::L(arm::protected_names().iter().map(dn).collect()),
        "newNames" => {
            let constants = match d.r(&x[0]) {
                S::F(v) if v[0] == a("pb") => p(0)
                    .constants()
                    .into_iter()
                    .map(|c| (c.index, c.name))
                    .collect(),
                _ => d.list(&x[0], |d, y| {
                    let t = d.form(y, "t");
                    (d.nat(&t[0]), d.dname(&t[1]))
                }),
            };
            let h = arm::History {
                constants,
                ..Default::default()
            };
            bo(arm::new_names(&h, &p(1)).is_ok())
        }
        "unprotected" => bo(arm::unprotected(&p(0)).is_ok()),
        "endsInSort" => bo(norm::ends_in_sort(&d.expr(&x[0]))),
        "nonProofHead" => {
            let (_, b) = bundle(d, &x[0]);
            bo(norm::non_proof_head(&b.view, &d.expr(&x[1])))
        }
        "inferAtTypeG" => {
            let (before, b) = bundle(d, &x[0]);
            let at = at_of(&before, &b);
            let fuel = core::Fuel {
                norm: n(1),
                infer: n(2),
                apart: 8,
            };
            let e = d.expr(&x[4]);
            match core::infer(at, fuel, fuel.infer, n(3), &e) {
                Some((ty, tree)) => {
                    infer::infer_at(at, n(3), &e, &ty, &tree)
                        .expect("the checker rejects a searched tree");
                    f("some", vec![ex(&ty)])
                }
                None => a("none"),
            }
        }
        "headNormAt" => {
            let (before, b) = bundle(d, &x[0]);
            let e = d.expr(&x[2]);
            match core::head_norm(&b.stage, &b.formals, n(1), &e) {
                Some((nf, tree)) => {
                    norm::head_normal(&b.stage, &b.formals, &e, &nf, &tree)
                        .expect("the checker rejects a searched tree");
                    let _ = before;
                    f("some", vec![ex(&nf)])
                }
                None => a("none"),
            }
        }
        "compareAtB" => {
            let (before, b) = bundle(d, &x[0]);
            let at = at_of(&before, &b);
            let (l, r) = (d.expr(&x[2]), d.expr(&x[3]));
            match core::compare_at(at, n(1), &l, &r) {
                Some(tree) => {
                    compare::compare_at(at, n(1), &l, &r, &tree)
                        .expect("the checker rejects a searched tree");
                    bo(true)
                }
                None => bo(false),
            }
        }
        "resolvesAtB" => {
            let (src, pb) = (src(0), p(1));
            let view = layout::ctor_view(&src, &pb);
            let e = d.expr(&x[2]);
            // Literal leaves read the source; the examples' sources have no literal slot.
            let source = Context::empty();
            match rsearch::resolves(&source.env, &view, &e) {
                Some(t) => {
                    readings::resolves_at(&source.env, &view, &e, &t).expect("checker");
                    bo(true)
                }
                None => bo(false),
            }
        }
        "projectionAtB" => {
            let (src, pb) = (src(0), p(1));
            let view = layout::ctor_view(&src, &pb);
            let t = d.table(&x[2]);
            let source = Context::empty();
            let ok = match rsearch::projection(&source.env, &view, &t.bodies) {
                Some(rs) => readings::projection_at(&source.env, &view, &t, &rs).is_ok(),
                None => false,
            };
            bo(ok)
        }
        "streamCompareAtB" => {
            let (before, b) = bundle(d, &x[0]);
            let at = at_of(&before, &b);
            let fuel = core::Fuel {
                norm: n(1),
                infer: n(2),
                apart: 8,
            };
            let (l, r) = (d.expr(&x[4]), d.expr(&x[5]));
            match rsearch::stream_compare(at, fuel, n(3), &l, &r) {
                Some(t) => {
                    stream::stream_compare_at(at, n(3), &l, &r, &t).expect("checker");
                    bo(true)
                }
                None => bo(false),
            }
        }
        "rulePartsAtB" => {
            let ann: readings::Annotations = match d.r(&x[0]) {
                S::L(_) => d
                    .list(&x[0], |d, y| {
                        let t = d.form(y, "t");
                        let v = match d.r(&t[1]) {
                            S::F(v) if v[0] == a("some") => Some(d.nat(&v[1])),
                            _ => None,
                        };
                        (d.nat(&t[0]), v)
                    })
                    .into_iter()
                    .filter_map(|(i, v)| v.map(|v| (i, v)))
                    .collect(),
                _ => panic!("annotations"),
            };
            let (src, pb, wit) = (src(1), p(2), w(3));
            let sh = layout::shape(&pb, &wit.sort);
            let env = install::push_delta(
                &src.environment(),
                &install::block_constants(&sh),
                &wit.tables,
            );
            let find = |c| env.find(c);
            let (cvr, rl) = (d.cv(&x[4]), d.rule(&x[8]));
            match rsearch::rule_parts(&ann, 8, &find, &cvr, n(5), n(6), n(7), &rl) {
                Some(t) => {
                    readings::rule_parts_at(&ann, &find, &cvr, n(5), n(6), n(7), &rl, &t)
                        .expect("checker");
                    bo(true)
                }
                None => bo(false),
            }
        }
        "pubMajors" => {
            let (src, pb, wit) = (src(0), p(1), w(2));
            let sh = layout::shape(&pb, &wit.sort);
            let fe = src.environment();
            op(select::pub_majors(&fe, &sh, &wit.params, &wit.read), |ms| {
                S::L(ms.iter().map(major_s).collect())
            })
        }
        "pubGenWithData" => {
            let (src, pb, wit) = (src(0), p(1), w(2));
            let data = d.list(&x[3], |d, y| d.exprs(y));
            let sh = layout::shape(&pb, &wit.sort);
            let fe = src.environment();
            op(
                select::pub_gen_with_data(&fe, &sh, &wit.params, &wit.read, &data),
                gen_s,
            )
        }
        "rowsGateB" => {
            let (src, pb, before, wit) = (src(0), p(1), d.context(&x[2]), w(3));
            let roles: Roles = &context::no_roles;
            let b = layout::ctor_row_bundle(&before, roles, &src, &pb);
            let at = at_of(&before, &b);
            let fuel = core::Fuel {
                norm: n(4),
                infer: n(5),
                apart: n(6),
            };
            let e = d.nf(&x[7]);
            let sh = layout::shape(&pb, &wit.sort);
            let ok = match ssearch::row_select(at, fuel, &sh, &wit.classes, &e) {
                Some(t) => {
                    select::row_select_at(at, &sh, &wit.gen, &wit.read, &wit.classes, &e, &t)
                        .is_ok()
                }
                None => false,
            };
            bo(ok)
        }
        "rootB" | "seedsB" | "rootSitesB" => {
            let (src, pb, before, wit) = (src(0), p(1), d.context(&x[2]), w(3));
            let g = d.nats(&S::L(d.form(&x[4], "gate").to_vec()));
            let (nfuel, ifuel, wfuel, tfuel, afuel, gas, mfuel, site) =
                (g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7]);
            let roles: Roles = &context::no_roles;
            let fb = layout::former_bundle(&before, roles, &src, &pb);
            let rb = layout::ctor_row_bundle(&before, roles, &src, &pb);
            let (fat, rat) = (at_of(&before, &fb), at_of(&before, &rb));
            let sh = layout::shape(&pb, &wit.sort);
            let ctx = layout::relaxed_ctx(&src, &pb, &wit);
            let row_fuel = core::Fuel {
                norm: nfuel,
                infer: tfuel,
                apart: afuel,
            };
            let row_search = |e: &vlean_conleche::positivity::NestCtorNf| {
                ssearch::row_select(rat, row_fuel, &sh, &wit.classes, e)
            };
            let row_check = |e: &vlean_conleche::positivity::NestCtorNf,
                             t: &select::RowSelectAt| {
                select::row_select_at(rat, &sh, &wit.gen, &wit.read, &wit.classes, e, t)
            };
            let ws = wsearch::WalkSearch {
                at: fat,
                fuel: core::Fuel {
                    norm: nfuel,
                    infer: ifuel,
                    apart: afuel,
                },
                wfuel,
                ctx: &ctx,
                row: &row_search,
            };
            let wk = walk::Walk {
                at: fat,
                rows: &row_check,
                ctx: &ctx,
            };
            let ok = match fun {
                "rootB" => match ws.root(gas, mfuel, &sh, &wit.params, &wit.holes) {
                    Some(t) => {
                        walk::root_cert_at(&wk, &sh, &wit.params, &wit.holes, &t)
                            .expect("the checker rejects a searched root");
                        true
                    }
                    None => false,
                },
                "seedsB" => vlean_conleche::classes::class_seeds(&ctx, &wit.holes, &wit.classes)
                    .iter()
                    .all(|s| match ws.seed(gas, s) {
                        Some(t) => {
                            walk::seed_cert_at(&wk, s, &t)
                                .expect("the checker rejects a searched seed");
                            true
                        }
                        None => false,
                    }),
                _ => {
                    let fuels: Vec<Vec<u64>> = sh
                        .members
                        .iter()
                        .map(|m| vec![site; m.ctors.len()])
                        .collect();
                    walk::root_sites(&sh, &ctx, &wit.holes, &fuels).is_ok()
                }
            };
            bo(ok)
        }
        "gateFirst" => {
            let (id, name) = (d.atom(&x[0]), d.atom(&x[1]));
            a(&gate_first(d, id, name))
        }
        "gateRuleKeys" => a(&gate_first(d, d.atom(&x[0]), "ruleKeys")),
        "gateRuleShapes" => a(&gate_first(d, d.atom(&x[0]), "ruleShapes")),
        _ => panic!("no case {fun}"),
    }
}

/// The context and the stage bundle `(bundle kind pb src ctx w)` names.
fn bundle(d: &D, s: &S) -> (Context, StageBundle) {
    let x = d.form(s, "bundle");
    let (p, src, before, w) = (
        d.public(&x[1]),
        d.sources(&x[2]),
        d.context(&x[3]),
        d.witness(&x[4]),
    );
    let roles: Roles = &context::no_roles;
    let b = match d.atom(&x[0]) {
        "before" => layout::before_bundle(&before, &src, &p),
        "former" => layout::former_bundle(&before, roles, &src, &p),
        "ctorRow" => layout::ctor_row_bundle(&before, roles, &src, &p),
        "ctorRec" => layout::ctor_rec_bundle(&before, roles, &src, &p),
        "rules" => layout::rules_bundle(&before, roles, &src, &p, &w),
        k => panic!("bundle {k}"),
    };
    (before, b)
}

fn at_of<'a>(before: &'a Context, b: &'a StageBundle) -> At<'a> {
    At {
        source: &before.env,
        stage: &b.stage,
        ps: &b.formals,
        view: &b.view,
    }
}

fn major_s(m: &vlean_conleche::classes::TargetMajor) -> S {
    f(
        "major",
        vec![
            nm(m.ind),
            lvs(&m.lvls),
            exs(&m.ds),
            na(m.n_pc),
            na(m.n_idx),
            ctors_s(&m.ctors),
            op(m.member, |t| na(*t)),
            S::L(m.nfs.iter().map(nf).collect()),
            exs(&m.pfvs),
        ],
    )
}

fn gen_s(g: &vlean_conleche::generator::ClassGen) -> S {
    let cctor = |c: &vlean_conleche::generator::ClassCtor| {
        f(
            "cctor",
            vec![
                cv(&c.cv),
                na(c.n_f),
                S::L(c.kinds.iter().map(field).collect()),
                ex(&c.ty_d),
                ex(&c.ty_n),
            ],
        )
    };
    f(
        "gen",
        vec![
            na(g.n_p),
            exs(&g.params),
            S::L(g.cls.iter().map(major_s).collect()),
            exs(&g.former_tys),
            S::L(g.slots.iter().map(slot).collect()),
            S::L(
                g.ctors
                    .iter()
                    .map(|cs| S::L(cs.iter().map(cctor).collect()))
                    .collect(),
            ),
            lv(&g.elim),
            exs(&g.pre),
        ],
    )
}

/// The first certificate field `check_relaxed` refuses for a mutated example, named as the
/// Lean gate names it (`structure` for `originals`/`nested`, `indexNodup` for the first part of
/// `fresh`), or `ok`.
fn gate_first(d: &D, id: &str, name: &str) -> String {
    let def = |k: &str| d.defs[&format!("{k}-{id}")].clone();
    let g = d.nats(&S::L(d.form(&def("G"), "gate").to_vec()));
    let h = vlean_conleche::arm::History {
        constants: d.list(&def("prior"), |d, y| {
            let t = d.form(y, "t");
            (d.nat(&t[0]), d.dname(&t[1]))
        }),
        groups: d.list(&def("groups"), |d, y| d.group(y)),
        annotations: d
            .list(
                &d.defs
                    .get(&format!("mann-{id}-{name}"))
                    .cloned()
                    .unwrap_or_else(|| def("ann")),
                |d, y| {
                    let t = d.form(y, "t");
                    match d.r(&t[1]) {
                        S::F(v) if v[0] == a("some") => Some((d.nat(&t[0]), d.nat(&v[1]))),
                        _ => None,
                    }
                },
            )
            .into_iter()
            .flatten()
            .collect(),
    };
    let before = d.context(&def("ctx"));
    let src = d.sources(&def("src"));
    let mut h = h;
    let (mut pb, wit) = if name == "ruleKeys" || name == "ruleShapes" {
        (d.public(&def("pb")), d.witness(&def("w")))
    } else {
        (
            d.public(&d.defs[&format!("mpb-{id}-{name}")]),
            d.witness(&d.defs[&format!("mw-{id}-{name}")]),
        )
    };
    let gate = vlean_conleche::search::cert::Gate {
        nfuel: g[0],
        ifuel: g[1],
        wfuel: g[2],
        tfuel: g[3],
        afuel: g[4],
        gas: g[5],
        mfuel: g[6],
        site_fuel: g[7],
        iota_fuel: g[8],
    };
    let mut t = vlean_conleche::search::cert::certificate(
        &context::no_roles,
        &h,
        &before,
        &pb,
        &src,
        &wit,
        gate,
    );
    let mut before = before;
    if name == "ruleShapes" {
        // The context of `Nested.lean`: the last rule's constructor also recorded with one more
        // field, which the first auxiliary's rule for it claims.
        let (gi, _) = t.aux_rules[0];
        let np = h.groups[gi].num_params;
        let last = pb.auxiliary[0].rules.last().unwrap().clone();
        for r in &mut pb.auxiliary[0].rules {
            if r.ctor == last.ctor {
                r.num_fields += 1;
            }
        }
        before.decls.ctor_data.push((
            last.ctor,
            np,
            last.num_fields + 1,
            vlean_conleche::context::Provider::At(0),
        ));
    }
    if name == "ruleKeys" {
        // The extra group of `Nested.lean`: the first auxiliary's member repeating its first
        // constructor, and that auxiliary's rules reading it.
        let (gi, mi) = t.aux_rules[0];
        let mut g = h.groups[gi].clone();
        let first = g.members[mi].ctors[0].clone();
        let n = g.members[mi].ctors.len();
        let old = g.members[mi].clone();
        for m in &mut g.members {
            if *m == old {
                m.ctors = vec![first.clone(); n];
            }
        }
        let nf0 = pb.auxiliary[0].rules[0].num_fields;
        for r in &mut pb.auxiliary[0].rules {
            r.ctor = first.index;
            r.num_fields = nf0;
        }
        h.groups.push(g);
        t.aux_rules[0] = (h.groups.len() - 1, mi);
    }
    match vlean_conleche::check::check_relaxed(&h, &before, &pb, &src, &wit, &t) {
        Ok(_) => "ok".into(),
        Err(vlean_conleche::premise::PremiseId::C(f, at, _)) => match f {
            "originals" | "nested" => "structure".into(),
            "fresh" if at.is_empty() => "indexNodup".into(),
            f => f.into(),
        },
        Err(e) => format!("{e:?}"),
    }
}

/// The V items: every one must have a case.
const ITEMS: u32 = 42;

#[test]
fn the_models_agree_with_the_lean_definitions() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/nested.sexp");
    let text = std::fs::read_to_string(path).unwrap();
    let mut defs = HashMap::new();
    let mut per_v: BTreeMap<u32, usize> = BTreeMap::new();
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
                *per_v.entry(k[1..].parse().unwrap()).or_default() += 1;
                if got != d.expand(&v[4]) {
                    let entry = mismatches
                        .entry(format!("{k} {fun}"))
                        .or_insert((0, String::new()));
                    if entry.0 == 0 {
                        entry.1 = format!("{}\n  model: {got:?}", &line[..line.len().min(3000)]);
                    }
                    entry.0 += 1;
                }
            }
            other => panic!("line kind {other:?}"),
        }
    }
    let report: Vec<String> = mismatches
        .iter()
        .map(|(k, (n, first))| format!("{k}: {n} cases, first:\n{first}"))
        .collect();
    assert!(
        mismatches.is_empty(),
        "{} definitions disagree:\n{}",
        mismatches.len(),
        report.join("\n")
    );
    let missing: Vec<u32> = (1..=ITEMS).filter(|k| !per_v.contains_key(k)).collect();
    assert!(missing.is_empty(), "V items without a case: {missing:?}");
}
