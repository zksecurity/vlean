//! The whole arm on the Lean nested examples: `check_relaxed` accepts each example's searched
//! certificate, and each premise rejects a mutation of it.

mod common;

use std::collections::HashMap;

use common::vlean::*;
use common::*;

use vlean_conleche::arm::History;
use vlean_conleche::block::PublicBlock;
use vlean_conleche::cert::Certificate;
use vlean_conleche::check::check_relaxed;
use vlean_conleche::context::{self, Context};
use vlean_conleche::layout::{RelaxedWitness, Sources};
use vlean_conleche::premise::PremiseId;
use vlean_conleche::search::cert::{certificate, Gate};

const EXAMPLES: [&str; 6] = ["rose", "syntax", "box", "mutual", "layers", "throughbox"];

pub struct Example {
    pub h: History,
    pub before: Context,
    pub p: PublicBlock,
    pub src: Sources,
    pub w: RelaxedWitness,
    pub gate: Gate,
}

fn defs() -> HashMap<String, S> {
    load_defs(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/nested.sexp"
    ))
}

fn example(defs: &HashMap<String, S>, id: &str) -> Example {
    let d = D { defs };
    let get = |k: &str| defs[&format!("{k}-{id}")].clone();
    let g = d.nats(&S::L(d.form(&get("G"), "gate").to_vec()));
    Example {
        h: History {
            constants: d.list(&get("prior"), |d, y| {
                let t = d.form(y, "t");
                (d.nat(&t[0]), d.dname(&t[1]))
            }),
            groups: d.list(&get("groups"), |d, y| d.group(y)),
            annotations: d
                .list(&get("ann"), |d, y| {
                    let t = d.form(y, "t");
                    match d.r(&t[1]) {
                        S::F(v) if v[0] == a("some") => Some((d.nat(&t[0]), d.nat(&v[1]))),
                        _ => None,
                    }
                })
                .into_iter()
                .flatten()
                .collect(),
        },
        before: d.context(&get("ctx")),
        p: d.public(&get("pb")),
        src: d.sources(&get("src")),
        w: d.witness(&get("w")),
        gate: Gate {
            nfuel: g[0],
            ifuel: g[1],
            wfuel: g[2],
            tfuel: g[3],
            afuel: g[4],
            gas: g[5],
            mfuel: g[6],
            site_fuel: g[7],
            iota_fuel: g[8],
        },
    }
}

fn search(x: &Example) -> Certificate {
    certificate(
        &context::no_roles,
        &x.h,
        &x.before,
        &x.p,
        &x.src,
        &x.w,
        x.gate,
    )
}

fn run(x: &Example, t: &Certificate) -> Result<Context, PremiseId> {
    check_relaxed(&x.h, &x.before, &x.p, &x.src, &x.w, t)
}

#[test]
fn every_lean_example_is_accepted_and_publishes_its_block() {
    let defs = defs();
    for id in EXAMPLES {
        let x = example(&defs, id);
        let t = search(&x);
        let after = run(&x, &t).unwrap_or_else(|e| panic!("{id}: {e:?}"));
        assert_eq!(after, x.p.published(&x.before, &context::no_roles), "{id}");
    }
}

fn field_of(r: Result<Context, PremiseId>) -> String {
    match r {
        Ok(_) => "ok".into(),
        Err(PremiseId::C(f, at, _)) => format!("{f}{at:?}"),
        Err(e) => format!("{e:?}"),
    }
}

type Mutation = (&'static str, Box<dyn Fn(&mut Example, &mut Certificate)>);

#[test]
fn each_reachable_certificate_field_rejects_its_mutation() {
    use vlean_conleche::cert::{PinsAt, RuleAgreeAt};
    use vlean_conleche::expr::Expr;
    use vlean_conleche::judgment::infer::InferAt;
    use vlean_conleche::judgment::readings::IotaRelationAt;
    use vlean_conleche::level::Level;
    use vlean_conleche::vlean::{DeclName, Expr as V};
    let defs = defs();
    let bad_sort = || (Level::Zero, InferAt::Sort);
    let cases: Vec<Mutation> = vec![
        ("originals[]", Box::new(|x, _| x.p.original.members.clear())),
        (
            "fresh[]",
            Box::new(|x, _| {
                let i = x.p.original.members[0].former.index;
                x.p.auxiliary[0].constant.index = i;
            }),
        ),
        (
            "fresh[0]",
            Box::new(|x, _| {
                let i = x.p.original.members[0].former.index;
                x.before.env.slot_private.set(i, true);
            }),
        ),
        (
            "names[]",
            Box::new(|x, _| {
                x.p.auxiliary[0].constant.name = x.p.original.members[0].former.name.clone();
            }),
        ),
        (
            "formerTelescopes[0]",
            Box::new(|x, _| x.p.original.members[0].num_indices += 1),
        ),
        (
            "originalMajors[0]",
            Box::new(|x, _| {
                x.p.original.members[0].recursor.ty = V::Sort(vlean_conleche::vlean::Level::Zero)
            }),
        ),
        (
            "formersTyped[0]",
            Box::new(move |_, t| t.formers_typed[0] = (Level::Zero, InferAt::Sort)),
        ),
        (
            "ctors[0, 0]",
            Box::new(|_, t| t.ctors[0][0].typed = InferAt::Sort),
        ),
        (
            "classCount[]",
            Box::new(|x, _| {
                let c = x.w.classes[0].clone();
                x.w.classes.push(c);
            }),
        ),
        (
            "rootSites[]",
            Box::new(|_, t| {
                for fs in &mut t.root_sites {
                    fs.fill(0);
                }
            }),
        ),
        ("root[]", Box::new(|_, t| t.root.walks.clear())),
        (
            "generatedLengths[]",
            Box::new(|x, _| {
                x.w.gtys.pop();
            }),
        ),
        (
            "streamTyped[0]",
            Box::new(move |_, t| t.stream_typed[0] = bad_sort()),
        ),
        (
            "ruleBinders[1, 0]",
            Box::new(|x, _| {
                x.p.auxiliary[0].rules[0].rhs = V::Sort(vlean_conleche::vlean::Level::Zero);
            }),
        ),
        (
            "streamTypes[0]",
            Box::new(|x, t| {
                let ty = x.w.gtys[0].clone();
                let _ = ty;
                t.stream_types[0] = Some(vlean_conleche::cert::RecTypeAt {
                    u: Level::Zero,
                    typed: InferAt::Sort,
                    domains: vec![],
                    rest: vlean_conleche::judgment::stream::StreamCompareAt::Lambda(
                        0,
                        vlean_conleche::judgment::stream::LambdaTeleAt::Stop(
                            vlean_conleche::judgment::compare::CompareAt {
                                fuel: 0,
                                deriv: vlean_conleche::judgment::compare::CompareDerivation::Scalar(
                                    vlean_conleche::judgment::compare::ScalarCompare::Levels(
                                        vlean_conleche::judgment::compare::LevelShape::Refl,
                                    ),
                                ),
                            },
                            Expr::BVar(0),
                            Box::new(InferAt::Sort),
                        ),
                    ),
                });
            }),
        ),
        (
            "streamRules[0, 0]",
            Box::new(|_, t| {
                t.stream_rules[0][0] = Some(RuleAgreeAt {
                    ts: Expr::BVar(0),
                    s_typed: InferAt::Sort,
                    tg: Expr::BVar(0),
                    g_typed: InferAt::Sort,
                    types: vlean_conleche::judgment::stream::StreamCompareAt::Lambda(
                        0,
                        vlean_conleche::judgment::stream::LambdaTeleAt::Stop(
                            vlean_conleche::judgment::compare::CompareAt {
                                fuel: 0,
                                deriv: vlean_conleche::judgment::compare::CompareDerivation::Scalar(
                                    vlean_conleche::judgment::compare::ScalarCompare::Levels(
                                        vlean_conleche::judgment::compare::LevelShape::Refl,
                                    ),
                                ),
                            },
                            Expr::BVar(0),
                            Box::new(InferAt::Sort),
                        ),
                    ),
                    terms: vlean_conleche::judgment::stream::StreamCompareAt::Lambda(
                        0,
                        vlean_conleche::judgment::stream::LambdaTeleAt::Stop(
                            vlean_conleche::judgment::compare::CompareAt {
                                fuel: 0,
                                deriv: vlean_conleche::judgment::compare::CompareDerivation::Scalar(
                                    vlean_conleche::judgment::compare::ScalarCompare::Levels(
                                        vlean_conleche::judgment::compare::LevelShape::Refl,
                                    ),
                                ),
                            },
                            Expr::BVar(0),
                            Box::new(InferAt::Sort),
                        ),
                    ),
                });
            }),
        ),
        (
            "iota[0, 0]",
            Box::new(|_, t| t.iota[0][0] = IotaRelationAt::Annotated(vec![], vec![])),
        ),
    ];
    for (expected, f) in cases {
        let mut x = example(&defs, "rose");
        let mut t = search(&x);
        f(&mut x, &mut t);
        assert_eq!(field_of(run(&x, &t)), expected, "{expected}");
    }
    // Fields that read a constructor's index, an outside class, a seed or a table: the first
    // example that has one.
    let with = |pred: &dyn Fn(&Example, &Certificate) -> bool| {
        EXAMPLES
            .iter()
            .map(|id| {
                let x = example(&defs, id);
                let t = search(&x);
                (x, t)
            })
            .find(|(x, t)| pred(x, t))
            .expect("an example with the feature")
    };
    // No Lean example has an indexed member, so `indices` is exercised on Rose with a bogus
    // index tree count (the opened telescope has no index).
    let x = example(&defs, "rose");
    let mut t = search(&x);
    t.indices[0].push(bad_sort());
    assert_eq!(field_of(run(&x, &t)), "indices[0]");
    let (x, mut t) = with(&|_, t| !t.seeds.is_empty());
    t.seeds[0].n_i += 1;
    assert_eq!(field_of(run(&x, &t)), "seeds[0]");
    let (x, mut t) = with(&|_, t| t.classes.iter().any(|c| matches!(c.1, PinsAt::Outside(..))));
    let k = t
        .classes
        .iter()
        .position(|c| matches!(c.1, PinsAt::Outside(..)))
        .unwrap();
    t.classes[k].1 = PinsAt::Member;
    assert_eq!(field_of(run(&x, &t)), format!("classes[{k}]"));
    let (mut x, t) = with(&|x, _| x.w.data.len() >= 2 && x.w.data[0] != x.w.data[1]);
    x.w.data.swap(0, 1);
    assert_eq!(field_of(run(&x, &t)), "generated[]");
    let (mut x, t) = with(&|x, _| !x.w.tables.is_empty());
    let tb = x.w.tables[0].clone();
    x.w.tables.push(tb);
    assert_eq!(field_of(run(&x, &t)), "tables[]");
    let (x, mut t) = with(&|x, _| !x.w.tables.is_empty());
    t.projections[0].clear();
    assert_eq!(field_of(run(&x, &t)), "projections[0]");
    let (mut x, t) = with(&|x, _| !x.w.params.is_empty());
    let n = x.w.params.len();
    x.w.params[n - 1] = Expr::BVar(0);
    let r = field_of(run(&x, &t));
    assert!(r.starts_with("opened["), "{r}");
    // The arm's premises and the input check, through the same entry point.
    let mut x = example(&defs, "rose");
    let t = search(&x);
    x.p.auxiliary[0].constant.name = x.h.constants[0].1.clone();
    assert_eq!(
        field_of(run(&x, &t)),
        format!("{:?}", PremiseId::P2Names(3))
    );
    let mut x = example(&defs, "rose");
    x.p.auxiliary[0].constant.name = DeclName::of(&["Quot", "sound"]);
    assert_eq!(
        field_of(run(&x, &t)),
        format!("{:?}", PremiseId::P3Unprotected(3))
    );
    let mut x = example(&defs, "rose");
    let e = x.src.entries[0].clone();
    x.src.entries.push(e);
    assert_eq!(
        field_of(run(&x, &t)),
        format!("{:?}", PremiseId::S1Distinct)
    );
    let mut x = example(&defs, "rose");
    x.p.auxiliary[0].constant.index = vlean_conleche::MOTIVE;
    assert_eq!(
        field_of(run(&x, &t)),
        format!("{:?}", PremiseId::InvalidInput)
    );
}

/// Applies `f` to the first node of an inference tree (preorder) satisfying `pred`.
fn tamper_infer(
    t: &mut vlean_conleche::judgment::infer::InferAt,
    pred: &dyn Fn(&vlean_conleche::judgment::infer::InferAt) -> bool,
    f: &mut dyn FnMut(&mut vlean_conleche::judgment::infer::InferAt),
) -> bool {
    use vlean_conleche::judgment::infer::InferAt as I;
    if pred(t) {
        f(t);
        return true;
    }
    match t {
        I::App { fun, arg, .. } => tamper_infer(fun, pred, f) || tamper_infer(arg, pred, f),
        I::Pi { domain, range, .. } | I::Lam { domain, range, .. } => {
            tamper_infer(domain, pred, f) || tamper_infer(range, pred, f)
        }
        I::LetE {
            annot, value, body, ..
        } => {
            tamper_infer(annot, pred, f)
                || tamper_infer(value, pred, f)
                || tamper_infer(body, pred, f)
        }
        _ => false,
    }
}

/// The judgment named by the innermost cause of a refusal.
fn cause(r: Result<Context, PremiseId>) -> (String, &'static str, &'static str, &'static str) {
    match r {
        Err(PremiseId::C(f, _, Some(c))) => match *c {
            PremiseId::J(a, b, p) => (f.to_string(), a, b, p),
            e => panic!("{e:?}"),
        },
        other => panic!("{other:?}"),
    }
}

#[test]
fn one_tampered_node_per_judgment_group_is_refused_by_the_checker_alone() {
    use vlean_conleche::judgment::compare::{CompareDerivation, TelescopeComparison};
    use vlean_conleche::judgment::infer::InferAt;
    use vlean_conleche::judgment::norm::HeadReduction;
    use vlean_conleche::judgment::readings::{IotaRelationAt, ResolvesAt};
    use vlean_conleche::judgment::walk::WalkAt;
    use vlean_conleche::level::{self, Level};
    let defs = defs();
    let mut groups = std::collections::BTreeSet::new();
    for id in EXAMPLES {
        let x = example(&defs, id);
        let base = search(&x);
        assert!(run(&x, &base).is_ok(), "{id}");
        // Inference: a Pi node's domain sort.
        let mut t = base.clone();
        if tamper_infer(
            &mut t.ctors[0][0].typed,
            &|n| matches!(n, InferAt::Pi { .. }),
            &mut |n| {
                if let InferAt::Pi { u, .. } = n {
                    *u = level::succ(u.clone());
                }
            },
        ) {
            assert_eq!(
                cause(run(&x, &t)),
                ("ctors".into(), "InferAt", "pi", "conclusion"),
                "{id}"
            );
            groups.insert("inference");
        }
        // Normalization: an application's head normalization claims a beta step.
        let mut t = base.clone();
        let hit = t.generated_rules.iter_mut().flatten().any(|(_, _, inf)| {
            tamper_infer(inf, &|n| matches!(n, InferAt::App { .. }), &mut |n| {
                if let InferAt::App { norm, .. } = n {
                    norm.red = HeadReduction::Beta;
                }
            })
        });
        if hit {
            let (f, j, r, p) = cause(run(&x, &t));
            assert_eq!(
                (f.as_str(), j, r, p),
                ("generatedRules", "HeadReduction", "beta", "conclusion"),
                "{id}"
            );
            groups.insert("normalization");
        }
        // Comparison: an application's argument compared by a Pi telescope.
        let mut t = base.clone();
        let hit = t.ctors.iter_mut().flatten().any(|c| {
            tamper_infer(
                &mut c.typed,
                &|n| matches!(n, InferAt::App { .. }),
                &mut |n| {
                    if let InferAt::App { agree, .. } = n {
                        agree.deriv = CompareDerivation::Pi(Box::new(TelescopeComparison::Last(
                            Box::new(agree.deriv.clone()),
                            Box::new(agree.deriv.clone()),
                        )));
                    }
                },
            )
        });
        if hit {
            assert_eq!(
                cause(run(&x, &t)),
                ("ctors".into(), "CompareDerivation", "pi", "conclusion"),
                "{id}"
            );
            groups.insert("comparison");
        }
        // Readings: a rule binder's constant read as a sort.
        let mut t = base.clone();
        let hit = t
            .generated_rules
            .iter_mut()
            .flatten()
            .flat_map(|(rbs, _, _)| rbs.iter_mut())
            .any(|r| {
                fn go(r: &mut ResolvesAt) -> bool {
                    match r {
                        ResolvesAt::Const => {
                            *r = ResolvesAt::Sort;
                            true
                        }
                        ResolvesAt::App(a, b) | ResolvesAt::Pi(a, b) | ResolvesAt::Lam(a, b) => {
                            go(a) || go(b)
                        }
                        _ => false,
                    }
                }
                go(r)
            });
        if hit {
            assert_eq!(
                cause(run(&x, &t)),
                ("generatedRules".into(), "ResolvesAt", "sort", "conclusion"),
                "{id}"
            );
            groups.insert("readings");
        }
        // Iota: the annotated branch with no annotations, on a rule with fields (on a rule with no
        // parameter and no field both lists are empty and the branch holds, in Lean as here).
        let mut t = base.clone();
        let sh = vlean_conleche::layout::shape(&x.p, &x.w.sort);
        let (r, l) = sh
            .recs
            .iter()
            .enumerate()
            .find_map(|(r, rc)| {
                rc.rules
                    .iter()
                    .position(|rl| rl.nfields > 0)
                    .map(|l| (r, l))
            })
            .expect("a rule with fields");
        t.iota[r][l] = IotaRelationAt::Annotated(vec![], vec![]);
        let (f, j, ..) = cause(run(&x, &t));
        assert_eq!(f, "iota", "{id}");
        assert!(
            ["IotaRelationAt", "ParamsAnnotationAt", "AnnotationListAt"].contains(&j),
            "{id} {j}"
        );
        groups.insert("iota");
        // Walk: a frame's recorded group count.
        let mut t = base.clone();
        fn first_frame(w: &mut WalkAt) -> bool {
            match w {
                WalkAt::Frame { entries, .. } => {
                    entries.clear();
                    true
                }
                WalkAt::Cont { hfr, .. } => first_frame(hfr),
                WalkAt::CtorsCons { htele, hrest, .. } => first_frame(htele) || first_frame(hrest),
                WalkAt::TeleCons { ha, hb, .. } => first_frame(ha) || first_frame(hb),
                WalkAt::Pi { hb, .. } => first_frame(hb),
                _ => false,
            }
        }
        if t.root.walks.iter_mut().any(|(_, w)| first_frame(w)) {
            assert_eq!(
                cause(run(&x, &t)),
                ("root".into(), "WalkAt", "frame", "hinst"),
                "{id}"
            );
            groups.insert("walk");
        }
        // Selection: a class's major read as the other constructor.
        let mut t = base.clone();
        let k = 0;
        t.classes[k].0 = match t.classes[k].0 {
            vlean_conleche::judgment::select::MajorLiteral::Member => {
                vlean_conleche::judgment::select::MajorLiteral::Outside
            }
            vlean_conleche::judgment::select::MajorLiteral::Outside => {
                vlean_conleche::judgment::select::MajorLiteral::Member
            }
        };
        let (f, j, ..) = cause(run(&x, &t));
        assert_eq!((f.as_str(), j), ("classes", "MajorLiteral"), "{id}");
        groups.insert("selection");
        let _ = Level::Zero;
    }
    let all = [
        "inference",
        "normalization",
        "comparison",
        "readings",
        "iota",
        "walk",
        "selection",
    ];
    let missing: Vec<_> = all.iter().filter(|g| !groups.contains(*g)).collect();
    assert!(
        missing.is_empty(),
        "groups with no tampered node in any example: {missing:?}"
    );
}

#[test]
fn the_lean_gate_mutations_are_refused_at_their_exact_field_and_position() {
    let defs = defs();
    let d = D { defs: &defs };
    for id in EXAMPLES {
        let base = example(&defs, id);
        let k = base.p.original.members.len();
        let expected = [
            ("noAux", "nested[]".to_string()),
            ("auxName", "auxNames[0]".into()),
            ("isK", "originalNames[0]".into()),
            ("recFlag", "recursiveFlag[]".into()),
            ("auxRhs", format!("bounds[1, {k}, 0]")),
            ("ctorFields", "ctorHeads[0, 0]".into()),
            ("auxIdx", "auxRules[0]".into()),
            ("params", "parameters[]".into()),
            ("sort", "formersSort[0]".into()),
            ("holes", "root[]".into()),
            ("gty", "generatedTypes[0]".into()),
            ("gen", "generatedRules[0, 0]".into()),
            ("classMember", "classes[0]".into()),
            ("readRecs", "classRead[]".into()),
        ];
        for (name, want) in expected {
            let mut x = example(&defs, id);
            x.p = d.public(&defs[&format!("mpb-{id}-{name}")]);
            x.w = d.witness(&defs[&format!("mw-{id}-{name}")]);
            let t = search(&x);
            assert_eq!(field_of(run(&x, &t)), want, "{id} {name}");
        }
    }
}

#[test]
fn rule_keys_reject_a_repeated_constructor_of_an_extra_source_group() {
    // An extra group (no source entry reads it) whose member lists one constructor twice, and
    // the first auxiliary's rules read it: every earlier field holds and `ruleKeys` refuses.
    let defs = defs();
    for id in EXAMPLES {
        let mut x = example(&defs, id);
        let mut t = search(&x);
        let (gi, mi) = t.aux_rules[0];
        let mut g = x.h.groups[gi].clone();
        let first = g.members[mi].ctors[0].clone();
        let n = g.members[mi].ctors.len();
        if n < 2 {
            continue;
        }
        g.members[mi].ctors = vec![first.clone(); n];
        let nf0 = x.p.auxiliary[0].rules[0].num_fields;
        for r in &mut x.p.auxiliary[0].rules {
            r.ctor = first.index;
            r.num_fields = nf0;
        }
        x.h.groups.push(g);
        t.aux_rules[0] = (x.h.groups.len() - 1, mi);
        let k = x.p.original.members.len();
        assert_eq!(field_of(run(&x, &t)), format!("ruleKeys[{k}]"), "{id}");
    }
}

/// The Lean shapes (`Nested.lean` `shapesSrc`) the gate accepts.
const SHAPES: [&str; 6] = [
    "s-SIdx",
    "s-SProp",
    "s-SFields",
    "s-SApart",
    "s-SAnn",
    "s-SOpt",
];

fn walk_nodes(
    w: &vlean_conleche::judgment::walk::WalkAt,
    out: &mut Vec<vlean_conleche::judgment::walk::WalkAt>,
) {
    use vlean_conleche::judgment::walk::WalkAt as W;
    out.push(w.clone());
    match w {
        W::Pi { hb, .. } => walk_nodes(hb, out),
        W::Cont { hfr, .. } => walk_nodes(hfr, out),
        W::Frame { hwalk, .. } => walk_nodes(hwalk, out),
        W::CtorsCons { htele, hrest, .. } => {
            walk_nodes(htele, out);
            walk_nodes(hrest, out)
        }
        W::TeleCons { ha, hb, .. } => {
            walk_nodes(ha, out);
            walk_nodes(hb, out)
        }
        _ => {}
    }
}

#[test]
fn the_lean_shapes_are_accepted_and_reach_their_feature() {
    use vlean_conleche::judgment::readings::{AnnotationEqAt, IotaRelationAt};
    use vlean_conleche::judgment::walk::WalkAt;
    let defs = defs();
    assert_eq!(defs["built-s-SAlias"], a("built"));
    for id in SHAPES {
        let x = example(&defs, id);
        let t = search(&x);
        let after = run(&x, &t).unwrap_or_else(|e| panic!("{id}: {e:?}"));
        assert_eq!(after, x.p.published(&x.before, &context::no_roles), "{id}");
        let mut nodes = vec![];
        for (_, w) in &t.root.walks {
            walk_nodes(w, &mut nodes);
        }
        for s in &t.seeds {
            walk_nodes(&s.walk, &mut nodes);
        }
        match id {
            "s-SIdx" => {
                assert!(x.p.original.members[0].num_indices > 0);
                let mut t2 = t.clone();
                t2.indices[0][0].0 = vlean_conleche::level::Level::Param(77);
                assert!(field_of(run(&x, &t2)).starts_with("indices[0, 0]"), "{id}");
            }
            "s-SProp" => {
                let sh = vlean_conleche::layout::shape(&x.p, &x.w.sort);
                assert!(sh.is_prop && !sh.large, "{id}");
            }
            "s-SFields" => {
                assert!(
                    nodes.iter().any(|n| matches!(n, WalkAt::Const { .. })),
                    "{id}: no ordinary field"
                );
                assert!(
                    nodes.iter().any(|n| matches!(n, WalkAt::Pi { .. })),
                    "{id}: no Pi field"
                );
                // `WalkAt.pi` `hm`: the body walked at the conclusion's own fuel.
                let mut t2 = t.clone();
                fn bump(w: &mut WalkAt) -> bool {
                    match w {
                        WalkAt::Pi { m, .. } => {
                            *m += 1 << 20;
                            true
                        }
                        WalkAt::Cont { hfr, .. } => bump(hfr),
                        WalkAt::Frame { hwalk, .. } => bump(hwalk),
                        WalkAt::CtorsCons { htele, hrest, .. } => bump(htele) || bump(hrest),
                        WalkAt::TeleCons { ha, hb, .. } => bump(ha) || bump(hb),
                        _ => false,
                    }
                }
                assert!(t2.root.walks.iter_mut().any(|(_, w)| bump(w)));
                assert_eq!(
                    cause(run(&x, &t2)),
                    ("root".into(), "WalkAt", "pi", "hm"),
                    "{id}"
                );
            }
            "s-SApart" => {
                // A row whose key does not match a class carrying its constructor: drop the
                // apartness and the selection refuses.
                let mut t2 = t.clone();
                fn drop_apart(w: &mut WalkAt) -> bool {
                    match w {
                        WalkAt::CtorsCons {
                            hrow, htele, hrest, ..
                        } => {
                            if hrow.apart.iter().any(|a| a.is_some()) {
                                hrow.apart.iter_mut().for_each(|a| *a = None);
                                return true;
                            }
                            drop_apart(htele) || drop_apart(hrest)
                        }
                        WalkAt::Pi { hb, .. } => drop_apart(hb),
                        WalkAt::Cont { hfr, .. } => drop_apart(hfr),
                        WalkAt::Frame { hwalk, .. } => drop_apart(hwalk),
                        WalkAt::TeleCons { ha, hb, .. } => drop_apart(ha) || drop_apart(hb),
                        _ => false,
                    }
                }
                let hit = t2.root.walks.iter_mut().any(|(_, w)| drop_apart(w))
                    || t2.seeds.iter_mut().any(|s| drop_apart(&mut s.walk));
                assert!(hit, "{id}: no row needs apartness");
                let (f, j, r, p) = cause(run(&x, &t2));
                assert!(f == "root" || f == "seeds", "{id} {f}");
                assert_eq!((j, r, p), ("RowSelectAt", "", "keys"), "{id}");
            }
            "s-SOpt" => {
                // The binary annotation reading of `optParam`: read as plain levels, refused.
                let binary = |r: &IotaRelationAt| {
                    matches!(r, IotaRelationAt::Annotated(ps, fs)
                        if ps.iter().chain(fs).any(|a| matches!(a, AnnotationEqAt::Binary(_))))
                };
                let (r, l) = t
                    .iota
                    .iter()
                    .enumerate()
                    .find_map(|(r, xs)| xs.iter().position(binary).map(|l| (r, l)))
                    .expect("a binary annotation reading");
                let mut t2 = t.clone();
                if let IotaRelationAt::Annotated(ps, fs) = &mut t2.iota[r][l] {
                    for a in ps.iter_mut().chain(fs.iter_mut()) {
                        if matches!(a, AnnotationEqAt::Binary(_)) {
                            *a = AnnotationEqAt::Levels;
                        }
                    }
                }
                assert_eq!(
                    cause(run(&x, &t2)),
                    ("iota".into(), "AnnotationEqAt", "levels", "same"),
                    "{id}"
                );
            }
            _ => {}
        }
    }
    // The gate's verdicts on the aimed shape mutations, at their exact fields.
    let d = D { defs: &defs };
    for (id, name, want) in [
        ("s-SProp", "large", "largeAllowed[]"),
        ("s-SOpt", "noAnn", "iota[0, 0]"),
        ("s-SAlias", "none", "root[]"),
    ] {
        let mut x = example(&defs, id);
        x.p = d.public(&defs[&format!("mpb-{id}-{name}")]);
        x.w = d.witness(&defs[&format!("mw-{id}-{name}")]);
        x.h.annotations = d
            .list(&defs[&format!("mann-{id}-{name}")], |d, y| {
                let t = d.form(y, "t");
                match d.r(&t[1]) {
                    S::F(v) if v[0] == a("some") => Some((d.nat(&t[0]), d.nat(&v[1]))),
                    _ => None,
                }
            })
            .into_iter()
            .flatten()
            .collect();
        let t = search(&x);
        let got = field_of(run(&x, &t));
        assert!(
            got.starts_with(want.split('[').next().unwrap()),
            "{id} {name}: {got}"
        );
        if name != "noAnn" {
            assert_eq!(got, want, "{id} {name}");
        }
    }
}

#[test]
fn rule_shapes_reject_an_auxiliary_rule_claiming_a_second_recorded_field_count() {
    // The context records the last rule's constructor with a second field count (the context
    // relation admits it), and the first auxiliary's rule claims it: `auxRules` holds, the rule's
    // shape disagrees with its class's constructor.
    let defs = defs();
    for id in EXAMPLES {
        let mut x = example(&defs, id);
        let t = search(&x);
        let (gi, _) = t.aux_rules[0];
        let np = x.h.groups[gi].num_params;
        let last = x.p.auxiliary[0].rules.last().unwrap().clone();
        for r in &mut x.p.auxiliary[0].rules {
            if r.ctor == last.ctor {
                r.num_fields += 1;
            }
        }
        x.before.decls.ctor_data.push((
            last.ctor,
            np,
            last.num_fields + 1,
            vlean_conleche::context::Provider::At(0),
        ));
        let k = x.p.original.members.len();
        assert_eq!(field_of(run(&x, &t)), format!("ruleShapes[{k}]"), "{id}");
    }
}
