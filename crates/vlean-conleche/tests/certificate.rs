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
