//! The arm and source-view premises on the Lean nested examples (`tests/fixtures/nested.sexp`,
//! whose blocks, sources and contexts Lean proves admissible), and one mutation per premise,
//! rejected at exactly that premise.

mod common;

use std::collections::HashMap;
use std::rc::Rc;

use common::vlean::*;
use common::*;

use vlean_conleche::arm::{self, History};
use vlean_conleche::block::*;
use vlean_conleche::context::{Context, Provider, SlotKind};
use vlean_conleche::layout::{SourceEntry, Sources};
use vlean_conleche::premise::PremiseId;
use vlean_conleche::sources;
use vlean_conleche::vlean::{DeclName, Expr, Level};

const EXAMPLES: [&str; 6] = ["rose", "syntax", "box", "mutual", "layers", "throughbox"];

struct Example {
    before: Context,
    history: History,
    block: PublicBlock,
    sources: Sources,
}

/// A premise and a mutation of an accepted example that it rejects.
type Mutation = (PremiseId, Box<dyn Fn(&mut Example)>);

fn defs() -> HashMap<String, S> {
    load_defs(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/nested.sexp"
    ))
}

fn example(defs: &HashMap<String, S>, id: &str) -> Example {
    let d = D { defs };
    let get = |k: &str| defs[&format!("{k}-{id}")].clone();
    Example {
        before: d.context(&get("ctx")),
        history: History {
            constants: d.list(&get("prior"), |d, y| {
                let t = d.form(y, "t");
                (d.nat(&t[0]), d.dname(&t[1]))
            }),
            groups: d.list(&get("groups"), |d, y| d.group(y)),
            annotations: d
                .list(&get("ann"), |d, y| {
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
        },
        block: d.public(&get("pb")),
        sources: d.sources(&get("src")),
    }
}

fn check_sources(x: &Example) -> Result<(), PremiseId> {
    sources::check(&x.before, &x.history.groups, &x.sources)
}

#[test]
fn the_lean_examples_meet_the_arm_and_source_premises() {
    let defs = defs();
    for id in EXAMPLES {
        let x = example(&defs, id);
        assert_eq!(arm::new_names(&x.history, &x.block), Ok(()), "{id}");
        assert_eq!(arm::unprotected(&x.block), Ok(()), "{id}");
        assert_eq!(check_sources(&x), Ok(()), "{id}");
    }
}

#[test]
fn names_reused_or_protected_are_rejected() {
    let defs = defs();
    let mut x = example(&defs, "rose");
    let old = x.history.constants[0].1.clone();
    // Rose's constants: the former, the constructor `node`, the recursor, the auxiliary.
    x.block.original.members[0].ctors[0].constant.name = old;
    assert_eq!(
        arm::new_names(&x.history, &x.block),
        Err(PremiseId::P2Names(1))
    );
    let mut x = example(&defs, "rose");
    x.block.auxiliary[0].constant.name = DeclName::of(&["Quot", "sound"]);
    let last = x.block.constants().len() - 1;
    assert_eq!(
        arm::unprotected(&x.block),
        Err(PremiseId::P3Unprotected(last))
    );
}

fn sort(u: Level) -> Expr {
    Expr::Sort(u)
}

fn succ(u: Level) -> Level {
    Level::Succ(Box::new(u))
}

/// A context extended by a definition slot `60` (arity 1) and an alias slot `61`, both typed and
/// valued at one provider, and the entries reading them.
fn with_definitions(x: &mut Example) -> (SourceEntry, SourceEntry) {
    let s = &mut x.before.env;
    let def_ty = sort(succ(Level::Param(0)));
    let body = sort(Level::Param(0));
    for c in [60, 61] {
        s.kind.set(c, SlotKind::Definition);
    }
    s.const_type.push((60, 1, def_ty.clone(), Provider::At(2)));
    s.const_value.push((60, body.clone(), Provider::At(2)));
    s.const_type
        .push((61, 0, sort(succ(Level::Zero)), Provider::At(3)));
    s.const_value
        .push((61, Expr::Const(0, vec![]), Provider::At(3)));
    (
        SourceEntry::Definition(60, 1, def_ty, body),
        SourceEntry::Alias(61, 0, succ(Level::Zero)),
    )
}

#[test]
fn each_source_premise_rejects_its_mutation() {
    let defs = defs();
    let base = || example(&defs, "rose");
    // Rose's entries: the former, then `nil` (position 0, no field), then `cons`.
    let (former, nil, cons) = (0, 1, 2);
    let cases: Vec<Mutation> = vec![
        (
            PremiseId::S1Distinct,
            Box::new(move |x| {
                let e = x.sources.entries[nil].clone();
                x.sources.entries.push(e)
            }),
        ),
        (
            PremiseId::S2Typed(3),
            Box::new(move |x| {
                x.sources
                    .entries
                    .push(SourceEntry::TypeOnly(99, 0, sort(Level::Zero)))
            }),
        ),
        (
            PremiseId::S2Syntax(3),
            Box::new(move |x| {
                x.before
                    .env
                    .const_type
                    .push((50, 0, Expr::BVar(0), Provider::At(0)));
                x.sources
                    .entries
                    .push(SourceEntry::TypeOnly(50, 0, Expr::BVar(0)))
            }),
        ),
        (
            PremiseId::S2Group(former),
            Box::new(move |x| {
                if let SourceEntry::Former(g, _) = &mut x.sources.entries[former] {
                    g.num_params += 1;
                }
            }),
        ),
        (
            PremiseId::S2Member(former),
            Box::new(move |x| {
                if let SourceEntry::Former(_, m) = &mut x.sources.entries[former] {
                    m.num_indices += 1;
                }
            }),
        ),
        (
            PremiseId::S2IndData(former),
            Box::new(move |x| x.before.decls.ind_data.clear()),
        ),
        (
            PremiseId::S2CtorAt(nil),
            Box::new(move |x| {
                if let SourceEntry::Ctor(_, _, _, j, _) = &mut x.sources.entries[nil] {
                    *j = 1;
                }
            }),
        ),
        (
            PremiseId::S2CtorOf(nil),
            Box::new(move |x| x.before.decls.ctor_of.clear()),
        ),
        (
            PremiseId::S2CtorData(cons),
            Box::new(move |x| {
                if let SourceEntry::Ctor(_, _, _, _, nf) = &mut x.sources.entries[cons] {
                    *nf += 1;
                }
            }),
        ),
        (
            PremiseId::S3Complete(former, 1),
            Box::new(move |x| {
                x.sources.entries.remove(cons);
            }),
        ),
    ];
    for (id, mutate) in cases {
        let mut x = base();
        mutate(&mut x);
        assert_eq!(check_sources(&x), Err(id.clone()), "{id:?}");
    }
}

#[test]
fn definition_and_alias_entries_read_one_provider() {
    let defs = defs();
    let base = || {
        let mut x = example(&defs, "rose");
        let (def, alias) = with_definitions(&mut x);
        x.sources.entries.push(def);
        x.sources.entries.push(alias);
        x
    };
    assert_eq!(check_sources(&base()), Ok(()));
    let (def, alias) = (3, 4);
    let cases: Vec<Mutation> = vec![
        (
            PremiseId::S2BodySyntax(def),
            Box::new(move |x| {
                if let SourceEntry::Definition(_, _, _, b) = &mut x.sources.entries[def] {
                    *b = Expr::App(Rc::new(b.clone()), Rc::new(Expr::BVar(0)));
                }
            }),
        ),
        (
            PremiseId::S2Kind(def),
            Box::new(move |x| x.before.env.kind.set(60, SlotKind::TheoremSlot)),
        ),
        (
            PremiseId::S2NatOp(alias),
            Box::new(move |x| x.before.env.nat_op_class.set(61, 3)),
        ),
        (
            PremiseId::S2Eliminator(def),
            Box::new(move |x| x.before.env.eliminator.set(60, true)),
        ),
        (
            // The type and the value are facts of different providers.
            PremiseId::S2Value(def),
            Box::new(move |x| x.before.env.const_value[0].2 = Provider::At(4)),
        ),
        (
            PremiseId::S2Value(alias),
            Box::new(move |x| {
                if let SourceEntry::Alias(_, t, _) = &mut x.sources.entries[alias] {
                    *t = 1;
                }
            }),
        ),
    ];
    for (id, mutate) in cases {
        let mut x = base();
        mutate(&mut x);
        assert_eq!(check_sources(&x), Err(id.clone()), "{id:?}");
    }
}
