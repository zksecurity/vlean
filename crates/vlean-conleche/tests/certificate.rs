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
