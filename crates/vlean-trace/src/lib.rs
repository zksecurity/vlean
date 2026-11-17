//! Tracing kernel (roadmap step 5): a Rust port of Lean's official kernel, v4.36.0
//! (`third_party/lean4-kernel`). See `PORT.md` for the correspondence and the deviations.
//! Untrusted: a mistake costs completeness, never soundness.

pub mod env;
pub mod expr;
pub mod level;
pub mod tc;

use env::{Declaration, Env};
use tc::{Options, Stats, TypeChecker};

/// Result of checking an export.
#[derive(Default, Debug)]
pub struct Report {
    pub checked: u64,
    pub failed: Vec<(String, String)>,
    /// Inductive blocks added without admission checks (admission is not ported yet).
    pub unchecked_blocks: u64,
    pub stats: Stats,
}

/// Checks every declaration in order and adds it to the environment, as `environment::add` does.
/// A failing declaration is reported and still added, so that its dependents can be checked.
pub fn check_all(env: &mut Env, decls: Vec<Declaration>, opts: Options) -> Report {
    let mut rep = Report::default();
    for d in decls {
        match d {
            Declaration::Simple(c) => {
                let res = {
                    let mut tc = TypeChecker::new(env, opts);
                    let r = tc.check_simple(&c);
                    merge(&mut rep.stats, &tc.stats);
                    r
                };
                match res {
                    Ok(()) => rep.checked += 1,
                    Err(e) => rep.failed.push((env.name_string(c.name), e.0)),
                }
                env.add(c);
            }
            Declaration::Inductive { types, ctors, recs } => {
                rep.unchecked_blocks += 1;
                for c in types.into_iter().chain(ctors).chain(recs) {
                    env.add(c);
                }
            }
        }
    }
    rep
}

fn merge(into: &mut Stats, from: &Stats) {
    for (k, v) in &from.counts {
        *into.counts.entry(k).or_default() += v;
    }
    into.theorem_unfolds += from.theorem_unfolds;
}
