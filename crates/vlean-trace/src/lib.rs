//! Tracing kernel (roadmap step 5): a Rust port of Lean's official kernel, v4.36.0
//! (`third_party/lean4-kernel`). See `PORT.md` for the correspondence and the deviations.
//! Untrusted: a mistake costs completeness, never soundness.

pub mod emission;
pub mod env;
pub mod expr;
pub mod inductive;
pub mod level;
pub mod tc;

use env::{Declaration, Env};
use tc::{Options, Stats, TypeChecker};

/// Result of checking an export.
#[derive(Default, Debug)]
pub struct Report {
    pub checked: u64,
    pub failed: Vec<(String, String)>,
    /// Inductive blocks admitted by the ported `add_inductive_fn`.
    pub checked_blocks: u64,
    /// Nested inductive blocks added without admission checks (not ported yet).
    pub unchecked_blocks: u64,
    /// Declarations that fail with opaque theorems and pass when theorems may be unfolded
    /// (open question 1 of DESIGN.md).
    pub needs_theorem_unfold: Vec<String>,
    pub stats: Stats,
}

/// Checks every declaration in order and adds it to the environment, as `environment::add` does.
/// A failing declaration is reported and still added, so that its dependents can be checked.
pub fn check_all(env: &mut Env, decls: Vec<Declaration>, opts: Options) -> Report {
    let mut rep = Report::default();
    for d in decls {
        let cp = env.store.checkpoint();
        match d {
            Declaration::Simple(c) => {
                let res = {
                    let mut tc = TypeChecker::new(env, opts);
                    let r = tc.check_simple(&c);
                    merge(&mut rep.stats, &tc.stats);
                    r
                };
                let res = match res {
                    Err(e) if !opts.unfold_theorems => {
                        let retry = Options {
                            unfold_theorems: true,
                        };
                        if TypeChecker::new(env, retry).check_simple(&c).is_ok() {
                            rep.needs_theorem_unfold.push(env.name_string(c.name));
                            Ok(())
                        } else {
                            Err(e)
                        }
                    }
                    r => r,
                };
                match res {
                    Ok(()) => rep.checked += 1,
                    Err(e) => rep.failed.push((env.name_string(c.name), e.0)),
                }
                env.add(c);
            }
            Declaration::Inductive { types, ctors, recs } => {
                let all: Vec<_> = types.iter().chain(&ctors).chain(&recs).cloned().collect();
                let name = env.name_string(types[0].name);
                match inductive::add_inductive(env, opts, types, ctors, recs) {
                    Ok(inductive::Outcome::Checked) => rep.checked_blocks += 1,
                    Ok(inductive::Outcome::NestedUnsupported) => rep.unchecked_blocks += 1,
                    Err(e) => rep.failed.push((name, e.0)),
                }
                for c in all {
                    if env.get(c.name).is_none() {
                        env.add(c);
                    }
                }
            }
        }
        // Terms built while checking are scratch: constants refer only to exported terms.
        env.store.rollback(cp);
    }
    rep
}

fn merge(into: &mut Stats, from: &Stats) {
    for (k, v) in &from.counts {
        *into.counts.entry(k).or_default() += v;
    }
    into.theorem_unfolds += from.theorem_unfolds;
}
