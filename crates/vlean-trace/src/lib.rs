//! Tracing kernel: a Rust port of Lean's official kernel, v4.36.0
//! (`third_party/lean4-kernel`). See `PORT.md` for the correspondence and the deviations.
//! Untrusted: a mistake costs completeness, never soundness.

pub mod certificate;
pub mod emission;
pub mod env;
pub mod expr;
pub mod fragment;
mod index;
pub mod inductive;
pub mod lenient;
pub mod level;
mod load;
pub mod nested_public;
pub mod tc;

use env::{Declaration, Env};
use tc::{Options, Stats, TypeChecker};

#[derive(Default, Debug)]
pub struct Report {
    pub checked: u64,
    pub failed: Vec<(String, String)>,
    pub checked_blocks: u64,
    /// Always zero: nested blocks are admitted too.
    pub unchecked_blocks: u64,
    /// Declarations that fail with opaque theorems and pass when theorems may be unfolded.
    pub needs_theorem_unfold: Vec<String>,
    pub stats: Stats,
    pub fragment: Option<fragment::FragmentReport>,
}

/// Checks every declaration in order and adds it to the environment, as `environment::add` does.
/// A failing declaration is reported and still added, so that its dependents can be checked.
pub fn check_all(env: &mut Env, decls: Vec<Declaration>, opts: Options) -> Report {
    check_all_impl(env, decls, opts, false)
}

/// `check_all` that also reports, per declaration, the excluded kernel operations it executed.
/// The labels do not change the acceptance result.
pub fn check_all_with_fragment_report(
    env: &mut Env,
    decls: Vec<Declaration>,
    opts: Options,
) -> Report {
    check_all_impl(env, decls, opts, true)
}

fn check_all_impl(
    env: &mut Env,
    decls: Vec<Declaration>,
    opts: Options,
    report_fragment: bool,
) -> Report {
    use fragment::{DeclarationFragment, FragmentStatus, UnsupportedStep};
    let mut rep = Report {
        fragment: report_fragment.then(fragment::FragmentReport::default),
        ..Report::default()
    };
    for d in decls {
        let cp = env.store.checkpoint();
        match d {
            Declaration::Simple(c) => {
                let check = |tc: &mut TypeChecker<'_>| {
                    if inductive::nested::reserved(&tc.env.names, c.name) {
                        return Err(tc::KernelError::operational(
                            "admitted declaration uses the reserved _nested prefix".into(),
                        ));
                    }
                    tc.check_simple(&c)
                };
                let (res, mut selected_stats) = {
                    let mut tc = TypeChecker::new(env, opts);
                    let r = check(&mut tc);
                    (r, tc.stats)
                };
                let res = match res {
                    Err(e) if !opts.unfold_theorems => {
                        let retry = Options {
                            unfold_theorems: true,
                        };
                        let mut tc = TypeChecker::new(env, retry);
                        if check(&mut tc).is_ok() {
                            rep.needs_theorem_unfold.push(tc.env.name_string(c.name));
                            selected_stats = tc.stats;
                            Ok(())
                        } else {
                            Err(e)
                        }
                    }
                    r => r,
                };
                merge(&mut rep.stats, &selected_stats);
                if let Some(report) = &mut rep.fragment {
                    let steps = selected_stats.unsupported_steps();
                    report.declarations.push(DeclarationFragment::simple(
                        env.name_string(c.name),
                        &c.kind,
                        steps,
                        &res,
                    ));
                }
                // A failed declaration is added for its dependents, but never in place of a
                // checked one, and never as a quotient constant: `add_quot` installs nothing
                // when it fails, so quotient reduction stays disabled.
                let add = res.is_ok()
                    || !matches!(c.kind, env::ConstKind::Quot(_)) && env.get(c.name).is_none();
                match res {
                    Ok(()) => rep.checked += 1,
                    Err(e) => rep.failed.push((env.name_string(c.name), e.0)),
                }
                if add {
                    env.add(c);
                }
            }
            Declaration::Inductive { types, ctors, recs } => {
                let all: Vec<_> = types.iter().chain(&ctors).chain(&recs).cloned().collect();
                let name = types.first().map_or_else(
                    || "<empty inductive block>".into(),
                    |c| env.name_string(c.name),
                );
                let result = inductive::add_inductive(env, opts, types, ctors, recs);
                if let Some(report) = &mut rep.fragment {
                    let (status, step, error) = match &result {
                        Ok(inductive::Outcome::Checked) => (
                            FragmentStatus::Unsupported,
                            UnsupportedStep::InductiveAdmission,
                            None,
                        ),
                        Ok(inductive::Outcome::NestedChecked) => (
                            FragmentStatus::Unsupported,
                            UnsupportedStep::NestedInductiveAdmission,
                            None,
                        ),
                        Err(e) => (
                            FragmentStatus::Rejected,
                            UnsupportedStep::InductiveAdmission,
                            Some(e.0.clone()),
                        ),
                    };
                    for c in &all {
                        report.declarations.push(DeclarationFragment {
                            name: env.name_string(c.name),
                            status,
                            steps: std::collections::BTreeMap::from([(step, 1)]),
                            error: error.clone(),
                        });
                    }
                }
                match result {
                    Ok(_) => rep.checked_blocks += 1,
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
