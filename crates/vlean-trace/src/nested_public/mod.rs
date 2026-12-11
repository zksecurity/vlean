//! The producer of the Lean nested rule's certificate (`fv/Spec/TermAdmission/Admitted.lean`
//! `Admits.nested`, `fv/Spec/Rules/Families/NestedPublicRelaxedCertificate.lean`) for a nested
//! block of the recorder's environment.
//!
//! `produce` reads the block and the part of the preceding environment it reaches (`source`),
//! computes the witness as the Lean build does (`witness`), searches the derivations
//! (`vlean_conleche::search::cert`) and accepts the result only when
//! `vlean_conleche::check::check_relaxed` accepts it. A block it cannot certify is declined with
//! the step or premise that failed.

pub mod emit;
pub mod source;
pub mod term;
pub mod witness;

use vlean_conleche::arm::History;
use vlean_conleche::block::PublicBlock;
use vlean_conleche::cert::Certificate;
use vlean_conleche::check::check_relaxed;
use vlean_conleche::context::{self, Context};
use vlean_conleche::layout::{RelaxedWitness, Sources};
use vlean_conleche::premise::PremiseId;
use vlean_conleche::search::cert::{certificate, Gate};

use crate::env::{ConstInfo, Env};
use source::{Members, Names};

/// Why a block has no certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Declined {
    /// The block or a term it reaches has no image in the rule's terms.
    Unencodable(String),
    /// A step of the witness build (`relaxedBuild`) found no value.
    Witness(witness::Step),
    /// `check_relaxed` rejects the produced certificate at this premise.
    Premise(PremiseId),
}

impl std::fmt::Display for Declined {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Declined::Unencodable(m) => write!(f, "unencodable: {m}"),
            Declined::Witness(s) => write!(f, "witness step {s} failed"),
            Declined::Premise(p) => write!(f, "premise {p:?}"),
        }
    }
}

/// A certificate `check_relaxed` accepts, with its inputs and the context it publishes.
pub struct Produced {
    pub h: History,
    pub before: Context,
    pub p: PublicBlock,
    pub src: Sources,
    pub w: RelaxedWitness,
    pub t: Certificate,
    pub after: Context,
}

/// The certificate of the nested block `types`/`ctors`/`recs`, whose constants are not yet in
/// `env`.
pub fn produce(
    env: &Env,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
) -> Result<Produced, Declined> {
    // The con-leche mirrors refuse (panic) a value outside their range rather than compute a
    // different result; a refusal declines the block.
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        produce_unguarded(env, types, ctors, recs)
    }))
    .unwrap_or_else(|panic| {
        let m = panic
            .downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| panic.downcast_ref::<String>().cloned())
            .unwrap_or_default();
        Err(Declined::Unencodable(format!("the producer refused: {m}")))
    })
}

fn produce_unguarded(
    env: &Env,
    types: &[ConstInfo],
    ctors: &[ConstInfo],
    recs: &[ConstInfo],
) -> Result<Produced, Declined> {
    let names = Names::new(env);
    let m = Members::new(&names, types.to_vec(), ctors.to_vec(), recs.to_vec())
        .map_err(|e| Declined::Unencodable(e.0))?;
    let x = source::inputs(env, &names, &m).map_err(|e| Declined::Unencodable(e.0))?;
    let g = Gate::default();
    let w = witness::relaxed_build(&context::no_roles, &x.before, &x.p, &x.src, g)
        .map_err(Declined::Witness)?;
    let t = certificate(&context::no_roles, &x.h, &x.before, &x.p, &x.src, &w, g);
    let after = check_relaxed(&x.h, &x.before, &x.p, &x.src, &w, &t).map_err(Declined::Premise)?;
    Ok(Produced {
        h: x.h,
        before: x.before,
        p: x.p,
        src: x.src,
        w,
        t,
        after,
    })
}
