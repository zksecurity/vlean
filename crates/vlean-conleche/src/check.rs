//! The nested admission arm (`fv/Spec/TermAdmission/Admitted.lean` `Admits.nested`) as an
//! executable check over explicit witnesses and derivations.

use crate::arm::{self, History};
use crate::block::PublicBlock;
use crate::cert::{check_certificate, Certificate};
use crate::context::{self, Context};
use crate::layout::{RelaxedWitness, Sources};
use crate::premise::PremiseId;
use crate::sources;
use crate::valid;

/// Checks every premise of `Admits.nested` but `previous` (the history's own admission, whose
/// results `before` and `h` are) with the source view `src`, the witness `w` and the
/// derivations `t`, and returns the context the arm publishes (`after`), or the first failing
/// premise. The inputs are validated first.
pub fn check_relaxed(
    h: &History,
    before: &Context,
    p: &PublicBlock,
    src: &Sources,
    w: &RelaxedWitness,
    t: &Certificate,
) -> Result<Context, PremiseId> {
    valid::validate(w).map_err(|_| PremiseId::InvalidInput)?;
    valid::validate_vlean(p, src, &h.groups).map_err(|_| PremiseId::InvalidInput)?;
    // Admits.nested names
    arm::new_names(h, p)?;
    // Admits.nested unprotected
    arm::unprotected(p)?;
    // the source view `src : Sources before (sourceGroups prior)`
    sources::check(before, &h.groups, src)?;
    // Admits.nested step: the certificate at the history's roles and annotations. The roles of
    // the block's own positions are `none` once `unprotected` holds (`context::no_roles`).
    check_certificate(
        &context::no_roles,
        &h.annotations,
        &h.groups,
        before,
        p,
        src,
        w,
        t,
    )
}
