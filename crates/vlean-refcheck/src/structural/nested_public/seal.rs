//! Replay of the `seal` rules of the nested public certificate (`docs/nested-public/seal.md`).
//! The hooks use the wide signatures: several facts per row and the digests.

use vlean_cert::RuleInstance;

use super::{Context, NpFact};
use crate::structural::Structural;
use crate::{Error, Result};

/// The facts a `seal` row concludes.
pub(super) fn conclusion(_row: &RuleInstance) -> Vec<NpFact> {
    Vec::new()
}

/// Check an unranked `seal` row.
pub(super) fn validate(
    _s: &Structural,
    row: &RuleInstance,
    _cx: &mut Context<'_, '_, '_>,
) -> Result<()> {
    Err(Error(format!("unsupported seal rule {}", row.rule)))
}
