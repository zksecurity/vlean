//! Replay of the `select` rules of the nested public certificate (`docs/nested-public/select.md`).

use vlean_cert::RuleInstance;

use super::NpFact;
use crate::structural::Structural;
use crate::{Error, Result, Stores};

/// The fact a `select` row concludes.
pub(super) fn conclusion(_row: &RuleInstance) -> Option<NpFact> {
    None
}

/// Check an unranked `select` row.
pub(super) fn validate(_s: &Structural, row: &RuleInstance, _stores: &Stores<'_>) -> Result<()> {
    Err(Error(format!("unsupported select rule {}", row.rule)))
}
