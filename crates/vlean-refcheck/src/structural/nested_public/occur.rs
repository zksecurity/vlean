//! Replay of the `occur` rules of the nested public certificate (`docs/nested-public/occur.md`).

use vlean_cert::RuleInstance;

use super::NpFact;
use crate::structural::Structural;
use crate::{Error, Result, Stores};

/// The fact a `occur` row concludes.
pub(super) fn conclusion(_row: &RuleInstance) -> Option<NpFact> {
    None
}

/// Check an unranked `occur` row.
pub(super) fn validate(_s: &Structural, row: &RuleInstance, _stores: &Stores<'_>) -> Result<()> {
    Err(Error(format!("unsupported occur rule {}", row.rule)))
}
