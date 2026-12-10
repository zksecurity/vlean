//! Replay of the `tables` rules of the nested public certificate (`docs/nested-public/tables.md`).

use vlean_cert::RuleInstance;

use super::NpFact;
use crate::structural::Structural;
use crate::{Error, Result, Stores};

/// The fact a `tables` row concludes.
pub(super) fn conclusion(_row: &RuleInstance) -> Option<NpFact> {
    None
}

/// Check an unranked `tables` row.
pub(super) fn validate(_s: &Structural, row: &RuleInstance, _stores: &Stores<'_>) -> Result<()> {
    Err(Error(format!("unsupported tables rule {}", row.rule)))
}
