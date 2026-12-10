//! Replay of the unranked `generator` rules of the nested public certificate.

use vlean_cert::RuleInstance;

use crate::structural::Structural;
use crate::{Error, Result, Stores};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Fact {}

pub(super) fn conclusion(_row: &RuleInstance) -> Option<Fact> {
    None
}

pub(super) fn validate(_s: &Structural, row: &RuleInstance, _stores: &Stores<'_>) -> Result<()> {
    Err(Error(format!("unsupported generator rule {}", row.rule)))
}
