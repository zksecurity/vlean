//! Replay of the ranked `shift` rules of the nested public certificate.

use crate::ranked::{Fact as RankedFact, Replay};
use crate::{Error, Result};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Fact {}

pub(super) fn replay(r: &Replay<'_, '_>) -> Result<RankedFact> {
    Err(Error(format!(
        "unsupported ranked shift rule {}",
        r.row.rule
    )))
}
