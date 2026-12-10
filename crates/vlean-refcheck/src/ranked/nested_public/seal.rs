//! Replay of the ranked `seal` rules of the nested public certificate.

use super::Context;
use crate::ranked::Fact;
use crate::{Error, Result};

/// Check a ranked `seal` row; return the ranked fact it concludes, if any.
pub(super) fn replay(cx: &mut Context<'_, '_, '_, '_>) -> Result<Option<Fact>> {
    Err(Error(format!(
        "unsupported ranked seal rule {}",
        cx.row.rule
    )))
}
