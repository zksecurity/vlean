//! Replay of the ranked `infer` rules of the nested public certificate.

use crate::ranked::{Fact, Replay};
use crate::{Error, Result};

/// Check a ranked `infer` row; return the ranked fact it concludes, if any.
pub(super) fn replay(r: &Replay<'_, '_>) -> Result<Option<Fact>> {
    Err(Error(format!(
        "unsupported ranked infer rule {}",
        r.row.rule
    )))
}
