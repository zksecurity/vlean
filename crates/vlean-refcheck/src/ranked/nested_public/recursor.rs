//! Replay of the ranked `recursor` rules of the nested public certificate.

use crate::ranked::{Fact, Replay};
use crate::{Error, Result};

/// Check a ranked `recursor` row; return the ranked fact it concludes, if any.
pub(super) fn replay(r: &Replay<'_, '_>) -> Result<Option<Fact>> {
    Err(Error(format!(
        "unsupported ranked recursor rule {}",
        r.row.rule
    )))
}
