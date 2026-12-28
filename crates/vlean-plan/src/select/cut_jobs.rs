use super::{core, Budget, MeasuredBoundary, Source, Unit, Work};
use crate::cut::{self, Piece};
use eyre::{ensure, Result, WrapErr};
use std::borrow::Cow;
use vlean_cert::Certificate;
use vlean_refcheck::CheckedBatch;

pub(super) fn may_split(unit: &Unit, source: &Source) -> bool {
    matches!(
        source.recorder.declarations()[unit.index],
        super::Declaration::Simple(_)
    )
}

pub(super) fn can_retry(reason: &str) -> bool {
    reason.starts_with("row budget exceeded")
        || reason.starts_with("memory budget exceeded")
        || reason == "resource-limit"
}

pub(super) enum CutPhase {
    Search,
    Glue,
    Replay,
    Reload,
}

pub(super) struct PreparedCut {
    cert: Certificate,
    checked: CheckedBatch,
    pub(super) boundary: MeasuredBoundary,
}

impl PreparedCut {
    pub(super) fn record(source: &mut Source, unit: &Unit, limit: Option<u64>) -> Result<Self> {
        let cert = source.emit_recording(&[unit.index], limit, None)?;
        Self::from_certificate(source, unit, cert)
    }

    pub(super) fn from_certificate(
        source: &Source,
        unit: &Unit,
        cert: Certificate,
    ) -> Result<Self> {
        let checked = vlean_refcheck::check(&cert)?;
        source.check_exports(&[unit.index], checked.exports.iter().map(core))?;
        Ok(Self::from_checked(cert, checked))
    }

    pub(super) fn from_checked(cert: Certificate, checked: CheckedBatch) -> Self {
        let boundary = (
            checked.imports.iter().map(core).collect(),
            Work::new(
                cert.rules.len() as u64,
                cert.stores.expressions.rows.len() as u64,
            ),
        );
        Self {
            cert,
            checked,
            boundary,
        }
    }

    pub(super) fn split(
        self,
        source: &mut Source,
        unit: &Unit,
        budget: Budget,
        scratch: Option<&std::path::Path>,
        phase: impl Fn(CutPhase),
    ) -> Result<Vec<Piece>> {
        // Release recorder scratch before cutting, and the original witness
        // before reconstructing another whole certificate.
        phase(CutPhase::Search);
        cut::trim_heap();
        let mut spool = scratch.map(cut::PieceSpool::new).transpose()?;
        let mut pieces = if let Some(spool) = &mut spool {
            cut::split_owned_each(self.cert, &self.checked, budget, source.costs(), |piece| {
                spool.push(piece)
            })?;
            cut::trim_heap();
            phase(CutPhase::Reload);
            spool.load()?
        } else {
            cut::split_owned(self.cert, &self.checked, budget, source.costs())?
        };
        cut::trim_heap();
        phase(CutPhase::Glue);
        let inputs = if let Some(spool) = &spool {
            // Reload the original, digest-checked pieces after replay.
            // Until then the joined witness can own the rule allocations.
            spool.uncache();
            pieces
                .drain(..)
                .map(|p| Cow::Owned(p.certificate))
                .collect()
        } else {
            pieces
                .iter()
                .map(|p| Cow::Borrowed(&p.certificate))
                .collect()
        };
        let glued = cut::assemble_glued(inputs).wrap_err("reassembling cut declaration")?;
        cut::trim_heap();
        phase(CutPhase::Replay);
        let replay = vlean_refcheck::check(&glued).wrap_err("replaying reassembled declaration")?;
        drop(glued);
        ensure!(
            replay.exports == self.checked.exports,
            "reassembled declaration changed its triple"
        );
        source.check_exports(&[unit.index], replay.exports.iter().map(core))?;
        drop(replay);
        if let Some(mut spool) = spool {
            cut::trim_heap();
            phase(CutPhase::Reload);
            spool.load()
        } else {
            Ok(pieces)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_capped_census_is_not_an_authoritative_refusal() {
        assert!(can_retry("resource-limit"));
        assert!(can_retry("row budget exceeded before cutting"));
        assert!(!can_retry("uncovered: theorem-unfolding"));
    }
}
