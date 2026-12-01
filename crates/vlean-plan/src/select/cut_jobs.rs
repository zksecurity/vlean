use super::{core, Budget, BudgetLimit, MeasuredBoundary, Selection, Source, Unit, Work};
use crate::cut::{self, Piece};
use eyre::{ensure, Result, WrapErr};
use vlean_cert::Certificate;
use vlean_refcheck::CheckedBatch;

pub(super) fn may_split(unit: &Unit, source: &Source) -> bool {
    matches!(source.decls[unit.index], super::Declaration::Simple(_))
}

pub(super) fn can_retry(reason: &str, selection: &Selection) -> bool {
    reason.starts_with("row budget exceeded")
        || reason.starts_with("memory budget exceeded")
        || (selection.record_rows.is_some() && reason == "resource-limit")
}

pub(super) fn row_limit(selection: &Selection) -> u64 {
    selection.record_rows.unwrap_or(1_048_576).min(1 << 24)
}

pub(super) struct PreparedCut {
    cert: Certificate,
    checked: CheckedBatch,
    pub(super) boundary: MeasuredBoundary,
}

impl PreparedCut {
    pub(super) fn record(source: &mut Source, unit: &Unit, limit: u64) -> Result<Self> {
        let cert = source.emit(&[unit.index], limit).map_err(|err| {
            if err.is::<BudgetLimit>() {
                BudgetLimit(format!(
                    "whole derivation of {} exceeded the recording limit of \
                     {limit} rule rows before cutting",
                    unit.entries[0].name
                ))
                .into()
            } else {
                err
            }
        })?;
        Self::from_certificate(source, unit, cert)
    }

    pub(super) fn from_certificate(
        source: &Source,
        unit: &Unit,
        cert: Certificate,
    ) -> Result<Self> {
        let checked = vlean_refcheck::check(&cert)?;
        source.check_exports(&[unit.index], checked.exports.iter().map(core))?;
        let boundary = (
            checked.imports.iter().map(core).collect(),
            Work::new(
                cert.rules.len() as u64,
                cert.stores.expressions.rows.len() as u64,
            ),
        );
        Ok(Self {
            cert,
            checked,
            boundary,
        })
    }

    pub(super) fn split(
        &self,
        source: &mut Source,
        unit: &Unit,
        budget: Budget,
    ) -> Result<Vec<Piece>> {
        let pieces = cut::split(&self.cert, budget, source.costs())?;
        let inputs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
        let glued = cut::glue(&inputs).wrap_err("reassembling cut declaration")?;
        let replay = vlean_refcheck::check(&glued).wrap_err("replaying reassembled declaration")?;
        ensure!(
            replay.exports == self.checked.exports,
            "reassembled declaration changed its triple"
        );
        source.check_exports(&[unit.index], replay.exports.iter().map(core))?;
        Ok(pieces)
    }
}
