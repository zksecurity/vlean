use super::{
    core, Budget, BudgetLimit, MeasuredBoundary, PhaseTimer, Selection, Source, Unit, Work,
};
use crate::cut::{self, Cost, Piece};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use std::time::Duration;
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

pub(super) fn cut_mib(work: Work, limit: u64, budget: Budget) -> u64 {
    let rows = if work.rows == 0 {
        limit
    } else {
        work.rows.min(limit)
    };
    // The archived 6.66M-row recording used 16.53 GiB including its
    // loader. Reserve about 2.85 KiB per live row plus stack and probe
    // scratch. Prover estimates include more than the trace builder needs.
    256 + rows.div_ceil(360)
        + budget
            .memory_mib
            .saturating_sub(1700)
            .min(
                Work::new(rows.min(budget.rows), work.expressions)
                    .mib()
                    .saturating_sub(Work::default().mib()),
            )
            .div_ceil(4)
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
        phase: &mut PhaseTimer,
    ) -> Result<Vec<Piece>> {
        let pieces = cut::split(&self.cert, budget, source.costs(phase))?;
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

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct CutPiece {
    pub(super) certificate: Certificate,
    pub(super) cost: Cost,
}

impl From<Piece> for CutPiece {
    fn from(piece: Piece) -> Self {
        Self {
            certificate: piece.certificate,
            cost: piece.cost,
        }
    }
}

pub(super) fn checked_pieces(
    source: &Source,
    unit: &Unit,
    budget: Budget,
    pieces: Vec<CutPiece>,
) -> Result<Vec<Piece>> {
    ensure!(!pieces.is_empty(), "cut worker returned no pieces");
    cut::check_import_agreement(pieces.iter().map(|p| &p.certificate))?;
    let count = pieces.len();
    let pieces = pieces
        .into_iter()
        .enumerate()
        .map(|(index, CutPiece { certificate, cost })| {
            ensure!(
                cost.rows == certificate.rules.len() as u64
                    && cost.rows <= budget.rows
                    && Budget::padded_mib(cost.padded_cells) <= budget.memory_mib,
                "cut worker returned an invalid piece cost"
            );
            let checked = vlean_refcheck::check(&certificate)?;
            let declarations = checked
                .exports
                .iter()
                .zip(&checked.export_openings)
                .filter(|(_, opening)| {
                    matches!(opening, vlean_refcheck::CheckedOpening::Declaration { .. })
                })
                .map(|(export, _)| core(export));
            if index + 1 == count {
                source.check_exports(&[unit.index], declarations)?;
            } else {
                ensure!(
                    declarations.count() == 0,
                    "premature cut declaration export"
                );
            }
            Ok(Piece {
                certificate,
                checked,
                cost,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(pieces)
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CutTiming {
    /// Index in the export.
    pub unit: usize,
    pub elapsed: Duration,
    pub worker: bool,
    pub used: bool,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct CutQueueStats {
    pub dispatched: usize,
    pub distant_dispatched: usize,
    pub used: usize,
    pub discarded: usize,
    pub discarded_faults: usize,
    pub cancelled: usize,
    pub max_in_flight: usize,
    pub serial_retries: usize,
    pub busy: Duration,
    pub recording: Duration,
    pub usage: super::fork_workers::WorkerUsage,
    pub cuts: Vec<CutTiming>,
}
