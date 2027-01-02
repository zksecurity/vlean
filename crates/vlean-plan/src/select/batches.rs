use super::{
    core, cut_jobs, on_planner_stack, pipeline, units, unresolved_cycles, Budget, BudgetLimit,
    Coverage, Mode, Selection, Source, Unit, Work,
};
use crate::{
    assemble, cut, h, pieces, Arena, Assembly, Entry, Exclusion, Inventory, Manifest, Plan,
    Refusal, Selected, Words,
};
use eyre::{ensure, eyre, Result, WrapErr};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    path::Path,
    time::{Duration, Instant},
};

#[derive(Default, Debug, Serialize)]
pub struct PlanTimings {
    pub export_load: Duration,
    pub output_write: Duration,
    partition: Duration,
    consume: Duration,
    cut: Duration,
    assembly: Duration,
    proposed: usize,
    splits: usize,
    cuts: usize,
    cache_hits: usize,
    attempts: usize,
    /// Singletons recorded again without a row ceiling.
    rerecordings: usize,
    accepted: usize,
    refill_attempts: usize,
    refills: usize,
    worker: RecordingTimings,
    pub certificates: Option<pipeline::CertificateTimings>,
}

impl PlanTimings {
    pub fn report_to_stderr(&self) {
        let event = serde_json::json!({"event": "plan_timing", "planning": self});
        eprintln!("{event}");
    }
}

#[derive(Default, Debug, Serialize)]
struct RecordingTimings {
    record: Duration,
    replay: Duration,
    measure: Duration,
    write: Duration,
    cut: Duration,
    recorded_rows: u64,
    spooled_cuts: usize,
}

fn measure<T>(elapsed: &mut Duration, work: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let value = work();
    *elapsed += start.elapsed();
    value
}

#[derive(Deserialize, Serialize)]
struct ArchivedPiece {
    source: String,
    checked: vlean_refcheck::CheckedBatch,
    cost: cut::Cost,
}

impl From<ArchivedPiece> for pieces::CheckedPiece {
    fn from(piece: ArchivedPiece) -> Self {
        Self {
            certificate: None,
            archive: Some(piece.source),
            checked: piece.checked,
            cost: piece.cost,
        }
    }
}

#[derive(Deserialize, Serialize)]
enum Outcome {
    Recorded {
        imports: Vec<Words>,
        exports: Vec<Words>,
        rows: u64,
        shape: cut::KernelShape,
        #[serde(default)]
        extended_recording: bool,
    },
    Cut {
        imports: Vec<Words>,
        work: Work,
        pieces: Vec<ArchivedPiece>,
    },
    Budget(String),
    Refused(String),
    Retry(String),
    Escalate,
}

struct Reply {
    cached: bool,
    outcome: Outcome,
}

// Estimate reuse per unit. Most of the work in short declarations is
// shared, but keep the release estimate on the portion of a single unit
// exceeding an eighth of the budget. Adding work never lowers the price.
fn proposal_price(work: Work, rows: u64) -> Work {
    let price = |value: u64, shared: u64| {
        value
            .saturating_mul(25)
            .saturating_add(value.saturating_sub(shared).saturating_mul(30))
            .div_ceil(100)
    };
    Work::new(
        price(work.rows, rows / 8),
        price(work.expressions, rows / 16),
    )
}

fn ranges(units: &[Unit], budget: Budget, selection: &Selection) -> Vec<Vec<usize>> {
    // Long ranges of small declarations share much more of the certificate
    // than a few large declarations do. Only discount proposals. Recording,
    // shape checks and bisection still decide what can actually be proved.
    let target = Budget {
        rows: budget.rows.saturating_mul(88) / 100,
        memory_mib: 1700 + budget.memory_mib.saturating_sub(1700).saturating_mul(88) / 100,
    };
    let mut groups = Vec::new();
    let mut group = Vec::new();
    let mut work = Work::default();
    for unit in units {
        let isolated = selection.record_rows.is_some() || selection.isolated.contains(&unit.index);
        let price = proposal_price(unit.work, budget.rows);
        if !group.is_empty() && (isolated || !work.plus(price).fits(target)) {
            groups.push(std::mem::take(&mut group));
            work = Work::default();
        }
        if isolated {
            groups.push(vec![unit.index]);
        } else {
            group.push(unit.index);
            work = work.plus(price);
        }
    }
    if !group.is_empty() {
        groups.push(group);
    }
    groups
}

fn recording_cap(indices: &[usize], budget: Budget, selection: &Selection) -> u64 {
    match (indices, selection.record_rows) {
        ([_], Some(rows)) => rows,
        // With an explicit limit the only multi-unit attempts are optional
        // refills. Bound them too, so packing does not undo the operator's
        // small-host limit. A failed refill leaves the original batches alone.
        (_, Some(rows)) => rows.min(budget.batch_recording_limit(indices.len())),
        _ => budget.batch_recording_limit(indices.len()),
    }
}

#[derive(Clone, Copy, Default)]
struct Attempt {
    extended: bool,
    #[cfg(any(test, debug_assertions))]
    probe_rows: Option<u64>,
}

impl Attempt {
    fn new(extended: bool) -> Self {
        Self {
            extended,
            #[cfg(any(test, debug_assertions))]
            probe_rows: if cfg!(debug_assertions) {
                std::env::var("VLEAN_PLAN_TEST_PROBE_ROWS")
                    .ok()
                    .and_then(|rows| rows.parse::<u64>().ok())
            } else {
                None
            },
        }
    }

    fn needs_extended_repair(self) -> bool {
        // A debug-only forced probe is not part of the durable plan policy.
        #[cfg(any(test, debug_assertions))]
        if self.probe_rows.is_some() {
            return false;
        }
        self.extended
    }

    fn emission_limit(self, cap: u64) -> Option<u64> {
        #[cfg(any(test, debug_assertions))]
        let cap = self.probe_rows.unwrap_or(cap);
        (!self.extended).then_some(cap)
    }
}

fn archive_cut(
    src: &mut Source,
    unit: &Unit,
    prepared: Result<cut_jobs::PreparedCut>,
    budget: Budget,
    run: &Path,
    timings: &mut RecordingTimings,
) -> Result<Outcome> {
    let prepared = match prepared {
        Ok(prepared) => prepared,
        Err(error) if error.is::<BudgetLimit>() => {
            return Ok(Outcome::Refused(format!("certificate: {error:#}")));
        }
        Err(error) => return Err(error),
    };
    let (imports, work) = prepared.boundary.clone();
    // A scratch strategy threshold, not a row limit or a fit decision.
    let spool_rows = 2_000_000;
    #[cfg(debug_assertions)]
    let spool_rows = std::env::var("VLEAN_PLAN_TEST_SPOOL_ROWS")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(spool_rows);
    let scratch = (work.rows >= spool_rows).then_some(run);
    let pieces = measure(&mut timings.cut, || {
        prepared.split(src, unit, budget, scratch)
    });
    let pieces = match pieces {
        Ok(pieces) => pieces,
        Err(error) if error.is::<BudgetLimit>() => {
            return Ok(Outcome::Refused(format!("certificate: {error:#}")));
        }
        Err(error) => return Err(error),
    };
    let pieces = measure(&mut timings.write, || {
        pieces
            .into_iter()
            .map(|piece| {
                Ok(ArchivedPiece {
                    source: pipeline::archive_cut(run, &piece.certificate)?,
                    checked: piece.checked,
                    cost: piece.cost,
                })
            })
            .collect::<Result<Vec<_>>>()
    })?;
    timings.spooled_cuts += usize::from(scratch.is_some());
    Ok(Outcome::Cut {
        imports,
        work,
        pieces,
    })
}

#[allow(clippy::too_many_arguments)]
fn record(
    src: &mut Source,
    indices: &[usize],
    budget: Budget,
    selection: &Selection,
    cache: Option<&pipeline::Candidates>,
    run_dir: Option<&Path>,
    units: &[Unit],
    attempt: Attempt,
    timings: &mut RecordingTimings,
) -> Result<Reply> {
    record_with_replay(
        src,
        indices,
        budget,
        selection,
        cache,
        run_dir,
        units,
        attempt,
        timings,
        |cert| Ok(vlean_refcheck::check(cert)?),
    )
}

#[allow(clippy::too_many_arguments)]
fn record_with_replay(
    src: &mut Source,
    indices: &[usize],
    budget: Budget,
    selection: &Selection,
    cache: Option<&pipeline::Candidates>,
    run_dir: Option<&Path>,
    units: &[Unit],
    attempt: Attempt,
    timings: &mut RecordingTimings,
    replay: impl FnOnce(&vlean_cert::Certificate) -> Result<vlean_refcheck::CheckedBatch>,
) -> Result<Reply> {
    let cap = recording_cap(indices, budget, selection);
    if let Some(cache) = cache {
        if let Some(outcome) = cache.read_recording(indices, cap, budget.rows)? {
            let valid = match &outcome {
                Outcome::Escalate => false,
                Outcome::Cut { pieces, .. } => run_dir.is_some_and(|run| {
                    pieces
                        .iter()
                        .all(|piece| pipeline::check_cut_archive(run, &piece.source).is_ok())
                }),
                _ => true,
            };
            if valid {
                return Ok(Reply {
                    cached: true,
                    outcome,
                });
            }
        }
    }
    let cut_job = match (indices, run_dir) {
        ([i], Some(run)) if cut_jobs::may_split(&units[*i], src) => Some((&units[*i], run)),
        _ => None,
    };
    let mut certificate_key = None;
    let run = || -> Result<Outcome> {
        let emitted = measure(&mut timings.record, || {
            src.emit_recording(
                indices,
                if indices.len() != 1 || selection.record_rows.is_some() {
                    Some(cap)
                } else {
                    attempt.emission_limit(cap)
                },
            )
        });
        let cert = match emitted {
            Ok(cert) => cert,
            Err(error) if error.is::<BudgetLimit>() => {
                if let [i] = indices {
                    if selection.record_rows.is_some() {
                        return Ok(Outcome::Refused(format!(
                            "certificate: whole derivation of {} exceeded the --record-rows limit of {cap} live rule rows",
                            units[*i].entries[0].name
                        )));
                    }
                    return Ok(Outcome::Escalate);
                }
                return Ok(Outcome::Budget(format!("{error:#}")));
            }
            Err(error) if src.registry.is_some() => {
                return Err(error).wrap_err("assembling the recorded graph");
            }
            Err(error) => {
                let mut native = None;
                for &i in indices {
                    native = src.native_refusal(i)?;
                    if native.is_some() {
                        break;
                    }
                }
                let refusal = native
                    .or_else(|| {
                        error
                            .is::<super::UncoveredDeclaration>()
                            .then(|| format!("{error:#}"))
                    })
                    .or_else(|| {
                        error
                            .downcast_ref::<vlean_trace::tc::KernelError>()
                            .filter(|e| e.refusal().uncovered())
                            .map(|_| format!("uncovered: theorem-unfolding: {error:#}"))
                    });
                return match refusal {
                    Some(reason) if indices.len() > 1 => Ok(Outcome::Retry(reason)),
                    Some(reason) => Ok(Outcome::Refused(reason)),
                    None => Err(error)
                        .wrap_err_with(|| format!("recording batch starting at {}", indices[0])),
                };
            }
        };
        timings.recorded_rows += cert.rules.len() as u64;
        if attempt.extended {
            src.recorder.release_scratch();
            cut::trim_heap();
        }
        let checked = match measure(&mut timings.replay, || replay(&cert)) {
            Ok(checked) => checked,
            Err(error) if indices.len() == 1 && src.registry.is_none() => {
                return Ok(Outcome::Refused(format!(
                    "replay-reject: reference-check: {error:#}"
                )));
            }
            Err(error) => {
                return Err(error).wrap_err("reference-check failed for the recorded batch")
            }
        };
        let imports: Vec<_> = checked.imports.iter().map(core).collect();
        let exports: Vec<_> = checked.exports.iter().map(core).collect();
        src.check_exports(indices, exports.iter().copied())?;
        let rows = cert.rules.len() as u64;
        if rows > budget.rows {
            if let Some((unit, run)) = cut_job {
                let prepared = Ok(cut_jobs::PreparedCut::from_checked(cert, checked));
                return archive_cut(src, unit, prepared, budget, run, timings);
            }
            if let [i] = indices {
                if !cut_jobs::may_split(&units[*i], src) {
                    // A unit that cannot be cut is refused whole: measure its K shape so the
                    // refusal states everything it needs, or that no budget can prove it.
                    drop(checked);
                    let shape = measure(&mut timings.measure, || src.costs().shape_owned(cert))?;
                    return Ok(Outcome::Budget(whole_unit_refusal(
                        &units[*i], rows, shape, budget,
                    )));
                }
            }
            return Ok(Outcome::Budget(format!(
                "certificate needs {rows} rows within a {}-row budget",
                budget.rows
            )));
        }
        drop(checked);

        // Write before measuring so the trace builder can take the certificate
        // by value and avoid a full witness clone.
        let key = pipeline::certificate_key(imports.iter().copied(), exports.iter().copied())?;
        measure(&mut timings.write, || {
            if let Some(cache) = cache {
                cache.write_at(&cache.recording(indices, cap), &key, &cert);
            }
        });
        let shape = measure(&mut timings.measure, || src.costs().shape_owned(cert))?;
        if let Err(error) = budget.check_shape(shape) {
            if let Some((unit, run)) = cut_job {
                let staged =
                    cache.map(|cache| cache.recording(indices, cap).join(format!("{key}.bin")));
                let prepared = if let Some(cert) = staged
                    .as_deref()
                    .and_then(|path| pipeline::read_cert(path).ok())
                {
                    cut_jobs::PreparedCut::from_certificate(src, unit, cert)
                } else {
                    cut_jobs::PreparedCut::record(src, unit, attempt.emission_limit(cap))
                };
                return archive_cut(src, unit, prepared, budget, run, timings);
            }
            if let [i] = indices {
                if !cut_jobs::may_split(&units[*i], src) {
                    return Ok(Outcome::Budget(whole_unit_refusal(
                        &units[*i], rows, shape, budget,
                    )));
                }
            }
            return Ok(Outcome::Budget(format!("{error:#}")));
        }
        certificate_key = Some(key);
        Ok(Outcome::Recorded {
            imports,
            exports,
            rows,
            shape,
            extended_recording: attempt.needs_extended_repair(),
        })
    };
    let outcome = run()?;
    if let Some(cache) = cache.filter(|_| !matches!(outcome, Outcome::Escalate)) {
        cache.remember_recording(indices, cap, certificate_key.as_deref(), &outcome);
    }
    Ok(Reply {
        cached: false,
        outcome,
    })
}

struct Recorder<'a> {
    src: Source,
    cache: Option<&'a pipeline::Candidates>,
    run_dir: Option<&'a Path>,
    units: &'a [Unit],
    budget: Budget,
    selection: &'a Selection,
    /// Its threads have room for the deep terms that recording walks.
    pool: rayon::ThreadPool,
}

impl Recorder<'_> {
    /// Record exactly these units. A singleton that reaches the default row
    /// probe is recorded again without a ceiling.
    fn record(&mut self, indices: &[usize], timings: &mut PlanTimings) -> Result<Outcome> {
        let mut reply = self.attempt(indices, false, timings)?;
        if matches!(reply.outcome, Outcome::Escalate) {
            timings.rerecordings += 1;
            eprintln!(
                "{}",
                serde_json::json!({"event": "plan_extension", "unit": indices[0]})
            );
            reply = self.attempt(indices, true, timings)?;
        }
        if reply.cached {
            timings.cache_hits += 1;
        } else {
            timings.attempts += 1;
        }
        Ok(reply.outcome)
    }

    fn attempt(
        &mut self,
        indices: &[usize],
        extended: bool,
        timings: &mut PlanTimings,
    ) -> Result<Reply> {
        let reply = self.pool.install(|| {
            record(
                &mut self.src,
                indices,
                self.budget,
                self.selection,
                self.cache,
                self.run_dir,
                self.units,
                Attempt::new(extended),
                &mut timings.worker,
            )
        });
        // Freed certificates and traces must release their pages between
        // recordings in the shared planning memory scope.
        cut::trim_heap();
        reply
    }

    fn discard(&self, indices: &[usize]) {
        if let Some(cache) = self.cache {
            cache.discard_recording(indices, recording_cap(indices, self.budget, self.selection));
        }
    }
}

enum UnitStatus {
    Covered,
    Skipped,
    Refused(String),
}

struct StrictOutput<'a> {
    assembly: Assembly,
    refinement: pieces::Refinement,
    writer: Option<(&'a Path, pipeline::BatchWriter)>,
}

impl StrictOutput<'_> {
    fn push(&mut self, selected: Selected, cut: Option<Vec<pieces::CheckedPiece>>) -> Result<()> {
        let logical = self.assembly.plan.manifest.batches.len();
        let physical = self.assembly.plan.batches.len();
        let batch = self.assembly.next(selected)?;
        self.refinement
            .push(&mut self.assembly.plan, logical, batch, cut)?;
        if let Some((run, writer)) = &mut self.writer {
            let plan = &mut self.assembly.plan;
            for i in physical..plan.batches.len() {
                let id = writer.push(
                    run,
                    plan.budget,
                    i,
                    &plan.batches[i],
                    &plan.manifest.batches[logical],
                    plan.pieces.get(&i),
                )?;
                eprintln!(
                    "{}",
                    serde_json::json!({"event": "plan_batch", "index": i, "job": id,
                        "rows": plan.batches[i].rows,
                        "estimate_mib": plan.batches[i].estimate_mib,
                        "units": plan.batches[i].units,
                    })
                );
                if let Some(piece) = plan.pieces.get_mut(&i) {
                    piece.certificate.take();
                }
            }
        }
        Ok(())
    }

    fn finish(mut self, excluded: Vec<Refusal>) -> (Plan, Option<pipeline::BatchWriter>) {
        let plan = &mut self.assembly.plan;
        plan.excluded = excluded;
        self.refinement.finish(plan);
        (self.assembly.plan, self.writer.map(|(_, writer)| writer))
    }
}

struct Recorded {
    indices: Vec<usize>,
    imports: Vec<Words>,
    rows: u64,
    shape: cut::KernelShape,
    extended_recording: bool,
}

impl Recorded {
    fn large_stack(rows: u64, padded: u64) -> bool {
        rows >= 550_000 && Budget::padded_mib(padded) >= 18_000
    }

    fn can_refill(&self, next: &Self, budget: Budget) -> bool {
        let rows = self.rows.saturating_add(next.rows);
        let padded = self
            .shape
            .padded_cells
            .saturating_add(next.shape.padded_cells);
        // Interaction slots add up across the merged units; their GKR leaves follow the sum.
        let slots = Budget::interaction_slots(self.shape)
            .saturating_add(Budget::interaction_slots(next.shape));
        let merged = cut::KernelShape {
            padded_cells: padded,
            gkr_leaves: slots.saturating_add(1).next_power_of_two(),
            interaction_slots: slots,
        };
        rows <= budget.rows
            && budget.check_shape(merged).is_ok()
            && self.keeps_stack_class(next, rows, padded)
    }

    fn keeps_stack_class(&self, next: &Self, rows: u64, padded: u64) -> bool {
        // Avoid turning two compact workers into a single large-stack worker.
        // These bands depend on the recorded input, never on the machine.
        !Self::large_stack(rows, padded)
            || Self::large_stack(self.rows, self.shape.padded_cells)
            || Self::large_stack(next.rows, next.shape.padded_cells)
    }
}

struct Consumer<'a> {
    units: &'a [Unit],
    provider_units: HashMap<Words, usize>,
    /// Units put back because a provider is still to come. Only groups that
    /// leave export order can need this.
    postponed: BTreeSet<usize>,
    may_postpone: bool,
    base: HashSet<Words>,
    available: HashSet<Words>,
    selection: &'a Selection,
    mode: Mode,
    statuses: Vec<Option<UnitStatus>>,
    accepted: usize,
    singleton_estimate: u64,
    chosen: Vec<Selected>,
    cuts: BTreeMap<usize, Vec<pieces::CheckedPiece>>,
    strict: Option<StrictOutput<'a>>,
    held: Option<Recorded>,
    unfit: HashSet<Vec<usize>>,
}

impl<'a> Consumer<'a> {
    fn missing(&self, core: &Words) -> String {
        let provider = self.provider_units.get(core).and_then(|&unit| {
            let unit = &self.units[unit];
            let member = unit.cores.iter().position(|c| c == core)?;
            Some(&unit.entries[member].name)
        });
        if let Some(name) = provider {
            format!("dependency: {name}")
        } else {
            format!("dependency: {core:?}")
        }
    }

    /// Whether a later group can still provide `core`.
    fn outstanding(&self, core: &Words) -> bool {
        self.may_postpone
            && self
                .provider_units
                .get(core)
                .is_some_and(|&unit| self.statuses[unit].is_none())
    }

    fn missing_import(&self, imports: &[Words]) -> Result<Option<String>> {
        imports
            .iter()
            .find(|core| !self.available.contains(*core))
            .map(|core| {
                ensure!(
                    self.mode == Mode::Assume || self.provider_units.contains_key(core),
                    "recorded import differs from importer"
                );
                Ok(self.missing(core))
            })
            .transpose()
    }

    fn reject(&mut self, index: usize, reason: String) {
        if self.mode == Mode::Assume {
            self.available.extend(&self.units[index].cores);
        }
        self.statuses[index] = Some(UnitStatus::Refused(reason));
    }

    fn coverage_refusal(&self, unit: &Unit) -> Option<String> {
        unit.reason
            .clone()
            .filter(|reason| !cut_jobs::can_retry(reason))
    }

    fn eligible(&mut self, group: &[usize]) -> Vec<usize> {
        let mut local = HashSet::new();
        group
            .iter()
            .copied()
            .filter(|&index| {
                if self.statuses[index].is_some() {
                    return false;
                }
                let unit = &self.units[index];
                if unit.cores.iter().all(|c| self.base.contains(c)) {
                    self.statuses[index] = Some(UnitStatus::Skipped);
                    return false;
                }
                let outside = self.selection.first.is_some_and(|n| self.accepted >= n)
                    || (!self.selection.names.is_empty()
                        && !unit
                            .entries
                            .iter()
                            .any(|e| self.selection.names.contains(&e.name)));
                let missing = unit
                    .deps
                    .iter()
                    .find(|c| !local.contains(*c) && !self.available.contains(*c));
                let reason = self
                    .coverage_refusal(unit)
                    .or_else(|| {
                        self.selection.failed.get(&index).map(|reason| {
                            format!("reproducible singleton K proof failure: {reason}")
                        })
                    })
                    .or_else(|| outside.then(|| "outside selection".into()))
                    .or_else(|| {
                        missing
                            .filter(|c| self.mode == Mode::Strict && !self.outstanding(c))
                            .map(|c| self.missing(c))
                    });
                if let Some(reason) = reason {
                    self.reject(index, reason);
                    false
                } else if self.mode == Mode::Strict && missing.is_some() {
                    self.postponed.insert(index);
                    false
                } else {
                    local.extend(unit.cores.iter().copied());
                    true
                }
            })
            .collect()
    }

    fn outputs(&self, indices: &[usize]) -> Vec<Words> {
        indices
            .iter()
            .flat_map(|&i| self.units[i].cores.iter().copied())
            .filter(|core| !self.base.contains(core))
            .collect()
    }

    fn accept(
        &mut self,
        indices: Vec<usize>,
        imports: Vec<Words>,
        rows: u64,
        estimate_mib: u64,
        pieces: Option<Vec<pieces::CheckedPiece>>,
    ) -> Result<()> {
        self.commit(&indices);
        self.append(indices, imports, rows, estimate_mib, pieces, None, false)
    }

    fn commit(&mut self, indices: &[usize]) {
        let singleton_rows: u64 = indices.iter().map(|&i| self.units[i].work.rows).sum();
        self.singleton_estimate += singleton_rows;
        for &index in indices {
            self.statuses[index] = Some(UnitStatus::Covered);
            self.available.extend(&self.units[index].cores);
        }
        self.accepted += indices.len();
    }

    #[allow(clippy::too_many_arguments)]
    fn append(
        &mut self,
        indices: Vec<usize>,
        imports: Vec<Words>,
        rows: u64,
        estimate_mib: u64,
        pieces: Option<Vec<pieces::CheckedPiece>>,
        kernel_shape: Option<cut::KernelShape>,
        extended_recording: bool,
    ) -> Result<()> {
        let selected = Selected {
            units: indices
                .iter()
                .map(|&i| self.units[i].entries[0].name.clone())
                .collect(),
            entries: indices
                .iter()
                .flat_map(|&i| self.units[i].entries.iter().zip(&self.units[i].cores))
                .filter(|(_, c)| !self.base.contains(*c))
                .map(|(e, _)| e.clone())
                .collect(),
            indices,
            imports,
            rows,
            estimate_mib,
            kernel_shape,
            extended_recording,
        };
        if let Some(strict) = &mut self.strict {
            strict.push(selected, pieces)?;
        } else {
            if let Some(pieces) = pieces {
                self.cuts.insert(selected.indices[0], pieces);
            }
            self.chosen.push(selected);
        }
        Ok(())
    }

    fn publish_recorded(
        &mut self,
        recorder: &Recorder<'_>,
        batch: Recorded,
        timings: &mut PlanTimings,
    ) -> Result<()> {
        let key =
            pipeline::certificate_key(batch.imports.iter().copied(), self.outputs(&batch.indices))?;
        if let Some(cache) = recorder.cache {
            cache.accept_recording(
                &batch.indices,
                recording_cap(&batch.indices, recorder.budget, recorder.selection),
                &key,
            );
        }
        self.append(
            batch.indices,
            batch.imports,
            batch.rows,
            Budget::padded_mib(batch.shape.padded_cells),
            None,
            Some(batch.shape),
            batch.extended_recording,
        )?;
        timings.accepted += 1;
        Ok(())
    }

    fn flush(&mut self, recorder: &Recorder<'_>, timings: &mut PlanTimings) -> Result<()> {
        if let Some(batch) = self.held.take() {
            self.publish_recorded(recorder, batch, timings)?;
        }
        Ok(())
    }

    fn offer(
        &mut self,
        recorder: &mut Recorder<'_>,
        mut next: Recorded,
        timings: &mut PlanTimings,
    ) -> Result<()> {
        let budget = recorder.budget;
        let may_hold = self.mode == Mode::Strict
            && budget.rows >= 4096
            && timings.accepted != 0
            && self.selection.first.is_none()
            && self.selection.names.is_empty()
            && !next
                .indices
                .iter()
                .any(|i| self.selection.isolated.contains(i));
        let mut committed = false;
        if let Some(held) = self.held.take() {
            let mut combined: Vec<_> = held.indices.iter().chain(&next.indices).copied().collect();
            // Groups chosen by overlap can interleave. Admit in export order.
            combined.sort_unstable();
            if may_hold
                && held.can_refill(&next, budget)
                && recorder
                    .src
                    .registry
                    .as_ref()
                    .is_none_or(|r| r.same_partition(&combined))
                && !self.unfit.contains(&combined)
            {
                timings.refill_attempts += 1;
                let outcome = recorder
                    .record(&combined, timings)
                    .wrap_err_with(|| format!("recording refill starting at {}", combined[0]))?;
                match outcome {
                    Outcome::Recorded {
                        imports,
                        exports,
                        rows,
                        shape,
                        extended_recording: false,
                    } => {
                        let padded = shape.padded_cells;
                        ensure!(
                            exports == self.outputs(&combined),
                            "refill returned wrong exports"
                        );
                        ensure!(rows <= budget.rows, "refill exceeded row budget");
                        let held_exports: HashSet<_> =
                            self.outputs(&held.indices).into_iter().collect();
                        ensure!(
                            !imports.iter().any(|core| held_exports.contains(core)),
                            "refill imports one of its own exports"
                        );
                        if budget.check_shape(shape).is_ok()
                            && held.keeps_stack_class(&next, rows, padded)
                            && self.missing_import(&imports)?.is_none()
                        {
                            if let Some(cache) = recorder.cache {
                                for indices in [&held.indices, &next.indices] {
                                    cache.retire_refill_input(
                                        indices,
                                        recording_cap(indices, budget, recorder.selection),
                                    );
                                }
                            }
                            self.commit(&next.indices);
                            committed = true;
                            next = Recorded {
                                indices: combined.clone(),
                                imports,
                                rows,
                                shape,
                                extended_recording: false,
                            };
                            timings.refills += 1;
                        }
                    }
                    Outcome::Budget(_) | Outcome::Retry(_) | Outcome::Refused(_) => {}
                    Outcome::Cut { .. } | Outcome::Escalate | Outcome::Recorded { .. } => {
                        eyre::bail!("invalid response for a refill of multiple batches")
                    }
                }
                if !committed {
                    recorder.discard(&combined);
                    self.unfit.insert(combined);
                }
            }
            if !committed {
                self.publish_recorded(recorder, held, timings)?;
            }
        }
        if !committed {
            self.commit(&next.indices);
        }
        if may_hold && next.rows <= budget.rows.saturating_mul(65) / 100 {
            self.held = Some(next);
        } else {
            self.publish_recorded(recorder, next, timings)?;
        }
        Ok(())
    }

    /// Record a proposed group and settle each of its units in order. A group
    /// that cannot be proved as a whole is halved.
    fn resolve(
        &mut self,
        recorder: &mut Recorder<'_>,
        group: Vec<usize>,
        timings: &mut PlanTimings,
    ) -> Result<()> {
        let mut pending = vec![group];
        while let Some(group) = pending.pop() {
            let mut group = measure(&mut timings.consume, || self.eligible(&group));
            if group.is_empty() {
                continue;
            }
            if let Some(remaining) = self.selection.first.map(|n| n - self.accepted) {
                if group.len() > remaining {
                    let tail = group.split_off(remaining);
                    pending.extend([tail, group]);
                    continue;
                }
            }
            let outcome = recorder
                .record(&group, timings)
                .wrap_err_with(|| format!("recording batch starting at {}", group[0]))?;
            let mut budget_error = false;
            let mut postpone = false;
            let refusal = match outcome {
                Outcome::Escalate => eyre::bail!("missing recording result"),
                Outcome::Recorded {
                    imports,
                    exports,
                    rows,
                    shape,
                    extended_recording,
                } => {
                    let start = Instant::now();
                    let expected = self.outputs(&group);
                    ensure!(exports == expected, "batch recorder returned wrong exports");
                    ensure!(
                        rows <= recorder.budget.rows,
                        "batch recorder exceeded row budget"
                    );
                    // A recording from before the shape check (or the interaction bound) was
                    // introduced may not meet it: refuse it, or cut it, like a recorder refusal.
                    if let Err(error) = recorder.budget.check_shape(shape) {
                        self.flush(recorder, timings)?;
                        if group.len() > 1 {
                            self.unfit.insert(group.clone());
                        }
                        budget_error = true;
                        match group.as_slice() {
                            [i] if !cut_jobs::may_split(&self.units[*i], &recorder.src) => {
                                whole_unit_refusal(&self.units[*i], rows, shape, recorder.budget)
                            }
                            _ => format!("{error:#}"),
                        }
                    } else if let Some(reason) = self.missing_import(&imports)? {
                        self.flush(recorder, timings)?;
                        recorder.discard(&group);
                        postpone = imports.iter().any(|core| self.outstanding(core));
                        reason
                    } else {
                        timings.consume += start.elapsed();
                        self.offer(
                            recorder,
                            Recorded {
                                indices: group,
                                imports,
                                rows,
                                shape,
                                extended_recording,
                            },
                            timings,
                        )?;
                        continue;
                    }
                }
                Outcome::Cut {
                    imports,
                    work,
                    pieces,
                } => {
                    self.flush(recorder, timings)?;
                    ensure!(group.len() == 1 && !pieces.is_empty(), "invalid cut reply");
                    ensure!(
                        pieces.iter().all(|piece| {
                            piece.cost.rows <= recorder.budget.rows
                                && Budget::padded_mib(piece.cost.padded_cells)
                                    <= recorder.budget.memory_mib
                        }),
                        "cut piece exceeds budget"
                    );
                    let last = &pieces.last().unwrap().checked;
                    let declarations = last
                        .exports
                        .iter()
                        .zip(&last.export_openings)
                        .filter(|(_, occurrence)| {
                            matches!(
                                occurrence,
                                vlean_refcheck::CheckedOpening::Declaration { .. }
                            )
                        })
                        .map(|(export, _)| core(export));
                    ensure!(
                        declarations.eq(self.outputs(&group)),
                        "cut reply changed the unit exports"
                    );
                    if let Some(reason) = self.missing_import(&imports)? {
                        postpone = imports.iter().any(|core| self.outstanding(core));
                        reason
                    } else {
                        self.accept(
                            group,
                            imports,
                            work.rows,
                            work.mib(),
                            Some(pieces.into_iter().map(Into::into).collect()),
                        )?;
                        timings.cuts += 1;
                        continue;
                    }
                }
                Outcome::Budget(reason) => {
                    self.flush(recorder, timings)?;
                    if group.len() > 1 {
                        self.unfit.insert(group.clone());
                    }
                    budget_error = true;
                    reason
                }
                Outcome::Refused(reason) | Outcome::Retry(reason) => {
                    self.flush(recorder, timings)?;
                    if group.len() > 1 {
                        self.unfit.insert(group.clone());
                    }
                    reason
                }
            };
            if group.len() > 1 {
                timings.splits += 1;
                let tail = group.split_off(group.len() / 2);
                pending.extend([tail, group]);
                continue;
            }
            let index = group[0];
            if postpone {
                self.postponed.insert(index);
                continue;
            }
            let unit = &self.units[index];
            let refusal = if budget_error && cut_jobs::may_split(unit, &recorder.src) {
                let start = Instant::now();
                let result = recorder.pool.install(|| {
                    let prepared = cut_jobs::PreparedCut::record(
                        &mut recorder.src,
                        unit,
                        self.selection.record_rows,
                    )?;
                    if let Some(reason) = self.missing_import(&prepared.boundary.0)? {
                        return Err(eyre::Report::from(super::UncoveredDeclaration(reason)));
                    }
                    let boundary = prepared.boundary.clone();
                    let pieces = prepared.split(&mut recorder.src, unit, recorder.budget, None)?;
                    Ok((boundary, pieces))
                });
                timings.cut += start.elapsed();
                match result {
                    Ok(((imports, work), pieces)) => {
                        self.accept(
                            group,
                            imports,
                            work.rows,
                            work.mib(),
                            Some(pieces.into_iter().map(Into::into).collect()),
                        )?;
                        timings.cuts += 1;
                        continue;
                    }
                    Err(error)
                        if error.is::<BudgetLimit>()
                            || error.is::<super::UncoveredDeclaration>() =>
                    {
                        format!("certificate: {error:#}")
                    }
                    Err(error) => {
                        return Err(error).wrap_err_with(|| format!("cut {}", unit.entries[0].name))
                    }
                }
            } else {
                refusal
            };
            self.reject(index, refusal);
        }
        Ok(())
    }
}

/// The refusal of `unit`, which cannot be cut (a nested block is one admission), when its
/// `rows` and K `shape` exceed `budget`: what it needs and the plan options that would admit it,
/// or that no budget can, when its K is over the proof system's interaction bound.
fn whole_unit_refusal(unit: &Unit, rows: u64, shape: cut::KernelShape, budget: Budget) -> String {
    let name = &unit.entries[0].name;
    let slots = Budget::interaction_slots(shape);
    if slots >= Budget::INTERACTION_BOUND {
        return format!(
            "{name} cannot be cut, and its K trace has {slots} LogUp interaction slots, at or \
             above the proof system's bound of {}: no --rows or --memory-mib can prove it",
            Budget::INTERACTION_BOUND
        );
    }
    let mib = Budget::shape_mib(shape);
    format!(
        "{name} cannot be cut: it needs {rows} rule rows and an estimated {mib} MiB of K memory \
         ({} padded cells, {} GKR leaves) within a budget of {} rows / {} MiB; plan with --rows \
         {} --memory-mib {} or more (the options apply to every batch; there is no per-unit \
         override)",
        shape.padded_cells,
        shape.gkr_leaves,
        budget.rows,
        budget.memory_mib,
        rows.max(budget.rows),
        mib.max(budget.memory_mib)
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn plan(
    input: &Path,
    coverage: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    storage: Option<(&Path, &pipeline::Candidates)>,
) -> Result<(Plan, PlanTimings, Option<pipeline::BatchWriter>)> {
    budget.validate()?;
    let cache = storage.map(|(_, cache)| cache);
    let mut timings = PlanTimings::default();
    let mut src = measure(&mut timings.export_load, || {
        on_planner_stack(|| Source::new(input))
    })?;
    let start = Instant::now();
    let units = units(&src, coverage)?;
    let mut base_tree = Arena::default();
    if let Some(base) = base {
        base_tree.read(base)?;
    }
    let base_cores: HashSet<_> = base_tree.entries.keys().map(h::to_u32s).collect();
    drop(base_tree);
    src.set_initial(base_cores.iter().copied());
    let mut inventory = Inventory::default();
    let cycles = unresolved_cycles(&src.meta);
    for (names, reason) in &src.meta.skipped.units {
        let members: Vec<_> = names.iter().map(|n| src.meta.name_string(*n)).collect();
        inventory.excluded.push(Exclusion {
            unit: members[0].clone(),
            members,
            reason: cycles.get(&names[0]).map_or_else(
                || reason.clone(),
                |member| {
                    format!(
                        "cyclic declaration address at {:?}",
                        src.meta.name_string(*member)
                    )
                },
            ),
        });
    }
    let names: HashSet<_> = units
        .iter()
        .flat_map(|u| u.entries.iter().map(|e| &e.name))
        .collect();
    ensure!(
        selection.names.iter().all(|n| names.contains(n)),
        "unknown selected name"
    );
    ensure!(
        selection.first.is_none() || selection.names.is_empty(),
        "select names or first units"
    );
    let mut groups = ranges(&units, budget, selection);
    let mut packed = false;
    let mut partition_size = usize::MAX;
    if let Some(path) = &selection.registry {
        let mut registry = super::packing::open(path, selection.registry_checksum, &src)?;
        partition_size = registry.partition_size();
        if partition_size < units.len() {
            groups = groups
                .iter()
                .flat_map(|group| {
                    group
                        .chunk_by(|a, b| a / partition_size == b / partition_size)
                        .map(<[_]>::to_vec)
                })
                .collect();
        }
        if selection.first.is_none()
            && selection.names.is_empty()
            && selection.record_rows.is_none()
        {
            if let Some(regrouped) = super::packing::groups(
                &mut registry,
                selection,
                &units,
                &base_cores,
                budget,
                &groups,
            )? {
                groups = regrouped;
                packed = true;
            }
        }
        // Keep the checked file open for assembly, even for selections
        // in export order.
        src.registry = Some(registry);
    }
    if let Some((run, _)) = storage {
        if !run.join("binding.json").try_exists()? {
            let pin = selection
                .registry
                .as_deref()
                .zip(src.registry.as_ref().map(|r| r.checksum()));
            crate::workflow::pin_graph(run, pin)?;
        }
    }
    #[cfg(test)]
    if let Some(proposal) = &selection.proposal {
        groups = proposal.clone();
        packed = true;
    }
    timings.partition = start.elapsed();
    timings.proposed = groups.len();
    let prune_rows = selection.prune_rows.unwrap_or(1 << 19);
    let strict = if mode == Mode::Strict {
        let assembly = Assembly::new(budget, base, Vec::new())?;
        let refinement = pieces::Refinement::new(&assembly.plan.manifest, prune_rows)?;
        let writer = storage
            .map(|(run, _)| {
                Ok::<_, eyre::Report>((
                    run,
                    pipeline::BatchWriter::new(run, &assembly.plan.manifest)?,
                ))
            })
            .transpose()?;
        Some(StrictOutput {
            assembly,
            refinement,
            writer,
        })
    } else {
        None
    };
    let provider_units: HashMap<_, _> = units
        .iter()
        .flat_map(|u| u.cores.iter().map(move |core| (*core, u.index)))
        .collect();
    let mut consumer = Consumer {
        units: &units,
        provider_units,
        postponed: BTreeSet::new(),
        may_postpone: packed,
        available: base_cores.clone(),
        base: base_cores,
        selection,
        mode,
        statuses: std::iter::repeat_with(|| None).take(units.len()).collect(),
        accepted: 0,
        singleton_estimate: 0,
        chosen: Vec::new(),
        cuts: BTreeMap::new(),
        strict,
        held: None,
        unfit: HashSet::new(),
    };
    let mut recorder = Recorder {
        src,
        cache,
        run_dir: storage.filter(|_| mode == Mode::Strict).map(|(run, _)| run),
        units: &units,
        budget,
        selection,
        pool: rayon::ThreadPoolBuilder::new()
            .stack_size(super::PLANNER_STACK)
            .build()?,
    };
    let mut progress = crate::timing::Progress::new("batch_recording");
    let mut resolved = 0;
    for group in groups {
        resolved += group.len();
        consumer.resolve(&mut recorder, group, &mut timings)?;
        progress.update(resolved, units.len(), consumer.singleton_estimate);
    }
    if !consumer.postponed.is_empty() {
        // Every other unit is resolved. Export order needs no further delay.
        let units: Vec<_> = std::mem::take(&mut consumer.postponed)
            .into_iter()
            .collect();
        eprintln!(
            "{}",
            serde_json::json!({"event": "plan_postponed", "units": units.len()})
        );
        consumer.may_postpone = false;
        for part in units.chunk_by(|a, b| a / partition_size == b / partition_size) {
            consumer.resolve(&mut recorder, part.to_vec(), &mut timings)?;
        }
    }
    consumer.flush(&recorder, &mut timings)?;
    drop(recorder);
    let start = Instant::now();
    let used: HashSet<_> = consumer
        .chosen
        .iter()
        .flat_map(|b| b.imports.iter().copied())
        .collect();
    let mut assumptions: Vec<(Entry, String)> = Vec::new();
    let mut excluded = Vec::new();
    for (unit, status) in units.iter().zip(consumer.statuses) {
        match status.ok_or_else(|| eyre!("unresolved unit {}", unit.index))? {
            UnitStatus::Covered => inventory.covered.push(unit.entries[0].name.clone()),
            UnitStatus::Skipped => inventory.skipped.push(unit.entries[0].name.clone()),
            UnitStatus::Refused(reason) => {
                inventory.excluded.push(Exclusion {
                    unit: unit.entries[0].name.clone(),
                    members: unit.entries.iter().map(|e| e.name.clone()).collect(),
                    reason: reason.clone(),
                });
                for (entry, core) in unit.entries.iter().zip(&unit.cores) {
                    if consumer.base.contains(core) {
                        continue;
                    }
                    if mode == Mode::Assume && used.contains(core) {
                        assumptions.push((entry.clone(), reason.clone()));
                    } else {
                        excluded.push(Refusal {
                            name: entry.name.clone(),
                            address: Some(entry.address),
                            reason: reason.clone(),
                        });
                    }
                }
            }
        }
    }
    let (mut plan, writer) = if let Some(strict) = consumer.strict {
        strict.finish(excluded)
    } else {
        let logical = assemble(budget, base, assumptions, excluded, consumer.chosen, vec![])?;
        (
            pieces::refine_checked(logical, consumer.cuts, prune_rows)?,
            None,
        )
    };
    plan.inventory = inventory;
    plan.estimated_singleton_rows = consumer.singleton_estimate;
    timings.assembly = start.elapsed();
    Ok((plan, timings, writer))
}

#[cfg(test)]
mod record_tests {
    use super::*;

    #[test]
    fn large_units_get_less_of_a_reuse_discount() {
        let price = |n| proposal_price(Work::new(n, n / 2), 80_000);
        assert_eq!(
            (price(10_000).rows, price(10_000).expressions),
            (2500, 1250)
        );
        assert_eq!(price(20_000).rows, 2500 + 5500);
        assert!(price(80_000).rows > price(10_000).rows * 8);
        assert!(price(u64::MAX).rows > 80_000);
    }

    #[test]
    fn singleton_probe_escalates_and_completed_witness_can_stay_whole() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::new(&export)?;
        let units = units(&source, &Coverage::default())?;
        let budget = Budget {
            rows: 250_000,
            memory_mib: 10_240,
        };
        let selection = Selection::default();
        let probe = Attempt {
            probe_rows: Some(1),
            ..Attempt::default()
        };
        let attempt = |source: &mut Source, selection: &Selection, attempt| {
            record(
                source,
                &[2],
                budget,
                selection,
                None,
                None,
                &units,
                attempt,
                &mut RecordingTimings::default(),
            )
        };
        assert!(matches!(
            attempt(&mut source, &selection, probe)?.outcome,
            Outcome::Escalate
        ));
        let whole = attempt(
            &mut source,
            &selection,
            Attempt {
                extended: true,
                ..probe
            },
        )?;
        let Outcome::Recorded { rows, .. } = whole.outcome else {
            panic!("a live cap must not force a cut");
        };
        let repaired = source.emit_recording(&[2], None)?;
        assert_eq!(rows, repaired.rules.len() as u64);
        let explicit = Selection {
            record_rows: Some(1),
            ..Selection::default()
        };
        assert!(matches!(attempt(&mut source, &explicit, probe)?.outcome,
            Outcome::Refused(reason) if reason.contains("--record-rows limit of 1 live rule rows")
        ));
        Ok(())
    }

    /// Historical K shapes of `Lean.Compiler.LCNF.Alt` and `Lean.Meta.Grind.Arith.Cutsat.EqCnstr`
    /// before the checked shift shortcuts and separate single-variable group. These samples
    /// exercise both sides of the interaction bound, including the legacy plan format.
    const LCNF_ALT: cut::KernelShape = cut::KernelShape {
        padded_cells: 119_906_808,
        gkr_leaves: 1 << 29,
        interaction_slots: 317_523_440,
    };
    const EQ_CNSTR: cut::KernelShape = cut::KernelShape {
        padded_cells: 1_643_206_314,
        gkr_leaves: 1 << 33,
        interaction_slots: 4_605_211_952,
    };

    #[test]
    fn the_interaction_bound_is_refused_before_any_memory_comparison() {
        let budget = |memory_mib| Budget {
            rows: 1 << 24,
            memory_mib,
        };
        // No budget lifts the bound, measured or (before slots were recorded) from the leaves.
        let legacy = cut::KernelShape {
            interaction_slots: 0,
            ..EQ_CNSTR
        };
        for shape in [EQ_CNSTR, legacy] {
            let error = budget(u64::MAX).check_shape(shape).unwrap_err();
            assert!(error.is::<super::super::ProofLimit>(), "{error:#}");
        }
        let error = budget(1).check_shape(EQ_CNSTR).unwrap_err();
        assert!(error.is::<super::super::ProofLimit>(), "{error:#}");
        assert!(
            format!("{error:#}").contains("4605211952 LogUp interaction slots")
                && format!("{error:#}").contains("bound of 2013265921")
        );
        // Below the bound, memory decides: LCNF.Alt's GKR floor is 80,896 MiB.
        let error = budget(65_536).check_shape(LCNF_ALT).unwrap_err();
        assert!(error.is::<BudgetLimit>(), "{error:#}");
        assert!(budget(80_896).check_shape(LCNF_ALT).is_ok());
        let at_bound = cut::KernelShape {
            interaction_slots: Budget::INTERACTION_BOUND,
            ..LCNF_ALT
        };
        assert!(budget(u64::MAX)
            .check_shape(at_bound)
            .unwrap_err()
            .is::<super::super::ProofLimit>());
    }

    #[test]
    fn a_unit_that_cannot_be_cut_is_refused_with_what_it_needs() -> Result<()> {
        let export =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
        let mut source = Source::new(&export)?;
        let units = units(&source, &Coverage::default())?;
        let rose = units
            .iter()
            .position(|u| u.entries[0].name == "Rose")
            .expect("the Rose block");
        assert!(!cut_jobs::may_split(&units[rose], &source));
        let budget = Budget {
            rows: 250_000,
            memory_mib: 65_536,
        };
        let refusal = whole_unit_refusal(&units[rose], 253_306, LCNF_ALT, budget);
        assert_eq!(
            refusal,
            "Rose cannot be cut: it needs 253306 rule rows and an estimated 80896 MiB of K memory \
             (119906808 padded cells, 536870912 GKR leaves) within a budget of 250000 rows / 65536 \
             MiB; plan with --rows 253306 --memory-mib 80896 or more (the options apply to every \
             batch; there is no per-unit override)"
        );
        assert_eq!(
            whole_unit_refusal(&units[rose], 3_151_460, EQ_CNSTR, budget),
            "Rose cannot be cut, and its K trace has 4605211952 LogUp interaction slots, at or \
             above the proof system's bound of 2013265921: no --rows or --memory-mib can prove it"
        );
        // The recorder refuses the whole block (no cut, no retry) when it is over the row
        // budget, with its measured shape.
        let small = Budget {
            rows: 100,
            memory_mib: 10_240,
        };
        let reply = record(
            &mut source,
            &[rose],
            small,
            &Selection::default(),
            None,
            None,
            &units,
            Attempt {
                extended: true,
                ..Attempt::default()
            },
            &mut RecordingTimings::default(),
        )?;
        let Outcome::Budget(reason) = reply.outcome else {
            panic!("an over-budget nested block must be refused");
        };
        assert!(
            reason.starts_with("Rose cannot be cut: it needs ")
                && reason.contains("within a budget of 100 rows / 10240 MiB; plan with --rows "),
            "{reason}"
        );
        Ok(())
    }

    #[test]
    fn extended_recording_uses_semantic_budget_for_cut() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::new(&export)?;
        let units = units(&source, &Coverage::default())?;
        let dir = std::env::temp_dir().join(format!("vlean-extended-cut-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir)?;
        let budget = Budget {
            rows: 12,
            memory_mib: 10_240,
        };
        let selection = Selection::default();
        let attempt = |source: &mut Source, cache: &pipeline::Candidates, attempt| {
            record(
                source,
                &[2],
                budget,
                &selection,
                Some(cache),
                Some(&dir),
                &units,
                attempt,
                &mut RecordingTimings::default(),
            )
        };
        let cache = pipeline::Candidates::new(&dir)?;
        let probe = Attempt {
            probe_rows: Some(1),
            ..Attempt::default()
        };
        assert!(matches!(
            attempt(&mut source, &cache, probe)?.outcome,
            Outcome::Escalate
        ));
        let cap = recording_cap(&[2], budget, &selection);
        assert!(cache
            .read_recording::<Outcome>(&[2], cap, budget.rows)?
            .is_none());
        let reply = attempt(
            &mut source,
            &cache,
            Attempt {
                extended: true,
                ..probe
            },
        )?;
        assert!(matches!(reply.outcome, Outcome::Cut { pieces, .. } if pieces.len() > 1));
        let resumed = attempt(&mut source, &cache, probe)?;
        assert!(resumed.cached && matches!(resumed.outcome, Outcome::Cut { .. }));
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }

    #[test]
    fn emission_failure_for_valid_units_is_fatal() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::new(&export)?;
        let units = units(&source, &Coverage::default())?;
        // A duplicate index is an internal request error on an otherwise
        // valid declaration. The native check must not turn it into a refusal.
        let result = record_with_replay(
            &mut source,
            &[0, 0],
            Budget {
                rows: 250_000,
                memory_mib: 10_240,
            },
            &Selection::default(),
            None,
            None,
            &units,
            Attempt::default(),
            &mut RecordingTimings::default(),
            |_| panic!("a failed emission cannot be replayed"),
        );
        let error = result.err().expect("invalid request must abort planning");
        assert!(format!("{error:#}").contains("duplicate unit index"));
        Ok(())
    }

    #[test]
    fn only_a_singleton_replay_rejection_is_a_refusal() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut source = Source::new(&export)?;
        let units = units(&source, &Coverage::default())?;
        for selected in [&[0, 1][..], &[0][..]] {
            let mut attempts = 0;
            let result = record_with_replay(
                &mut source,
                selected,
                Budget {
                    rows: 250_000,
                    memory_mib: 10_240,
                },
                &Selection::default(),
                None,
                None,
                &units,
                Attempt::default(),
                &mut RecordingTimings::default(),
                |_| {
                    attempts += 1;
                    eyre::bail!("injected replay invariant failure")
                },
            );
            if selected.len() == 1 {
                assert!(matches!(
                    result?.outcome,
                    Outcome::Refused(reason)
                        if reason == "replay-reject: reference-check: injected replay invariant failure"
                ));
            } else {
                let error = result.err().expect("a failed batch must not be bisected");
                assert!(
                    format!("{error:#}").contains("reference-check failed for the recorded batch")
                );
            }
            assert_eq!(attempts, 1);
        }
        Ok(())
    }
}
