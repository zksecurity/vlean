use super::{
    choose_layout, core, cut_jobs, on_planner_stack, pipeline, units, unresolved_cycles,
    AdmissionRowLimit, Budget, BudgetLimit, Coverage, LayoutPolicy, LayoutTier, Mode, Selection,
    Source, Unit, Work, WorkerLimit,
};
use crate::{
    assemble, cut, h, pieces, Arena, Assembly, Entry, Exclusion, Inventory, Manifest, Plan,
    Refusal, Selected, Words,
};
use eyre::{ensure, eyre, Result, WrapErr};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    io,
    path::Path,
    time::{Duration, Instant},
};

use super::fork_workers::{IndexedReply, Job, PoolEvent, ProcessPool, Request, WorkerUsage};

#[derive(Default, Debug, Serialize)]
pub struct PlanTimings {
    pub export_load: Duration,
    export_cpu: WorkerUsage,
    pub output_write: Duration,
    partition: Duration,
    consume: Duration,
    consume_cpu: WorkerUsage,
    wait: Duration,
    memory_wait: Duration,
    lookahead_wait: Duration,
    cut: Duration,
    cut_cpu: WorkerUsage,
    assembly: Duration,
    worker_count: usize,
    proposed: usize,
    splits: usize,
    filtered: usize,
    cuts: usize,
    retries: usize,
    out_of_order: usize,
    cache_hits: usize,
    attempts: usize,
    rerecordings: usize,
    accepted: usize,
    speculative_halves: usize,
    pooled_extensions: usize,
    speculative_extensions: usize,
    outliers: usize,
    ready_batches: usize,
    parked_recordings: usize,
    speculative_groups: usize,
    cycle_splits: usize,
    completions_during_extension: usize,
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

#[derive(Default, Debug, Serialize, Deserialize)]
struct RecordingTimings {
    record: Duration,
    replay: Duration,
    measure: Duration,
    write: Duration,
    record_cpu: WorkerUsage,
    replay_cpu: WorkerUsage,
    measure_cpu: WorkerUsage,
    write_cpu: WorkerUsage,
    cut: Duration,
    cut_cpu: WorkerUsage,
    recorded_rows: u64,
    spooled_cuts: usize,
    peak_rss_mib: u64,
}

impl RecordingTimings {
    fn add(&mut self, other: Self) {
        self.record += other.record;
        self.replay += other.replay;
        self.measure += other.measure;
        self.write += other.write;
        self.record_cpu.add(other.record_cpu);
        self.replay_cpu.add(other.replay_cpu);
        self.measure_cpu.add(other.measure_cpu);
        self.write_cpu.add(other.write_cpu);
        self.cut += other.cut;
        self.cut_cpu.add(other.cut_cpu);
        self.recorded_rows += other.recorded_rows;
        self.spooled_cuts += other.spooled_cuts;
        self.peak_rss_mib = self.peak_rss_mib.max(other.peak_rss_mib);
    }
}

fn measure<T>(elapsed: &mut Duration, cpu: &mut WorkerUsage, work: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let before = WorkerUsage::read();
    let value = work();
    *elapsed += start.elapsed();
    cpu.add(WorkerUsage::read().since(before));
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
    Empty,
    Recorded {
        imports: Vec<Words>,
        exports: Vec<Words>,
        rows: u64,
        shape: cut::KernelShape,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        verifier: Option<Words>,
        #[serde(default)]
        extended_recording: bool,
    },
    Cut {
        imports: Vec<Words>,
        work: Work,
        pieces: Vec<ArchivedPiece>,
    },
    Budget(String),
    Outlier {
        unit: usize,
        rows: u64,
        #[serde(default)]
        soft: bool,
    },
    Refused(String),
    Retry(String),
    Escalate,
    Fatal(String),
}

#[derive(Deserialize, Serialize)]
struct Reply {
    index: usize,
    indices: Vec<usize>,
    cached: bool,
    outcome: Outcome,
    timings: RecordingTimings,
}

impl IndexedReply for Reply {
    fn index(&self) -> usize {
        self.index
    }

    fn retire_worker(&self) -> bool {
        matches!(self.outcome, Outcome::Fatal(_))
    }
}

fn reserve_mib(rows: u64) -> u64 {
    // Judgment cuts still inspect materialized traces.
    256 + rows.saturating_mul(6).div_ceil(1024)
}

fn ordinary_reserve_mib(rows: u64) -> u64 {
    // Measuring a shape no longer allocates the padded trace matrices.
    256 + rows.saturating_mul(4).div_ceil(1024)
}

pub(crate) fn typical_recording_mib(budget: Budget) -> u64 {
    ordinary_reserve_mib(budget.recording_limit().saturating_mul(65) / 100)
}

pub(crate) fn streaming_planner_floor(budget: Budget) -> u64 {
    // Keep room for two ordinary recordings when proofs borrow memory, or
    // for a full range if its size exceeds both typical recordings.
    pipeline::COORDINATOR_MIB
        + ordinary_reserve_mib(budget.recording_limit()).max(2 * typical_recording_mib(budget))
}

fn ordered_singleton_mib(ordinary: u64, budget: Budget, rows: u64, may_cut: bool) -> u64 {
    let recorder = recording_reservation(ordinary, budget, rows, false);
    let ordinary_scope = pipeline::COORDINATOR_MIB + recorder;
    if may_cut && budget.rows >= 250_000 {
        // A wide judgment cut on Init peaks above 11 GiB in one recorder.
        // Leave room for the coordinator and cache.
        ordinary_scope.max(NORMAL_CUT_MIB)
    } else {
        ordinary_scope
    }
}

fn recording_reservation(ordinary: u64, budget: Budget, singleton_rows: u64, can_cut: bool) -> u64 {
    if can_cut || singleton_rows > budget.rows / 2 {
        ordinary.max(reserve_mib(budget.batch_recording_limit(1)).saturating_add(2048))
    } else {
        ordinary
    }
}

fn recording_fits(active: u64, next: u64, available: u64) -> bool {
    active == 0 || active.saturating_add(next) <= available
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

fn large_proposal(unit: &Unit, budget: Budget) -> bool {
    unit.work.rows >= budget.rows.div_ceil(2)
}

fn proposal_budget(budget: Budget) -> Budget {
    // Discount proposals only. Recording and shape checks decide what fits.
    Budget {
        rows: budget.rows.saturating_mul(88) / 100,
        memory_mib: 1700 + budget.memory_mib.saturating_sub(1700).saturating_mul(88) / 100,
    }
}

fn ranges(units: &[Unit], budget: Budget, selection: &Selection) -> Vec<Vec<usize>> {
    let target = proposal_budget(budget);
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

fn recorder_was_killed(status: Option<i32>) -> bool {
    status.is_some_and(|s| libc::WIFSIGNALED(s) && libc::WTERMSIG(s) == libc::SIGKILL)
}

fn confirmed_recorder_oom(
    status: Option<i32>,
    before: Option<(u64, u64)>,
    after: Option<(u64, u64)>,
) -> bool {
    recorder_was_killed(status)
        && before
            .zip(after)
            .is_some_and(|((oom, kills), (now_oom, now_kills))| now_oom > oom && now_kills > kills)
}

fn scope_oom_counters(scope: Option<&Path>) -> Option<(u64, u64)> {
    let dir = scope?;
    Some((
        pipeline::scope_oom_events(dir).ok()?,
        pipeline::scope_oom_kills(dir).ok()?,
    ))
}

const NORMAL_CUT_MIB: u64 = 13_056;
const FIRST_EXTENDED_GRANT_MIB: u64 = NORMAL_CUT_MIB * 3 / 2;

fn extended_grant_mib(current: u64, max: u64) -> u64 {
    // A cut can run for minutes in one recorder. Where a normal cut
    // and a Link fit together, leave one Link's worth of memory free.
    // Keep an existing larger lease, and allow the same growth up to max
    // on confirmed memory pressure, including the 16.53 GiB G8 recorder.
    let room = max.saturating_sub(pipeline::link_mib());
    let initial = if room >= NORMAL_CUT_MIB {
        room.min(FIRST_EXTENDED_GRANT_MIB)
    } else {
        FIRST_EXTENDED_GRANT_MIB
    };
    current.max(initial).min(max)
}

// A probe has already consumed its original queue entry. A direct
// extension still owns the range or pending retry it was drawn from.
#[derive(Clone, Copy)]
enum OrderedSource {
    Probe,
    Pending,
    Range,
}

impl OrderedSource {
    fn consume(self, request: &Request, next: &mut usize, pending: &mut VecDeque<Request>) {
        let index = request.index;
        match self {
            Self::Probe => debug_assert!(request.extended),
            Self::Pending => {
                let retry = pending.pop_front().expect("pending recorder request");
                debug_assert_eq!(retry.index, index);
            }
            Self::Range => {
                debug_assert_eq!(*next, index);
                *next += 1;
            }
        }
    }
}

// Keep at least one slot and its memory for ordinary work. An extended
// recorder can still exceed this estimate. The hard planning scope remains
// in force, with the isolated retry path for a killed recorder.
fn extension_window(
    workers: usize,
    demand: usize,
    ordinary: u64,
    extended: u64,
    ceiling: u64,
) -> (usize, u64) {
    let slots = workers
        .saturating_sub(1)
        .min(demand)
        .min((ceiling.saturating_sub(pipeline::COORDINATOR_MIB + ordinary) / extended) as usize);
    if slots == 0 {
        return (0, 0);
    }
    let target =
        pipeline::COORDINATOR_MIB + extended * slots as u64 + ordinary * (workers - slots) as u64;
    (slots, target.min(ceiling))
}

fn scope_peak_bytes(scope: &Path) -> Option<u64> {
    std::fs::read_to_string(scope.join("memory.peak"))
        .ok()?
        .trim()
        .parse()
        .ok()
}

const EXCLUSIVE_PHASES: [&str; 8] = [
    "emit",
    "replay",
    "shape measurement",
    "judgment cut",
    "piece glue",
    "glued witness replay",
    "piece archive",
    "piece scratch reload",
];

fn scope_limit_mib(scope: &Path) -> Option<u64> {
    let bytes = std::fs::read_to_string(scope.join("memory.max")).ok()?;
    Some(bytes.trim().parse::<u64>().ok()? >> 20)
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

fn recording_layout(
    units: usize,
    rows: u64,
    shape: cut::KernelShape,
    ceiling: Budget,
    policy: Option<LayoutPolicy>,
    machine_mib: Option<u64>,
) -> Result<LayoutTier> {
    let tier = choose_layout(units, false, rows, shape, ceiling, policy)?;
    if tier != LayoutTier::Ordinary {
        let grant = pipeline::kernel_mib(
            rows,
            Budget::padded_mib(shape.padded_cells),
            shape.gkr_leaves,
        )
        .min(tier.budget(ceiling, policy).memory_mib);
        if let Some(machine) = machine_mib.filter(|&machine| grant > machine) {
            return Err(BudgetLimit(format!(
                "whole K needs a {grant} MiB grant within the machine's {machine} MiB worker capacity"
            ))
            .into());
        }
    }
    Ok(tier)
}

fn error_is_not_found(error: &eyre::Report) -> bool {
    error.chain().any(|cause| {
        cause
            .downcast_ref::<io::Error>()
            .is_some_and(|error| error.kind() == io::ErrorKind::NotFound)
    })
}

#[derive(Clone, Copy, Default)]
struct Attempt<'a> {
    whole_only: bool,
    extended: bool,
    machine_mib: Option<u64>,
    isolate_outliers: bool,
    progress: Option<&'a super::fork_workers::Progress>,
    #[cfg(any(test, debug_assertions))]
    probe_rows: Option<u64>,
    #[cfg(any(test, debug_assertions))]
    soft_rows: Option<u64>,
}

impl<'a> Attempt<'a> {
    fn new(extended: bool, progress: Option<&'a super::fork_workers::Progress>) -> Self {
        Self {
            extended,
            machine_mib: None,
            whole_only: false,
            isolate_outliers: false,
            progress,
            #[cfg(any(test, debug_assertions))]
            probe_rows: if cfg!(debug_assertions) {
                std::env::var("VLEAN_PLAN_TEST_PROBE_ROWS")
                    .ok()
                    .and_then(|rows| rows.parse::<u64>().ok())
            } else {
                None
            },
            #[cfg(any(test, debug_assertions))]
            soft_rows: if cfg!(debug_assertions) {
                std::env::var("VLEAN_PLAN_TEST_SOFT_ROWS")
                    .ok()
                    .and_then(|rows| rows.parse::<u64>().ok())
            } else {
                None
            },
        }
    }

    fn phase(self, phase: usize) {
        use std::sync::atomic::Ordering::Relaxed;
        if let Some(progress) = self.progress {
            if self.extended {
                let prior = progress.phase.load(Relaxed);
                let peak = pipeline::scope_directory()
                    .ok()
                    .and_then(|scope| scope_peak_bytes(&scope));
                if let Some(peak) = peak {
                    progress.scope_peaks[prior].fetch_max(peak, Relaxed);
                }
            }
            progress.phase.store(phase, Relaxed);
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

    fn admission_row_limit(self, cap: u64, units: usize, selection: &Selection) -> Option<u64> {
        if !self.isolate_outliers || self.extended || units < 2 || selection.record_rows.is_some() {
            return None;
        }
        // Match the dense-unit threshold used for proposals and hard
        // stops. An equal share would interrupt otherwise packable lemmas
        // more often just because they share a batch with many small units.
        let rows = cap.div_ceil(2).max(65_536);
        #[cfg(any(test, debug_assertions))]
        let rows = self.soft_rows.unwrap_or(rows);
        (rows < cap).then_some(rows)
    }
}

fn archive_cut(
    src: &mut Source,
    unit: &Unit,
    prepared: Result<cut_jobs::PreparedCut>,
    budget: Budget,
    run: &Path,
    timings: &mut RecordingTimings,
    attempt: Attempt<'_>,
) -> Result<Outcome> {
    // A speculative singleton has space for one checked witness. Cutting
    // can create many archives, so wait for the required recording path.
    if attempt.whole_only {
        return Ok(Outcome::Escalate);
    }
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
    let phase = |phase| {
        attempt.phase(match phase {
            cut_jobs::CutPhase::Search => 3,
            cut_jobs::CutPhase::Glue => 4,
            cut_jobs::CutPhase::Replay => 5,
            cut_jobs::CutPhase::Reload => 7,
        });
    };
    let pieces = measure(&mut timings.cut, &mut timings.cut_cpu, || {
        // A large cut can sit on the ordered critical path. Give its trace
        // measurements a wider Rayon pool while the other recorders continue.
        if prepared.boundary.1.rows >= 250_000 {
            let cores = std::thread::available_parallelism().map_or(1, usize::from);
            rayon::ThreadPoolBuilder::new()
                .num_threads(cores.min(6))
                .stack_size(super::PLANNER_STACK)
                .build_scoped(
                    |thread| thread.run(),
                    |pool| pool.install(|| prepared.split(src, unit, budget, scratch, phase)),
                )?
        } else {
            prepared.split(src, unit, budget, scratch, phase)
        }
    });
    let pieces = match pieces {
        Ok(pieces) => pieces,
        Err(error) if error.is::<BudgetLimit>() => {
            return Ok(Outcome::Refused(format!("certificate: {error:#}")));
        }
        Err(error) => return Err(error),
    };
    attempt.phase(6);
    let pieces = measure(&mut timings.write, &mut timings.write_cpu, || {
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
    index: usize,
    indices: &[usize],
    budget: Budget,
    selection: &Selection,
    cache: Option<&pipeline::Candidates>,
    run_dir: Option<&Path>,
    units: &[Unit],
    attempt: Attempt<'_>,
) -> Result<Reply> {
    record_with_replay(
        src,
        index,
        indices,
        budget,
        selection,
        cache,
        run_dir,
        units,
        attempt,
        |cert| Ok(vlean_refcheck::check(cert)?),
    )
}

#[allow(clippy::too_many_arguments)]
fn record_with_replay(
    src: &mut Source,
    index: usize,
    indices: &[usize],
    ceiling: Budget,
    selection: &Selection,
    cache: Option<&pipeline::Candidates>,
    run_dir: Option<&Path>,
    units: &[Unit],
    attempt: Attempt<'_>,
    replay: impl FnOnce(&vlean_cert::Certificate) -> Result<vlean_refcheck::CheckedBatch>,
) -> Result<Reply> {
    if indices.is_empty() {
        return Ok(Reply {
            index,
            indices: Vec::new(),
            cached: true,
            outcome: Outcome::Empty,
            timings: RecordingTimings::default(),
        });
    }
    let budget = LayoutPolicy::ordinary(selection.layout, ceiling);
    let cap = recording_cap(indices, budget, selection);
    let cut_job = match (indices, run_dir) {
        ([i], Some(run)) if cut_jobs::may_split(&units[*i], src) => Some((&units[*i], run)),
        _ => None,
    };
    let decide = |rows, shape| {
        recording_layout(
            indices.len(),
            rows,
            shape,
            ceiling,
            selection.layout,
            attempt.machine_mib,
        )
    };
    let mut timings = RecordingTimings::default();
    if let Some(cache) = cache {
        if let Some(mut outcome) = cache.read_recording(indices, cap, ceiling.rows)? {
            let valid = match &outcome {
                Outcome::Escalate => false,
                Outcome::Outlier { unit, rows, soft } => {
                    !soft
                        && selection.record_rows.is_none()
                        && indices.len() > 1
                        && indices.contains(unit)
                        && *rows > 0
                        && *rows >= cap.div_ceil(2)
                        && *rows <= cap
                }
                Outcome::Cut { pieces, .. } => run_dir.is_some_and(|run| {
                    pieces
                        .iter()
                        .all(|piece| pipeline::check_cut_archive(run, &piece.source).is_ok())
                }),
                Outcome::Recorded {
                    imports,
                    exports,
                    rows,
                    shape,
                    ..
                } if selection.layout.is_some() && decide(*rows, *shape).is_err() => {
                    if attempt.whole_only && cut_job.is_some() {
                        // Keep the checkpoint for the required cut attempt.
                        return Ok(Reply {
                            index,
                            indices: indices.to_vec(),
                            cached: true,
                            outcome,
                            timings,
                        });
                    }
                    if let Some((unit, run)) = cut_job {
                        let key = pipeline::certificate_key(
                            imports.iter().copied(),
                            exports.iter().copied(),
                        )?;
                        match cache.reopen_recording(indices, cap, &key, ceiling.rows) {
                            Ok(cert) => {
                                let prepared =
                                    cut_jobs::PreparedCut::from_certificate(src, unit, cert)?;
                                outcome = archive_cut(
                                    src,
                                    unit,
                                    Ok(prepared),
                                    budget,
                                    run,
                                    &mut timings,
                                    attempt,
                                )?;
                                cache.remember_recording(indices, cap, None, &outcome);
                                true
                            }
                            // A refill may retire the witness while keeping its measurement.
                            Err(error) if error_is_not_found(&error) => false,
                            Err(error) => {
                                return Err(error).wrap_err("reopen checked recording for cutting")
                            }
                        }
                    } else {
                        outcome =
                            Outcome::Budget(format!("{:#}", decide(*rows, *shape).unwrap_err()));
                        true
                    }
                }
                _ => true,
            };
            if valid {
                return Ok(Reply {
                    index,
                    indices: indices.to_vec(),
                    cached: true,
                    outcome,
                    timings,
                });
            }
        }
    }
    let mut certificate_key = None;
    let run = || -> Result<Outcome> {
        let mut unit_usage = None;
        let emitted = measure(&mut timings.record, &mut timings.record_cpu, || {
            src.emit_recording_with_usage(
                indices,
                if indices.len() != 1 || selection.record_rows.is_some() {
                    Some(cap)
                } else {
                    attempt.emission_limit(cap)
                },
                attempt.admission_row_limit(cap, indices.len(), selection),
                attempt.progress.map(|progress| &progress.rows),
                &mut unit_usage,
            )
        });
        let cert = match emitted {
            Ok(cert) => cert,
            Err(error) if error.is::<AdmissionRowLimit>() => {
                let &AdmissionRowLimit { unit, rows } = error.downcast_ref().unwrap();
                return Ok(Outcome::Outlier {
                    unit,
                    rows,
                    soft: true,
                });
            }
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
                if let Some((unit, rows)) = unit_usage.filter(|&(_, rows)| {
                    selection.record_rows.is_none() && rows > 0 && rows >= cap.div_ceil(2)
                }) {
                    return Ok(Outcome::Outlier {
                        unit,
                        rows,
                        soft: false,
                    });
                }
                return Ok(Outcome::Budget(format!("{error:#}")));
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
        #[cfg(debug_assertions)]
        if attempt.progress.is_some()
            && std::env::var_os("VLEAN_PLAN_TEST_KILL_AFTER_EMIT").is_some()
        {
            unsafe { libc::raise(libc::SIGKILL) };
        }
        timings.recorded_rows += cert.rules.len() as u64;
        if attempt.extended {
            src.env.store.release_empty_scratch_indices();
            cut::trim_heap();
        }
        attempt.phase(1);
        let checked = match measure(&mut timings.replay, &mut timings.replay_cpu, || {
            replay(&cert)
        }) {
            Ok(checked) => checked,
            Err(error) if indices.len() == 1 => {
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
        let row_ceiling = if indices.len() == 1 { ceiling } else { budget };
        if rows > row_ceiling.rows {
            if let Some((unit, run)) = cut_job {
                let prepared = Ok(cut_jobs::PreparedCut::from_checked(cert, checked));
                return archive_cut(src, unit, prepared, budget, run, &mut timings, attempt);
            }
            if let [i] = indices {
                if !cut_jobs::may_split(&units[*i], src) {
                    // A unit that cannot be cut is refused whole: measure its K shape so the
                    // refusal states everything it needs, or that no budget can prove it.
                    drop(checked);
                    let shape = measure(&mut timings.measure, &mut timings.measure_cpu, || {
                        src.costs().shape_owned(cert)
                    })?;
                    return Ok(Outcome::Budget(whole_unit_refusal(
                        &units[*i],
                        rows,
                        shape,
                        row_ceiling,
                    )));
                }
            }
            return Ok(Outcome::Budget(format!(
                "certificate needs {rows} rows within a {}-row budget",
                row_ceiling.rows
            )));
        }
        // Write before measuring so the trace builder can take the certificate
        // by value and avoid a full witness clone.
        let key = pipeline::certificate_key(imports.iter().copied(), exports.iter().copied())?;
        let staged = if let Some(cache) =
            cache.filter(|cache| selection.layout.is_some() || cache.writes_enabled())
        {
            let dir = cache.recording(indices, cap);
            match measure(&mut timings.write, &mut timings.write_cpu, || {
                cache.write_at(&dir, &key, &cert)
            }) {
                Ok(staged) => Some((cache, dir, staged)),
                Err(error)
                    if matches!(
                        error.downcast_ref::<vlean_cert::Error>(),
                        Some(vlean_cert::Error::TooLarge { .. })
                    ) =>
                {
                    if let Some((unit, run)) = cut_job {
                        let prepared = cut_jobs::PreparedCut::from_checked(cert, checked);
                        return archive_cut(
                            src,
                            unit,
                            Ok(prepared),
                            budget,
                            run,
                            &mut timings,
                            attempt,
                        );
                    }
                    return Ok(if indices.len() == 1 {
                        Outcome::Refused(format!(
                            "certificate for {} cannot be staged: {error:#}",
                            units[indices[0]].entries[0].name
                        ))
                    } else {
                        Outcome::Budget(format!("certificate cannot be staged: {error:#}"))
                    });
                }
                Err(error) if selection.layout.is_none() => {
                    cache.note_failure(Err(error).wrap_err("stage checked recording"));
                    None
                }
                Err(error) => return Err(error).wrap_err("stage checked recording"),
            }
        } else {
            None
        };
        attempt.phase(2);
        let shape = measure(&mut timings.measure, &mut timings.measure_cpu, || {
            src.costs().shape_owned(cert)
        })?;
        // Preserve a staged recording that needs a cut. The gated retry
        // reopens it through the checked checkpoint path above.
        let defer_cut = attempt.whole_only && cut_job.is_some() && staged.is_some();
        if let (false, Err(error)) = (defer_cut, decide(rows, shape)) {
            if let Some((unit, run)) = cut_job {
                let prepared = if let Some((cache, dir, staged)) = staged {
                    let cert = cache
                        .reopen(&dir, &staged)
                        .wrap_err("reopen checked recording for cutting")?;
                    Ok(cut_jobs::PreparedCut::from_checked(cert, checked))
                } else {
                    // Legacy runs can continue without a writable certificate cache.
                    cut_jobs::PreparedCut::record(src, unit, attempt.emission_limit(cap))
                };
                return archive_cut(src, unit, prepared, budget, run, &mut timings, attempt);
            }
            if let [i] = indices {
                if !cut_jobs::may_split(&units[*i], src) && ceiling.check_shape(shape).is_err() {
                    return Ok(Outcome::Budget(whole_unit_refusal(
                        &units[*i], rows, shape, ceiling,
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
            verifier: Some(src.costs().verifier_pin()),
            extended_recording: attempt.needs_extended_repair(),
        })
    };
    let outcome = run()?;
    if let Some(cache) = cache.filter(|_| {
        !matches!(
            outcome,
            Outcome::Escalate | Outcome::Outlier { soft: true, .. }
        )
    }) {
        cache.remember_recording(indices, cap, certificate_key.as_deref(), &outcome);
    }
    timings.peak_rss_mib = super::fork_workers::peak_rss_mib();
    Ok(Reply {
        index,
        indices: indices.to_vec(),
        cached: false,
        outcome,
        timings,
    })
}

mod dependency_ready;
mod discovery;
#[cfg(test)]
mod outlier_tests;

// A reply can arrive while all speculative slots are in use. Keep the
// parent in the normal reply buffer and index it by its first unit, so
// newly available slots go to the earliest unresolved ranges. The index
// stores just the first unit and job ID for each deferred parent.
#[derive(Default)]
struct SplitQueue {
    deferred: BTreeSet<(usize, usize)>,
    scheduled: BTreeMap<Vec<usize>, usize>,
}

impl SplitQueue {
    fn offer(&mut self, reply: &Reply) {
        if matches!(reply.outcome, Outcome::Budget(_) | Outcome::Outlier { .. })
            && reply.indices.len() >= 2
        {
            self.deferred.insert((reply.indices[0], reply.index));
        }
    }

    fn replenish(
        &mut self,
        buffered: &BTreeMap<usize, Reply>,
        pending: &mut VecDeque<Request>,
        next_retry: &mut usize,
        lookahead: usize,
        through: usize,
    ) -> usize {
        let before = pending.len();
        while self.scheduled.len() + 2 <= lookahead {
            let Some(&(first, job)) = self.deferred.first() else {
                break;
            };
            // Completed children of later ranges occupy slots until ordered
            // consumption reaches them. Keep half the window for recursively
            // splitting the range that is currently blocking publication.
            if first > through && self.scheduled.len() + 2 > (lookahead / 2).max(2) {
                break;
            }
            self.deferred.pop_first();
            // The ordered consumer may have taken this parent in the
            // meantime. It schedules its own children in that case.
            let Some(reply) = buffered.get(&job) else {
                continue;
            };
            let (left, right) = reply.indices.split_at(reply.indices.len() / 2);
            for half in [left, right] {
                if half.is_empty() || self.scheduled.contains_key(half) {
                    continue;
                }
                let index = *next_retry;
                *next_retry += 1;
                self.scheduled.insert(half.to_vec(), index);
                pending.push_back(Request::new(index, half.to_vec()));
            }
        }
        pending.len() - before
    }

    // Draining a failed pool loses both queued work and any active request
    // that did not return a reply. Reuse its original index so schedule()
    // can still claim the speculative result when the consumer catches up.
    fn restore(&self, buffered: &BTreeMap<usize, Reply>, pending: &mut VecDeque<Request>) {
        for (units, &index) in &self.scheduled {
            if !buffered.contains_key(&index) {
                pending.push_back(Request::new(index, units.clone()));
            }
        }
    }
}

struct Recorder<'a> {
    src: Source,
    cache: Option<&'a pipeline::Candidates>,
    run_dir: Option<&'a Path>,
    units: &'a [Unit],
    budget: Budget,
    ceiling: Budget,
    machine_mib: Option<u64>,
    selection: &'a Selection,
    groups: &'a [Vec<usize>],
    pool: Option<ProcessPool<Reply>>,
    count: usize,
    require_fork: bool,
    available_mib: u64,
    memory: Option<pipeline::RecorderMemory>,
    active_width: usize,
    ordinary_mib: u64,
    buffered: BTreeMap<usize, Reply>,
    next: usize,
    next_retry: usize,
    pending: VecDeque<Request>,
    reserve_hint: BTreeMap<usize, u64>,
    splits: SplitQueue,
    resolved_through: Option<usize>,
    replay: usize,
}

impl Recorder<'_> {
    fn layout(&self, units: &[usize], rows: u64, shape: cut::KernelShape) -> Result<LayoutTier> {
        recording_layout(
            units.len(),
            rows,
            shape,
            self.ceiling,
            self.selection.layout,
            self.machine_mib,
        )
    }

    fn refresh_memory(&mut self, reserved_mib: u64) -> Result<bool> {
        let Some(memory) = &mut self.memory else {
            return Ok(true);
        };
        memory.update(reserved_mib)?;
        self.available_mib = memory.lease.mib.saturating_sub(pipeline::COORDINATOR_MIB);
        Ok(memory.lease.state != pipeline::LeaseState::Shrinking)
    }

    fn start(&mut self, count: usize, label: &'static str) -> Result<()> {
        self.start_attempt(count, label, Attempt::new(false, None))?;
        debug_assert!(self.pending.is_empty());
        self.splits.restore(&self.buffered, &mut self.pending);
        Ok(())
    }

    fn start_attempt(
        &mut self,
        count: usize,
        label: &'static str,
        attempt: Attempt<'_>,
    ) -> Result<()> {
        let ceiling = self.ceiling;
        let machine_mib = self.machine_mib;
        let selection = self.selection;
        let cache = self.cache;
        let src = &mut self.src;
        let run = self.run_dir;
        let units = self.units;
        let threads = std::env::var("RAYON_NUM_THREADS")
            .ok()
            .and_then(|value| value.parse::<std::num::NonZeroUsize>().ok())
            .map(usize::from)
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from));
        let threads = (threads / count).clamp(1, 2);
        self.pool = Some(ProcessPool::start(label, count, threads, move |request| {
            let attempt = Attempt {
                extended: attempt.extended || request.extended,
                machine_mib,
                isolate_outliers: request.isolate_outliers,
                whole_only: request.whole_only,
                ..attempt
            };
            let reply = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                record(
                    src,
                    request.index,
                    &request.units,
                    ceiling,
                    selection,
                    cache,
                    run,
                    units,
                    attempt,
                )
            }))
            .unwrap_or_else(|panic| {
                let reason = panic
                    .downcast_ref::<String>()
                    .map(String::as_str)
                    .or_else(|| panic.downcast_ref::<&str>().copied())
                    .unwrap_or("no panic message");
                Err(eyre!("recorder panicked: {reason}"))
            })
            .unwrap_or_else(|error| Reply {
                index: request.index,
                indices: request.units,
                cached: false,
                outcome: Outcome::Fatal(format!("{error:#}")),
                timings: RecordingTimings::default(),
            });
            Ok(reply)
        })?);
        Ok(())
    }

    fn get(
        &mut self,
        index: usize,
        consumer: &mut Consumer<'_>,
        timings: &mut PlanTimings,
    ) -> Result<Reply> {
        if self.pool.is_none() && self.count > 0 {
            self.next = index;
            if super::fork_workers::wait_for_coordinator_threads() {
                self.start(self.count, "batch")
                    .wrap_err("restart isolated recorders")?;
            }
        }
        let units = consumer.speculate(&self.groups[index]);
        self.wait_for(index, units, index, consumer, timings)
    }

    fn schedule(&mut self, units: Vec<usize>) -> usize {
        if let Some(index) = self.splits.scheduled.remove(&units) {
            return index;
        }
        let index = self.next_retry;
        self.next_retry += 1;
        if self.pool.is_some() {
            self.pending.push_back(Request::new(index, units));
        }
        index
    }

    fn discard_result(&self, reply: &Reply) {
        if let Some(cache) = self.cache {
            let cap = recording_cap(&reply.indices, self.budget, self.selection);
            cache.discard_recording(&reply.indices, cap);
        }
    }

    fn retired(&self, reply: &Reply) -> bool {
        self.resolved_through
            .is_some_and(|through| reply.indices.last().is_some_and(|&last| last <= through))
    }

    fn finish_group(&mut self, through: usize) {
        self.resolved_through = Some(through);
        let mut unused = HashSet::new();
        while self
            .splits
            .deferred
            .first()
            .is_some_and(|&(first, _)| first <= through)
        {
            self.splits.deferred.pop_first();
        }
        self.splits.scheduled.retain(|units, index| {
            if units.last().is_some_and(|&last| last <= through) {
                unused.insert(*index);
                false
            } else {
                true
            }
        });
        self.pending
            .retain(|request| !unused.contains(&request.index));
        for index in unused {
            if let Some(reply) = self.buffered.remove(&index) {
                self.discard_result(&reply);
            }
        }
    }

    fn wait_for(
        &mut self,
        index: usize,
        units: Vec<usize>,
        group: usize,
        consumer: &mut Consumer<'_>,
        timings: &mut PlanTimings,
    ) -> Result<Reply> {
        let result = (|| {
            if !self.buffered.contains_key(&index) {
                self.reserve_ordered_singleton(&units)?;
            }
            let reply = self.wait_for_recording(index, units.clone(), group, consumer, timings)?;
            if !matches!(reply.outcome, Outcome::Escalate)
                || units.is_empty()
                || reply.indices != units
            {
                return Ok(reply);
            }
            self.drain();
            self.pending.clear();
            timings.worker.add(reply.timings);
            timings.rerecordings += 1;
            if self.require_fork {
                self.exclusive_attempt(index, units, true, false, timings)
            } else {
                self.local_attempt(index, &units, true)
            }
        })();
        if let Some(memory) = &mut self.memory {
            memory.release();
        }
        result
    }

    fn reserve_ordered_singleton(&mut self, units: &[usize]) -> Result<()> {
        let [unit] = units else {
            return Ok(());
        };
        let work = self.units[*unit].work.rows;
        // A small singleton may be a trivial admission. Reserve the cut
        // working set ahead of time only when the ordered request is large;
        // the exclusive retry can still grow for an unexpectedly dense one.
        if work <= self.budget.rows / 2 {
            return Ok(());
        }
        let may_cut = cut_jobs::may_split(&self.units[*unit], &self.src);
        if let Some(memory) = &mut self.memory {
            let reserved_mib = self.pool.as_ref().map_or(0, |pool| {
                pool.workers
                    .iter()
                    .filter_map(|worker| worker.job.as_ref())
                    .map(|job| job.reserved_mib)
                    .sum()
            });
            let mib = ordered_singleton_mib(self.ordinary_mib, self.budget, work, may_cut)
                .min(memory.max_mib)
                .min(self.budget.memory_mib);
            memory.wait_for_grant(mib, reserved_mib)?;
        }
        Ok(())
    }

    // Buffered probes double as a bounded retry queue. Removing one only at
    // dispatch preserves the exclusive fallback if the lease cannot grow.
    // A restarted pool may still have old replies ahead of its cursor. Wait
    // for the cursor to skip them before reusing their indices.
    fn extension_probes(
        &self,
        index: usize,
        units: &[usize],
        consumer: &Consumer<'_>,
    ) -> Vec<usize> {
        let mut probes = Vec::new();
        if self.count > 1 && self.run_dir.is_some() {
            for (&job, probe) in &self.buffered {
                if !matches!(probe.outcome, Outcome::Escalate)
                    || probe.indices.len() != 1
                    || (job >= self.next && job < self.groups.len())
                {
                    continue;
                }
                if job == index {
                    if probe.indices != units {
                        continue;
                    }
                } else if self.selection.first.is_some()
                    || consumer.speculate(&probe.indices).is_empty()
                {
                    continue;
                }
                probes.push(job);
            }
            // Pop the ordered retry first, then the earliest export unit.
            probes.sort_unstable_by_key(|&job| {
                std::cmp::Reverse((job != index, self.buffered[&job].indices[0]))
            });
        }
        probes
    }

    fn wait_for_recording(
        &mut self,
        index: usize,
        units: Vec<usize>,
        group: usize,
        consumer: &mut Consumer<'_>,
        timings: &mut PlanTimings,
    ) -> Result<Reply> {
        if self.pool.is_none()
            && self.count > 0
            && index >= self.groups.len()
            && !self.buffered.contains_key(&index)
            && super::fork_workers::wait_for_coordinator_threads()
        {
            self.next = group + 1;
            self.start(self.count, "batch")
                .wrap_err("restart isolated recorders")?;
        }
        let Some(pool) = &mut self.pool else {
            return match self.buffered.remove(&index) {
                Some(reply) => Ok(reply),
                None if self.require_fork => {
                    self.exclusive_attempt(index, units, false, false, timings)
                }
                None => self.local(index, &units),
            };
        };
        let scope = self
            .memory
            .as_ref()
            .and_then(|_| pipeline::scope_directory().ok());
        let before = scope_oom_counters(scope.as_deref());
        let mut fault_status = None;
        // A pool can be lost with several unresolved siblings. Recover any
        // required retry whose request was discarded or interrupted, including
        // when an earlier sibling has already restarted the pool.
        if index >= self.groups.len() && !self.buffered.contains_key(&index) {
            if let Some(position) = self
                .pending
                .iter()
                .position(|request| request.index == index)
            {
                let request = self.pending.remove(position).unwrap();
                self.pending.push_front(request);
            } else if !pool
                .workers
                .iter()
                .filter_map(|worker| worker.job.as_ref())
                .any(|job| job.index == index)
            {
                self.pending.push_front(Request::new(index, units.clone()));
            }
        }
        let workers = pool.workers.len();
        // A slow early admission can leave the other recorders with a full
        // buffer. Admit more lookahead when there is room for the files.
        // Charge three times a 256-byte per row certificate to retain room
        // for the active plan and in-progress writes.
        let lookahead = self
            .run_dir
            .and_then(super::fork_workers::storage_headroom)
            .map(|bytes| {
                let per_job = self.budget.recording_limit().saturating_mul(768).max(1);
                ((bytes / per_job) as usize).clamp(workers, workers * 4)
            })
            .unwrap_or(workers * 2);
        let extended_mib = FIRST_EXTENDED_GRANT_MIB.max(recording_reservation(
            self.ordinary_mib,
            self.budget,
            0,
            true,
        ));
        let start = Instant::now();
        let reply = loop {
            let limit = if group < self.replay {
                group + 1
            } else {
                (group + lookahead).min(self.groups.len())
            };
            let active = self
                .pool
                .as_ref()
                .unwrap()
                .workers
                .iter()
                .filter_map(|worker| worker.job.as_ref());
            let in_flight = active.clone().count();
            let mut extending = active
                .clone()
                .filter(|job| job.extended_unit.is_some())
                .count();
            let running = active.clone().any(|job| job.index == index);
            let reservations = active.map(|job| job.reserved_mib).sum();
            let may_dispatch = self.refresh_memory(reservations)?;
            while self.next < limit && self.buffered.contains_key(&self.next) {
                self.next += 1;
            }
            let mut probes = self.extension_probes(index, &units, consumer);
            let direct = !running
                && self.selection.layout.is_some()
                && self.selection.record_rows.is_none()
                && matches!(units.as_slice(), [i] if self.units[*i].work.rows > self.budget.batch_recording_limit(1))
                && !self.buffered.contains_key(&index);
            // The scheduler can lend more than the ordinary planning cap.
            // Leave half the machine for proving unless a larger grant is
            // already available. Fixed and standalone plans cannot grow.
            let ceiling = match &self.memory {
                Some(memory) if memory.lease.state != pipeline::LeaseState::Fixed => {
                    memory.lease.mib.max(memory.max_mib / 2).min(memory.max_mib)
                }
                _ => self.available_mib.saturating_add(pipeline::COORDINATOR_MIB),
            };
            let (slots, grant) = extension_window(
                workers,
                extending + probes.len() + usize::from(direct),
                self.ordinary_mib,
                extended_mib,
                ceiling,
            );
            if let Some(memory) = self.memory.as_mut().filter(|_| grant > 0) {
                memory.request(grant);
            }
            let ordered_probe = slots > 0 && probes.last() == Some(&index);
            // Resolve a possible refill before letting new speculative ranges
            // take the memory its combined recording may need.
            if consumer.held.is_some() && !ordered_probe {
                if let Some(reply) = self.buffered.remove(&index) {
                    break Ok(reply);
                }
            }
            timings.speculative_halves += self.splits.replenish(
                &self.buffered,
                &mut self.pending,
                &mut self.next_retry,
                lookahead,
                *self.groups[group].last().unwrap(),
            );
            let pool = self.pool.as_mut().unwrap();
            let mut failed = None;
            let mut memory_gated = false;
            let mut lookahead_gated = false;
            let mut active_width = in_flight;
            let mut reserved = reservations;
            for worker in &mut pool.workers {
                if !may_dispatch {
                    memory_gated = true;
                    break;
                }
                if worker.job.is_some() || worker.pid.is_none() {
                    continue;
                }
                while self.next < limit && self.buffered.contains_key(&self.next) {
                    self.next += 1;
                }
                // A restarted pool may have a full queue of recovered
                // splits. Dispatch the ordered top-level range first.
                let ordered_range = self.next < limit && self.next == index;
                let retry = self.pending.front().filter(|_| !ordered_range);
                let required = ordered_range || retry.is_some_and(|request| request.index == index);
                let can_extend = extending < slots
                    && reserved.saturating_add(extended_mib) <= self.available_mib
                    && (extending as u64 + 1) * extended_mib + self.ordinary_mib
                        <= self.available_mib;
                let (mut request, source) =
                    if let Some(job) = probes.pop_if(|_| can_extend && !required) {
                        let probe = self.buffered.remove(&job).unwrap();
                        timings.worker.add(probe.timings);
                        timings.rerecordings += 1;
                        timings.pooled_extensions += 1;
                        timings.speculative_extensions += usize::from(job != index);
                        (
                            Request {
                                extended: true,
                                ..Request::new(job, probe.indices)
                            },
                            OrderedSource::Probe,
                        )
                    } else if ordered_probe && self.buffered.contains_key(&index) {
                        // Let enough existing reservations finish to start the
                        // required retry before admitting further speculation.
                        memory_gated = true;
                        break;
                    } else if let Some(retry) = retry {
                        (
                            Request::new(retry.index, retry.units.clone()),
                            OrderedSource::Pending,
                        )
                    } else if self.next < limit {
                        (
                            Request::new(self.next, consumer.speculate(&self.groups[self.next])),
                            OrderedSource::Range,
                        )
                    } else {
                        lookahead_gated = limit < self.groups.len();
                        break;
                    };
                if direct && can_extend && request.index == index && request.units == units {
                    request.extended = true;
                    timings.pooled_extensions += 1;
                }
                #[cfg(debug_assertions)]
                let request = Request {
                    refill: self.reserve_hint.contains_key(&request.index),
                    ..request
                };
                let reserve = match request.units.as_slice() {
                    [_] if request.extended => extended_mib,
                    [i] => recording_reservation(
                        self.ordinary_mib,
                        self.budget,
                        self.units[*i].work.rows,
                        self.run_dir.is_some() && cut_jobs::may_split(&self.units[*i], &self.src),
                    ),
                    [] => 0,
                    _ => self
                        .reserve_hint
                        .get(&request.index)
                        .copied()
                        .unwrap_or(self.ordinary_mib),
                };
                if !recording_fits(reserved, reserve, self.available_mib) {
                    memory_gated = true;
                    break;
                }
                reserved += reserve;
                if request.extended {
                    extending += 1;
                    eprintln!(
                        "{}",
                        serde_json::json!({"event": "plan_extension", "unit": request.units[0],
                            "speculative": request.index != index, "active": active_width + 1,
                            "reserved_mib": reserved, "available_mib": self.available_mib})
                    );
                }
                source.consume(&request, &mut self.next, &mut self.pending);
                worker.job = Some(Job {
                    index: request.index,
                    reserved_mib: reserve,
                    extended_unit: request.extended.then(|| request.units[0]),
                });
                if let Err(error) = worker.dispatch.as_ref().unwrap().send(request) {
                    worker.job.take();
                    worker.terminate();
                    worker.reap();
                    failed = Some(eyre!("could not dispatch batch job: {error}"));
                    break;
                }
                active_width += 1;
            }
            if self.memory.is_some() && self.active_width != active_width {
                self.active_width = active_width;
                eprintln!(
                    "{}",
                    serde_json::json!({"event": "plan_recorders",
                        "active": active_width, "pool": workers, "reserved_mib": reserved,
                        "available_mib": self.available_mib,
                    })
                );
            }
            if let Some(error) = failed {
                break Err(error);
            }
            if !ordered_probe {
                if let Some(reply) = self.buffered.remove(&index) {
                    break Ok(reply);
                }
            }
            if !pool.workers.iter().any(|worker| worker.job.is_some()) {
                if !may_dispatch
                    || (ordered_probe
                        && grant.saturating_sub(pipeline::COORDINATOR_MIB) > self.available_mib)
                {
                    let wait = Instant::now();
                    std::thread::sleep(Duration::from_millis(100));
                    timings.memory_wait += wait.elapsed();
                    continue;
                }
                break Err(eyre!("required batch job {index} was not dispatched"));
            }
            let wait = Instant::now();
            let completion = Self::receive_with_status(pool, &mut fault_status);
            if memory_gated {
                timings.memory_wait += wait.elapsed();
            }
            if lookahead_gated {
                timings.lookahead_wait += wait.elapsed();
            }
            match completion {
                Ok(Some(reply)) => {
                    if pool.workers.iter().any(|worker| {
                        worker
                            .job
                            .as_ref()
                            .is_some_and(|job| job.extended_unit.is_some())
                    }) {
                        timings.completions_during_extension += 1;
                    }
                    if self.retired(&reply) {
                        self.discard_result(&reply);
                        continue;
                    }
                    if reply.index != index {
                        self.splits.offer(&reply);
                    }
                    timings.out_of_order += usize::from(reply.index != index);
                    self.buffered.insert(reply.index, reply);
                }
                Ok(None) => {}
                Err(error) => break Err(error),
            }
        };
        timings.wait += start.elapsed();
        match reply {
            Ok(reply) => Ok(reply),
            Err(error) => {
                eprintln!("batch recorder transport failed: {error:#}; retrying alone");
                let retired = self
                    .pool
                    .as_ref()
                    .is_some_and(|pool| pool.workers.iter().all(|worker| worker.retired));
                self.drain();
                self.pending.clear();
                if self.memory.is_none() && !retired {
                    self.count = self.count.saturating_sub(1).max(1);
                }
                timings.retries += 1;
                // Resource and transport faults can change the number of attempts.
                // Retry the same required request alone before interpreting it.
                match self.buffered.remove(&index) {
                    Some(reply) => Ok(reply),
                    None => {
                        // A transport failure can mean this scope already
                        // killed a recorder. Do not spend a second recording
                        // proving that the same lease is too small.
                        if confirmed_recorder_oom(
                            fault_status,
                            before,
                            scope_oom_counters(scope.as_deref()),
                        ) {
                            self.grow_after_recorder_kill(false, timings)?;
                        }
                        self.exclusive_attempt(index, units, false, false, timings)
                    }
                }
            }
        }
    }

    fn exclusive_attempt(
        &mut self,
        index: usize,
        units: Vec<usize>,
        extended: bool,
        isolate_outliers: bool,
        timings: &mut PlanTimings,
    ) -> Result<Reply> {
        use std::sync::atomic::Ordering::Relaxed;
        let scope = pipeline::scope_directory().ok();
        let scope = scope.as_deref();
        if let Some(memory) = &mut self.memory {
            memory.update(0)?;
            let target = if extended {
                extended_grant_mib(memory.lease.mib, memory.max_mib)
            } else {
                memory.lease.mib
            };
            // Request before starting the process. A fixed scope may not grow.
            let start = Instant::now();
            memory.wait_for_grant(target, 0)?;
            timings.memory_wait += start.elapsed();
        }
        loop {
            while !self.refresh_memory(0)? {
                let start = Instant::now();
                std::thread::sleep(Duration::from_millis(100));
                timings.memory_wait += start.elapsed();
            }
            let cap = scope.and_then(scope_limit_mib);
            let progress = super::fork_workers::SharedProgress::new()?;
            let mut status = None;
            let before = scope_oom_counters(scope);
            let result = self.record_exclusive(
                index,
                units.clone(),
                cap,
                Attempt {
                    isolate_outliers,
                    ..Attempt::new(extended, Some(progress.get()))
                },
                &mut status,
            );
            let phase = progress.get().phase.load(Relaxed);
            if extended {
                if let Some(peak) = scope.and_then(scope_peak_bytes) {
                    progress.get().scope_peaks[phase].fetch_max(peak, Relaxed);
                }
                let peaks: BTreeMap<_, _> = EXCLUSIVE_PHASES
                    .into_iter()
                    .zip(&progress.get().scope_peaks)
                    .filter_map(|(name, peak)| {
                        let peak = peak.load(Relaxed);
                        (peak > 0).then_some((name, peak))
                    })
                    .collect();
                eprintln!(
                    "{}",
                    serde_json::json!({"event": "plan_exclusive_scope_peak", "unit": units[0],
                        "cumulative_peak_bytes": peaks})
                );
            }
            let oom = confirmed_recorder_oom(status, before, scope_oom_counters(scope));
            if result.is_ok() || !recorder_was_killed(status) {
                return result;
            }
            if oom && self.grow_after_recorder_kill(extended, timings)? {
                continue;
            }
            let phase = EXCLUSIVE_PHASES[phase];
            let rows = progress.get().rows.load(Relaxed);
            let first = units[0];
            let name = &self.units[first].entries[0].name;
            let unit = if units.len() == 1 {
                format!("unit {first} ({name})")
            } else {
                format!(
                    "batch of {} units starting at {first} ({name})",
                    units.len()
                )
            };
            let scope = cap.map_or_else(
                || "no finite planning scope limit was visible".to_owned(),
                |cap| format!("{cap} MiB planning scope (no swap)"),
            );
            let detail = if oom {
                format!("exhausted planning scope memory ({scope})")
            } else {
                format!(
                    "recorder was killed by SIGKILL ({scope}). Memory exhaustion is likely but was not confirmed by the scope"
                )
            };
            eyre::bail!(
                "recording-memory: {unit}, {phase} phase, at least {rows} live rule rows observed; {detail}. If VLEAN_RECORD_MEMORY_MIB lowers the scope cap, raise or remove that override. Otherwise free host or slice memory. Use --record-rows with --partial for a deterministic partial publication"
            );
        }
    }

    fn grow_after_recorder_kill(
        &mut self,
        extended: bool,
        timings: &mut PlanTimings,
    ) -> Result<bool> {
        let Some(memory) = &mut self.memory else {
            return Ok(false);
        };
        memory.update(0)?;
        let current = memory.lease.mib;
        let max_mib = if extended {
            memory.max_mib
        } else {
            memory.max_mib.min(self.budget.memory_mib)
        };
        if memory.lease.state == pipeline::LeaseState::Fixed || current >= max_mib {
            return Ok(false);
        }
        let target = current.saturating_add((current / 2).max(4096)).min(max_mib);
        let start = Instant::now();
        let granted = memory.wait_for_grant(target, 0);
        timings.memory_wait += start.elapsed();
        granted
    }

    fn record_exclusive(
        &mut self,
        index: usize,
        units: Vec<usize>,
        scope_mib: Option<u64>,
        attempt: Attempt<'_>,
        status: &mut Option<i32>,
    ) -> Result<Reply> {
        let context = || match scope_mib {
            Some(mib) => {
                format!("exclusive recorder for batch {index} failed ({mib} MiB planning scope)")
            }
            None => format!("exclusive recorder for batch {index} failed"),
        };
        ensure!(
            super::fork_workers::wait_for_coordinator_threads(),
            "{}: coordinator has an active thread",
            context()
        );
        self.start_attempt(1, "batch-retry", attempt)
            .wrap_err_with(context)?;
        let mut pool = self.pool.take().unwrap();
        let worker = &mut pool.workers[0];
        worker
            .dispatch
            .as_ref()
            .unwrap()
            .send(Request {
                isolate_outliers: attempt.isolate_outliers,
                ..Request::new(index, units)
            })
            .wrap_err_with(context)?;
        worker.job = Some(Job {
            index,
            extended_unit: None,
            reserved_mib: scope_mib
                .unwrap_or(0)
                .saturating_sub(pipeline::COORDINATOR_MIB),
        });
        loop {
            if let Some(reply) =
                Self::receive_with_status(&mut pool, status).wrap_err_with(context)?
            {
                return Ok(reply);
            }
        }
    }

    fn receive(pool: &mut ProcessPool<Reply>) -> Result<Option<Reply>> {
        Self::receive_with_status(pool, &mut None)
    }

    fn receive_with_status(
        pool: &mut ProcessPool<Reply>,
        status: &mut Option<i32>,
    ) -> Result<Option<Reply>> {
        let event = match pool.wait(|_| true)? {
            PoolEvent::Reply(event) => event,
            PoolEvent::Stopped { slot, index } => pool.stopped(slot, index),
            PoolEvent::Idle => return Ok(None),
        };
        let worker = &mut pool.workers[event.slot];
        // Handling a stopped worker terminates its bridge, which can deliver
        // one final completion after the coordinator has retired the job.
        if worker.pid.is_none() && worker.job.is_none() {
            return Ok(None);
        }
        ensure!(
            worker
                .job
                .take()
                .is_some_and(|job| job.index == event.index),
            "unexpected batch recorder response"
        );
        if let Err(error) = &event.reply {
            // EOF is produced by exit. Other faults may leave a live recorder.
            // Never attribute the signal we send during cleanup to the kernel.
            if error.is::<super::fork_workers::WorkerEof>() {
                *status = worker.reap();
            } else {
                *status = worker.try_reap_status();
                worker.terminate();
                worker.reap();
            }
        } else if event.reply.as_ref().is_ok_and(IndexedReply::retire_worker) {
            // Unlike an EOF, a successful protocol reply leaves the bridge
            // waiting on its dispatch channel. Close it before joining.
            worker.dispatch.take();
            worker.reap();
            worker.retired = true;
        }
        event.reply.map(Some)
    }

    fn drain(&mut self) {
        let Some(mut pool) = self.pool.take() else {
            return;
        };
        let active = |pool: &ProcessPool<Reply>| {
            pool.workers
                .iter()
                .filter(|worker| worker.job.is_some())
                .count()
        };
        let mut remaining = active(&pool);
        while remaining != 0 {
            match Self::receive(&mut pool) {
                Ok(Some(reply)) if self.retired(&reply) => self.discard_result(&reply),
                Ok(Some(reply)) => {
                    self.splits.offer(&reply);
                    self.buffered.insert(reply.index, reply);
                }
                Ok(None) => {}
                Err(error) => {
                    eprintln!("batch recorder transport failed while draining: {error:#}");
                    if active(&pool) == remaining {
                        return;
                    }
                }
            }
            remaining = active(&pool);
        }
    }

    fn local(&mut self, index: usize, indices: &[usize]) -> Result<Reply> {
        self.local_attempt(index, indices, false)
    }

    fn local_attempt(&mut self, index: usize, indices: &[usize], extended: bool) -> Result<Reply> {
        // A fixed width keeps an in-process retry from competing with the
        // background recorders for the trace builder's working set.
        on_planner_stack(|| {
            rayon::ThreadPoolBuilder::new()
                .num_threads(1)
                .use_current_thread()
                .build_scoped(
                    |thread| thread.run(),
                    |pool| {
                        pool.install(|| {
                            record(
                                &mut self.src,
                                index,
                                indices,
                                self.ceiling,
                                self.selection,
                                self.cache,
                                self.run_dir,
                                self.units,
                                Attempt {
                                    machine_mib: self.machine_mib,
                                    ..Attempt::new(extended, None)
                                },
                            )
                        })
                    },
                )?
        })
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
    frontier: Option<pipeline::JoinFrontier>,
}

impl StrictOutput<'_> {
    fn push(
        &mut self,
        selected: Selected,
        cut: Option<Vec<pieces::CheckedPiece>>,
        ordinary_ready: bool,
        singleton_rows: u64,
        last_input: bool,
    ) -> Result<()> {
        let logical = self.assembly.plan.manifest.batches.len();
        let physical = self.assembly.plan.batches.len();
        let nodes = self.assembly.plan.nodes.len();
        let batch = self.assembly.next(selected)?;
        self.refinement
            .push(&mut self.assembly.plan, logical, batch, cut)?;
        if let Some((run, writer)) = &mut self.writer {
            let plan = &mut self.assembly.plan;
            let physical_count = (plan.batches.len() - physical) as u64;
            for i in physical..plan.batches.len() {
                let (id, cut_ready) = writer.push(
                    run,
                    i,
                    &plan.batches[i],
                    &plan.manifest.batches[logical],
                    plan.pieces.get(&i),
                )?;
                let event = serde_json::json!({
                        "event": "plan_batch", "index": i, "job": id,
                        "last_input": last_input && i + 1 == plan.batches.len(),
                        "certificate_ready": cut_ready.unwrap_or(ordinary_ready),
                        "rows": plan.batches[i].rows,
                        "estimate_mib": plan.batches[i].estimate_mib,
                        "kernel_shape": plan.batches[i].kernel_shape,
                    "units": plan.batches[i].units,
                        "singleton_rows": singleton_rows / physical_count
                            + u64::from(((i - physical) as u64) < singleton_rows % physical_count),
                });
                if std::env::var_os("VLEAN_STREAM_PLAN").is_some() {
                    println!("{event}");
                } else {
                    eprintln!("{event}");
                }
                if let Some(piece) = plan.pieces.get_mut(&i) {
                    piece.certificate.take();
                }
            }
            if let Some(frontier) = &mut self.frontier {
                frontier.push(run, plan, nodes)?;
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
    tier: LayoutTier,
}

impl Recorded {
    fn large_stack(rows: u64, padded: u64) -> bool {
        rows >= 550_000 && Budget::padded_mib(padded) >= 18_000
    }

    fn can_refill(&self, next: &Self, budget: Budget) -> bool {
        if self.tier != LayoutTier::Ordinary || next.tier != LayoutTier::Ordinary {
            return false;
        }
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
            max_air_height: 0,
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
    provider_names: HashMap<Words, &'a str>,
    base: HashSet<Words>,
    available: HashSet<Words>,
    selection: &'a Selection,
    mode: Mode,
    statuses: Vec<Option<UnitStatus>>,
    blocked: Vec<bool>,
    newly_blocked: Option<Vec<usize>>,
    missing_provider: Vec<bool>,
    dependents: Vec<Vec<usize>>,
    accepted: usize,
    // Progress is independent of export position. Count skips and refusals
    // without charging them against the user's requested admission count.
    resolved: usize,
    singleton_estimate: u64,
    chosen: Vec<Selected>,
    cuts: BTreeMap<usize, Vec<pieces::CheckedPiece>>,
    strict: Option<StrictOutput<'a>>,
    held: Option<Recorded>,
    unfit: HashSet<Vec<usize>>,
    publishing_ready: bool,
    replaying: bool,
}

impl<'a> Consumer<'a> {
    fn missing(&self, core: &Words) -> String {
        if let Some(name) = self.provider_names.get(core) {
            format!("dependency: {name}")
        } else {
            format!("dependency: {core:?}")
        }
    }

    fn missing_import(&self, imports: &[Words]) -> Result<Option<String>> {
        imports
            .iter()
            .find(|core| !self.available.contains(*core))
            .map(|core| {
                ensure!(
                    self.mode == Mode::Assume || self.provider_names.contains_key(core),
                    "recorded import differs from importer"
                );
                Ok(self.missing(core))
            })
            .transpose()
    }

    fn reject(&mut self, index: usize, reason: String) {
        if self.mode == Mode::Assume {
            self.available.extend(&self.units[index].cores);
        } else {
            let mut pending = vec![index];
            while let Some(i) = pending.pop() {
                if !std::mem::replace(&mut self.blocked[i], true) {
                    if let Some(newly_blocked) = &mut self.newly_blocked {
                        newly_blocked.push(i);
                    }
                    pending.extend(&self.dependents[i]);
                }
            }
        }
        debug_assert!(self.statuses[index].is_none());
        self.statuses[index] = Some(UnitStatus::Refused(reason));
        self.resolved += 1;
    }

    fn speculate(&self, group: &[usize]) -> Vec<usize> {
        group
            .iter()
            .copied()
            .filter(|&i| {
                self.statuses[i].is_none()
                    && !self.blocked[i]
                    && !self.selection.first.is_some_and(|n| self.accepted >= n)
                    && !self.selection.failed.contains_key(&i)
                    && (self.mode == Mode::Assume || !self.missing_provider[i])
                    && self.coverage_refusal(&self.units[i]).is_none()
                    && !self.units[i].cores.iter().all(|c| self.base.contains(c))
                    && (self.selection.names.is_empty()
                        || self.units[i]
                            .entries
                            .iter()
                            .any(|e| self.selection.names.contains(&e.name)))
            })
            .collect()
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
                    self.resolved += 1;
                    return false;
                }
                let outside = self.selection.first.is_some_and(|n| self.accepted >= n)
                    || (!self.selection.names.is_empty()
                        && !unit
                            .entries
                            .iter()
                            .any(|e| self.selection.names.contains(&e.name)));
                let reason = self
                    .coverage_refusal(unit)
                    .or_else(|| {
                        self.selection.failed.get(&index).map(|reason| {
                            format!("reproducible singleton K proof failure: {reason}")
                        })
                    })
                    .or_else(|| outside.then(|| "outside selection".into()))
                    .or_else(|| {
                        if self.mode == Mode::Strict {
                            unit.deps
                                .iter()
                                .find(|c| !local.contains(*c) && !self.available.contains(*c))
                                .map(|c| self.missing(c))
                        } else {
                            None
                        }
                    });
                if let Some(reason) = reason {
                    self.reject(index, reason);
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
        ordinary_ready: bool,
    ) -> Result<()> {
        self.commit(&indices);
        self.append(
            indices,
            imports,
            rows,
            estimate_mib,
            pieces,
            ordinary_ready,
            None,
            false,
        )
    }

    fn commit(&mut self, indices: &[usize]) {
        let singleton_rows: u64 = indices.iter().map(|&i| self.units[i].work.rows).sum();
        self.singleton_estimate += singleton_rows;
        for &index in indices {
            self.statuses[index] = Some(UnitStatus::Covered);
            self.available.extend(&self.units[index].cores);
        }
        self.accepted += indices.len();
        self.resolved += indices.len();
    }

    #[allow(clippy::too_many_arguments)]
    fn append(
        &mut self,
        indices: Vec<usize>,
        imports: Vec<Words>,
        rows: u64,
        estimate_mib: u64,
        pieces: Option<Vec<pieces::CheckedPiece>>,
        ordinary_ready: bool,
        kernel_shape: Option<cut::KernelShape>,
        extended_recording: bool,
    ) -> Result<()> {
        let singleton_rows = indices.iter().map(|&i| self.units[i].work.rows).sum();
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
            let last_input = self.resolved == self.units.len();
            strict.push(selected, pieces, ordinary_ready, singleton_rows, last_input)?;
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
        let ready = if let Some(cache) = recorder.cache {
            match cache.accept_recording(
                &batch.indices,
                recording_cap(&batch.indices, recorder.budget, recorder.selection),
                &key,
            ) {
                Ok(ready) => ready,
                Err(error) if recorder.selection.layout.is_none() => {
                    cache.note_failure(Err(error));
                    false
                }
                Err(error) => return Err(error),
            }
        } else {
            false
        };
        self.append(
            batch.indices,
            batch.imports,
            batch.rows,
            Budget::padded_mib(batch.shape.padded_cells),
            None,
            ready,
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
        index: usize,
        mut next: Recorded,
        timings: &mut PlanTimings,
    ) -> Result<()> {
        let budget = recorder.budget;
        let may_hold = !self.publishing_ready
            && !self.replaying
            && self.mode == Mode::Strict
            && budget.rows >= 4096
            && timings.accepted != 0
            && self.selection.first.is_none()
            && self.selection.names.is_empty()
            && next.tier == LayoutTier::Ordinary
            && !next
                .indices
                .iter()
                .any(|i| self.selection.isolated.contains(i));
        let mut committed = false;
        if let Some(held) = self.held.take() {
            let combined: Vec<_> = held.indices.iter().chain(&next.indices).copied().collect();
            if may_hold && held.can_refill(&next, budget) && !self.unfit.contains(&combined) {
                let job = recorder.schedule(combined.clone());
                recorder.reserve_hint.insert(
                    job,
                    recorder
                        .ordinary_mib
                        .max(reserve_mib(held.rows.saturating_add(next.rows))),
                );
                let reply = recorder.wait_for(job, combined.clone(), index, self, timings)?;
                recorder.reserve_hint.remove(&job);
                ensure!(
                    reply.indices == combined,
                    "refill reply changed the ordered range"
                );
                timings.refill_attempts += 1;
                if reply.cached {
                    timings.cache_hits += 1;
                } else {
                    timings.attempts += 1;
                    timings.rerecordings += 1;
                }
                timings.worker.add(reply.timings);
                let discard = |indices: &[usize]| {
                    if let Some(cache) = recorder.cache {
                        cache.discard_recording(
                            indices,
                            recording_cap(indices, budget, recorder.selection),
                        );
                    }
                };
                match reply.outcome {
                    Outcome::Recorded {
                        imports,
                        exports,
                        rows,
                        shape,
                        extended_recording: false,
                        ..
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
                                tier: LayoutTier::Ordinary,
                            };
                            timings.refills += 1;
                        }
                    }
                    Outcome::Budget(_)
                    | Outcome::Outlier { .. }
                    | Outcome::Retry(_)
                    | Outcome::Refused(_) => {}
                    Outcome::Fatal(reason) => {
                        eyre::bail!("recording refill starting at {}: {reason}", combined[0])
                    }
                    Outcome::Cut { .. }
                    | Outcome::Empty
                    | Outcome::Escalate
                    | Outcome::Recorded { .. } => {
                        eyre::bail!("invalid response for a refill of multiple batches")
                    }
                }
                if !committed {
                    discard(&combined);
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

    fn resolve(
        &mut self,
        recorder: &mut Recorder<'_>,
        index: usize,
        group: Vec<usize>,
        recorded: Reply,
        timings: &mut PlanTimings,
    ) -> Result<()> {
        let mut pending = VecDeque::from([(group, Some(recorded), None)]);
        while let Some((original, mut reply, job)) = pending.pop_front() {
            if original.iter().all(|&i| self.statuses[i].is_some()) {
                continue;
            }
            if let Some(job) = job {
                reply = Some(recorder.wait_for(job, original.clone(), index, self, timings)?);
            }
            if let Some(reply) = &mut reply {
                if !reply.indices.is_empty() {
                    if reply.cached {
                        timings.cache_hits += 1;
                    } else {
                        timings.attempts += 1;
                        timings.rerecordings += usize::from(job.is_some());
                    }
                }
                timings.worker.add(std::mem::take(&mut reply.timings));
            }
            let mut group = measure(&mut timings.consume, &mut timings.consume_cpu, || {
                self.eligible(&original)
            });
            if reply.as_ref().is_some_and(|reply| reply.indices != group) {
                let obsolete = reply.take().unwrap();
                timings.filtered += 1;
                recorder.discard_result(&obsolete);
            }
            if group.is_empty() {
                continue;
            }
            if let Some(remaining) = self.selection.first.map(|n| n - self.accepted) {
                if group.len() > remaining {
                    let tail = group.split_off(remaining);
                    pending.push_front((tail, None, None));
                    pending.push_front((group, None, None));
                    continue;
                }
            }
            // A probe that did not match at wait time may match after
            // eligibility has removed dependents. It is not a result yet.
            // Request the exact eligible group so wait_for can extend it.
            let outcome = if let Some(reply) =
                reply.filter(|reply| !matches!(reply.outcome, Outcome::Escalate))
            {
                reply.outcome
            } else {
                let job = recorder.schedule(group.clone());
                let reply = recorder.wait_for(job, group.clone(), index, self, timings)?;
                ensure!(
                    reply.indices == group,
                    "ordered recording changed the eligible group"
                );
                if reply.cached {
                    timings.cache_hits += 1;
                } else {
                    timings.attempts += 1;
                    timings.rerecordings += 1;
                }
                timings.worker.add(reply.timings);
                reply.outcome
            };
            let mut budget_error = false;
            let refusal = match outcome {
                Outcome::Empty | Outcome::Escalate => eyre::bail!("missing recording result"),
                Outcome::Fatal(reason) => {
                    eyre::bail!("recording batch starting at {}: {reason}", group[0])
                }
                Outcome::Recorded {
                    imports,
                    exports,
                    rows,
                    shape,
                    extended_recording,
                    ..
                } => {
                    let start = Instant::now();
                    let cpu = WorkerUsage::read();
                    let expected = self.outputs(&group);
                    ensure!(exports == expected, "batch recorder returned wrong exports");
                    let tier = recorder.layout(&group, rows, shape);
                    if let Err(error) = tier {
                        self.flush(recorder, timings)?;
                        if group.len() > 1 {
                            self.unfit.insert(group.clone());
                        }
                        budget_error = true;
                        match group.as_slice() {
                            [i] if !cut_jobs::may_split(&self.units[*i], &recorder.src)
                                && (rows > recorder.ceiling.rows
                                    || recorder.ceiling.check_shape(shape).is_err()) =>
                            {
                                whole_unit_refusal(&self.units[*i], rows, shape, recorder.ceiling)
                            }
                            _ => format!("{error:#}"),
                        }
                    } else if let Some(reason) = self.missing_import(&imports)? {
                        self.flush(recorder, timings)?;
                        if let Some(cache) = recorder.cache {
                            cache.discard_recording(
                                &group,
                                recording_cap(&group, recorder.budget, recorder.selection),
                            );
                        }
                        reason
                    } else {
                        timings.consume += start.elapsed();
                        timings.consume_cpu.add(WorkerUsage::read().since(cpu));
                        self.offer(
                            recorder,
                            index,
                            Recorded {
                                indices: group,
                                imports,
                                rows,
                                shape,
                                extended_recording,
                                tier: tier.unwrap(),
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
                    for piece in &pieces {
                        ensure!(
                            piece.cost.rows <= recorder.budget.rows,
                            "cut piece exceeds row budget"
                        );
                        piece.cost.check_memory_and_interactions(recorder.budget)?;
                    }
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
                        reason
                    } else {
                        self.accept(
                            group,
                            imports,
                            work.rows,
                            work.mib(),
                            Some(pieces.into_iter().map(Into::into).collect()),
                            false,
                        )?;
                        timings.cuts += 1;
                        continue;
                    }
                }
                Outcome::Outlier { unit, rows, .. } => {
                    self.flush(recorder, timings)?;
                    self.unfit.insert(group.clone());
                    format!("unit {unit} consumed {rows} rows before the recording limit")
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
                let left = recorder.schedule(group.clone());
                let right = recorder.schedule(tail.clone());
                pending.push_front((tail, None, Some(right)));
                pending.push_front((group, None, Some(left)));
                continue;
            }
            let index = group[0];
            let unit = &self.units[index];
            let refusal = if budget_error && cut_jobs::may_split(unit, &recorder.src) {
                ensure!(
                    !recorder.require_fork || recorder.run_dir.is_none(),
                    "isolated recorder returned an unfinished cut for batch {index}"
                );
                let start = Instant::now();
                let cpu = WorkerUsage::read();
                // Cuts hold the original recording while measuring candidate
                // pieces. Release concurrent recorder heaps before cutting.
                recorder.drain();
                recorder.pending.clear();
                let result = on_planner_stack(|| {
                    rayon::ThreadPoolBuilder::new()
                        .stack_size(super::PLANNER_STACK)
                        .build_scoped(
                            |thread| thread.run(),
                            |pool| {
                                pool.install(|| {
                                    let result = cut_jobs::PreparedCut::record(
                                        &mut recorder.src,
                                        unit,
                                        self.selection.record_rows,
                                    );
                                    match result {
                                        Ok(prepared) => {
                                            if let Some(reason) =
                                                self.missing_import(&prepared.boundary.0)?
                                            {
                                                Err(super::UncoveredDeclaration(reason).into())
                                            } else {
                                                let boundary = prepared.boundary.clone();
                                                let pieces = prepared.split(
                                                    &mut recorder.src,
                                                    unit,
                                                    recorder.budget,
                                                    None,
                                                    |_| {},
                                                );
                                                pieces.map(|pieces| (boundary, pieces))
                                            }
                                        }
                                        Err(error) => Err(error),
                                    }
                                })
                            },
                        )?
                });
                timings.cut += start.elapsed();
                timings.cut_cpu.add(WorkerUsage::read().since(cpu));
                match result {
                    Ok(((imports, work), pieces)) => {
                        self.accept(
                            group,
                            imports,
                            work.rows,
                            work.mib(),
                            Some(pieces.into_iter().map(Into::into).collect()),
                            false,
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
                        return Err(error)
                            .wrap_err_with(|| format!("cut {}", unit.entries[0].name));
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
/// or that no budget can, when its K exceeds a verifier shape limit.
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
    if shape.max_air_height > Budget::MAX_AIR_HEIGHT {
        return format!(
            "{name} cannot be cut, and its K AIR height {} exceeds the verifier limit of {}",
            shape.max_air_height,
            Budget::MAX_AIR_HEIGHT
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
    ceiling: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    workers: Option<WorkerLimit>,
    storage: Option<(&Path, &pipeline::Candidates)>,
    machine_mib: Option<u64>,
) -> Result<(Plan, PlanTimings, Option<pipeline::BatchWriter>)> {
    ceiling.validate()?;
    if let Some(policy) = selection.layout {
        policy.validate(ceiling)?;
    }
    let budget = LayoutPolicy::ordinary(selection.layout, ceiling);
    let cache = storage.map(|(_, cache)| cache);
    let mut timings = PlanTimings::default();
    let mut src = measure(&mut timings.export_load, &mut timings.export_cpu, || {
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
    let stream = storage.filter(|_| {
        mode == Mode::Strict
            && workers.is_some()
            && std::env::var_os("VLEAN_STREAM_PLAN").is_some()
            && std::env::var_os("VLEAN_PLAN_IN_ORDER").is_none()
            && selection.first.is_none()
            && selection.names.is_empty()
            && selection.failed.is_empty()
            && selection.isolated.is_empty()
            && selection.record_rows.is_none()
    });
    let groups = if stream.is_some() {
        Vec::new()
    } else {
        ranges(&units, budget, selection)
    };
    let prefix = stream
        .map(|(run, _)| pipeline::replay_prefix(run, units.len(), ceiling, selection.layout))
        .transpose()?
        .unwrap_or_default();
    let replay_groups: Vec<_> = prefix.iter().map(|(group, _)| group.clone()).collect();
    timings.partition = start.elapsed();
    timings.proposed = groups.len();
    let provider_names = units
        .iter()
        .flat_map(|u| {
            u.cores
                .iter()
                .copied()
                .zip(u.entries.iter().map(|e| e.name.as_str()))
        })
        .collect();
    let prune_rows = selection.prune_rows.unwrap_or(1 << 19);
    let strict = if mode == Mode::Strict {
        let mut assembly = Assembly::new(ceiling, base, Vec::new())?;
        assembly.plan.layout = selection.layout;
        let refinement = pieces::Refinement::new(&assembly.plan.manifest, prune_rows)?;
        let writer = storage
            .map(|(run, _)| {
                Ok::<_, eyre::Report>((run, pipeline::BatchWriter::new(run, &assembly.plan)?))
            })
            .transpose()?;
        Some(StrictOutput {
            assembly,
            refinement,
            writer,
            frontier: std::env::var_os("VLEAN_STREAM_PLAN")
                .map(|_| pipeline::JoinFrontier::default()),
        })
    } else {
        None
    };
    let mut dependents = vec![Vec::new(); units.len()];
    let provider_units: HashMap<_, _> = units
        .iter()
        .flat_map(|u| u.cores.iter().map(move |core| (*core, u.index)))
        .collect();
    for unit in &units {
        for core in &unit.deps {
            if let Some(&provider) = provider_units
                .get(core)
                .filter(|_| !base_cores.contains(core))
            {
                dependents[provider].push(unit.index);
            }
        }
    }
    let missing_provider = units
        .iter()
        .map(|unit| {
            unit.deps
                .iter()
                .any(|core| !base_cores.contains(core) && !provider_units.contains_key(core))
        })
        .collect();
    let mut consumer = Consumer {
        units: &units,
        provider_names,
        available: base_cores.clone(),
        base: base_cores,
        selection,
        mode,
        statuses: std::iter::repeat_with(|| None).take(units.len()).collect(),
        blocked: vec![false; units.len()],
        newly_blocked: stream.map(|_| Vec::new()),
        missing_provider,
        dependents,
        accepted: 0,
        resolved: 0,
        singleton_estimate: 0,
        chosen: Vec::new(),
        cuts: BTreeMap::new(),
        strict,
        held: None,
        unfit: HashSet::new(),
        publishing_ready: false,
        replaying: false,
    };
    let mut recorder = Recorder {
        src,
        cache,
        run_dir: storage.filter(|_| mode == Mode::Strict).map(|(run, _)| run),
        units: &units,
        budget,
        ceiling,
        machine_mib,
        selection,
        groups: if stream.is_some() {
            &replay_groups
        } else {
            &groups
        },
        pool: None,
        count: 0,
        require_fork: workers.is_some(),
        available_mib: 0,
        memory: pipeline::RecorderMemory::open()?,
        active_width: 0,
        ordinary_mib: 0,
        buffered: BTreeMap::new(),
        next: 0,
        next_retry: groups.len() + prefix.len(),
        pending: VecDeque::new(),
        reserve_hint: BTreeMap::new(),
        splits: SplitQueue::default(),
        resolved_through: None,
        replay: prefix.len(),
    };
    let demand = if stream.is_some() && !consumer.base.is_empty() {
        // Count base coverage before replay so the last batch preserves
        // its last_input marker across a planner restart.
        for unit in &units {
            if unit.cores.iter().all(|core| consumer.base.contains(core)) {
                consumer.eligible(&[unit.index]);
            }
        }
        units.len() - consumer.resolved
    } else if stream.is_some() {
        units.len()
    } else {
        groups.len()
    };
    if let Some(workers) = workers.filter(|_| demand > 0) {
        // The median full-library batch uses about 61% of the row budget.
        // Scope pressure can retire a worker and retry its job.
        let reserve = typical_recording_mib(budget);
        recorder.ordinary_mib = reserve;
        recorder.available_mib = super::fork_workers::memory_headroom_mib().unwrap_or(0);
        let (count, reason) = if recorder.memory.is_some() {
            recorder.refresh_memory(0)?;
            (
                workers.requested.min(demand),
                "elastic planning scope".into(),
            )
        } else {
            workers.bounded_count(demand, Some(reserve), "batch ranges")
        };
        let count = count.max(1);
        ensure!(
            super::fork_workers::wait_for_coordinator_threads(),
            "cannot start isolated recorders with an active coordinator thread"
        );
        recorder
            .start(count, "batch")
            .wrap_err("start isolated recorders")?;
        recorder.count = count;
        timings.worker_count = count;
        workers.report_for("batch recording", count, &reason);
    }
    let mut progress = crate::timing::Progress::new("batch_recording");
    for (index, group) in recorder.groups.iter().enumerate() {
        consumer.replaying = index < prefix.len();
        if consumer.replaying && prefix[index].1 {
            // An extended witness can be reused without acquiring the
            // memory needed to recreate it.
            let cached = match cache {
                Some(cache) => cache.read_recording::<Outcome>(
                    group,
                    recording_cap(group, budget, selection),
                    ceiling.rows,
                )?,
                None => None,
            };
            let reply = match cached {
                Some(
                    outcome @ Outcome::Recorded {
                        extended_recording: true,
                        rows,
                        shape,
                        ..
                    },
                ) if recorder.layout(group, rows, shape).is_ok() => Reply {
                    index,
                    indices: group.clone(),
                    cached: true,
                    outcome,
                    timings: RecordingTimings::default(),
                },
                _ => discovery::probe(index, group[0]),
            };
            recorder.buffered.insert(index, reply);
        }
        let reply = recorder.get(index, &mut consumer, &mut timings)?;
        consumer.resolve(&mut recorder, index, group.clone(), reply, &mut timings)?;
        let through = *group.last().unwrap();
        if consumer.replaying {
            if !group
                .iter()
                .all(|&i| matches!(consumer.statuses[i], Some(UnitStatus::Covered)))
            {
                return Err(eyre!(
                    "could not reestablish replayed admission starting at {}",
                    group[0]
                ))
                .wrap_err(pipeline::ReplayMismatch);
            }
        } else {
            recorder.finish_group(through);
        }
        progress.update(
            consumer
                .resolved
                .max(if consumer.replaying { 0 } else { through + 1 }),
            units.len(),
            consumer.singleton_estimate,
        );
    }
    if stream.is_some() {
        if !prefix.is_empty() {
            // Ordered replay can prefetch split children. None of its jobs
            // belong to the ready queue, even if a cached reply arrived late.
            recorder.drain();
            for (_, reply) in std::mem::take(&mut recorder.buffered) {
                recorder.discard_result(&reply);
            }
            recorder.pending.clear();
            recorder.splits = SplitQueue::default();
        }
        consumer.replaying = false;
        consumer.publishing_ready = true;
        dependency_ready::run(
            &mut consumer,
            &mut recorder,
            &provider_units,
            &mut progress,
            &mut timings,
        )?;
    }
    consumer.flush(&recorder, &mut timings)?;
    drop(recorder.pool.take());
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
        let logical = assemble(
            ceiling,
            base,
            assumptions,
            excluded,
            consumer.chosen,
            vec![],
        )?;
        (
            pieces::refine_checked(logical, consumer.cuts, prune_rows)?,
            None,
        )
    };
    plan.inventory = inventory;
    plan.layout = selection.layout;
    plan.estimated_singleton_rows = consumer.singleton_estimate;
    timings.assembly = start.elapsed();
    Ok((plan, timings, writer))
}

#[cfg(test)]
mod record_tests {
    use super::*;

    fn over_budget(index: usize, units: std::ops::Range<usize>) -> Reply {
        Reply {
            index,
            indices: units.collect(),
            cached: false,
            outcome: Outcome::Budget("too many rows".into()),
            timings: RecordingTimings::default(),
        }
    }

    #[test]
    fn saturated_split_window_refills_from_buffered_replies_in_unit_order() {
        let mut splits = SplitQueue::default();
        let mut buffered = BTreeMap::new();
        let mut pending = VecDeque::new();
        let mut next = 10;
        let mut refill = |splits: &mut SplitQueue, buffered: &_, pending: &mut _| {
            splits.replenish(buffered, pending, &mut next, 2, 3)
        };
        let parent = over_budget(0, 0..4);
        splits.offer(&parent);
        buffered.insert(0, parent);
        assert_eq!(refill(&mut splits, &buffered, &mut pending), 2);
        let left = pending.pop_front().unwrap();
        let right = pending.pop_front().unwrap();
        // A later range finishes first, then a speculative half needs a
        // further split. There is no room for either until consumption.
        for reply in [over_budget(1, 4..6), over_budget(left.index, 0..2)] {
            splits.offer(&reply);
            buffered.insert(reply.index, reply);
        }
        assert_eq!(refill(&mut splits, &buffered, &mut pending), 0);
        buffered.remove(&0);
        for job in [left, right] {
            assert_eq!(splits.scheduled.remove(&job.units), Some(job.index));
        }
        assert_eq!(refill(&mut splits, &buffered, &mut pending), 2);
        for unit in 0..2 {
            let job = pending.pop_front().unwrap();
            assert_eq!(job.units, [unit]);
            splits.scheduled.remove(&job.units);
        }
        assert_eq!(refill(&mut splits, &buffered, &mut pending), 2);
        assert_eq!(pending[0].units, [4]);
        assert_eq!(pending[1].units, [5]);
        assert!(splits.deferred.is_empty());
    }

    #[test]
    fn distant_splits_leave_slots_for_the_current_range() {
        let mut splits = SplitQueue::default();
        let mut buffered = BTreeMap::new();
        let mut pending = VecDeque::new();
        let mut next = 10;
        for reply in [over_budget(1, 4..8), over_budget(2, 8..12)] {
            splits.offer(&reply);
            buffered.insert(reply.index, reply);
        }
        assert_eq!(
            splits.replenish(&buffered, &mut pending, &mut next, 4, 3),
            2
        );
        let earlier = over_budget(0, 0..4);
        splits.offer(&earlier);
        buffered.insert(0, earlier);
        assert_eq!(
            splits.replenish(&buffered, &mut pending, &mut next, 4, 3),
            2
        );
        assert_eq!(pending[2].units, [0, 1]);
        assert_eq!(pending[3].units, [2, 3]);
        assert_eq!(splits.deferred.first(), Some(&(8, 2)));
    }

    #[test]
    fn pool_restart_requeues_only_unfinished_speculative_halves() {
        let mut splits = SplitQueue::default();
        let mut pending = VecDeque::new();
        let mut next = 10;
        let mut buffered = BTreeMap::new();
        for reply in [over_budget(0, 0..4), over_budget(1, 4..8)] {
            splits.offer(&reply);
            buffered.insert(reply.index, reply);
        }
        assert_eq!(
            splits.replenish(&buffered, &mut pending, &mut next, 4, 7),
            4
        );
        // One worker dies, one reply survives the drain and two jobs
        // were never dispatched. Ordered work must keep its old indices.
        let lost = pending.pop_front().unwrap();
        let done = pending.pop_front().unwrap();
        buffered.insert(done.index, over_budget(done.index, 2..4));
        pending.clear();
        splits.restore(&buffered, &mut pending);
        assert_eq!(pending.len(), 3);
        assert_eq!(pending[0].index, lost.index);
        for request in pending {
            assert_ne!(request.index, done.index);
            assert_eq!(splits.scheduled[&request.units], request.index);
        }
    }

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
                0,
                &[2],
                budget,
                selection,
                None,
                None,
                &units,
                attempt,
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
        let repaired = source.emit_recording(&[2], None, None)?;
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
        max_air_height: 0,
    };
    const EQ_CNSTR: cut::KernelShape = cut::KernelShape {
        padded_cells: 1_643_206_314,
        gkr_leaves: 1 << 33,
        interaction_slots: 4_605_211_952,
        max_air_height: 0,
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
    fn whole_layout_requires_a_complete_shape_at_the_first_fitting_tier() {
        let shape = cut::KernelShape {
            padded_cells: 1,
            gkr_leaves: 1 << 27,
            interaction_slots: (1 << 27) - 1,
            max_air_height: 0,
        };
        let ordinary = Budget {
            rows: 1_000_000,
            memory_mib: Budget::shape_mib(shape),
        };
        assert_eq!(ordinary.memory_mib, Budget::gkr_mib(shape.gkr_leaves));
        let ceiling = Budget {
            rows: 5_000_000,
            memory_mib: 131_072,
        };
        let policy = |ordinary| {
            Some(LayoutPolicy {
                version: LayoutPolicy::VERSION,
                ordinary,
            })
        };
        let select =
            |rows, shape, ordinary| choose_layout(1, false, rows, shape, ceiling, policy(ordinary));
        assert_eq!(
            select(ordinary.rows, shape, ordinary).unwrap(),
            LayoutTier::Ordinary
        );
        assert_eq!(
            select(ordinary.rows + 1, shape, ordinary).unwrap(),
            LayoutTier::Intermediate
        );
        assert_eq!(
            select(
                ordinary.rows,
                shape,
                Budget {
                    memory_mib: ordinary.memory_mib - 1,
                    ..ordinary
                }
            )
            .unwrap(),
            LayoutTier::Intermediate
        );
        assert!(select(ceiling.rows + 1, shape, ordinary)
            .unwrap_err()
            .is::<BudgetLimit>());
        let incomplete = cut::KernelShape {
            interaction_slots: 0,
            ..shape
        };
        assert!(select(ordinary.rows + 1, incomplete, ordinary).is_err());
        let unprovable = cut::KernelShape {
            interaction_slots: Budget::INTERACTION_BOUND,
            ..shape
        };
        assert!(select(ordinary.rows + 1, unprovable, ordinary)
            .unwrap_err()
            .is::<super::super::ProofLimit>());

        let local = Budget {
            rows: 2_000_000,
            memory_mib: 65_536,
        };
        assert_eq!(
            choose_layout(1, false, ordinary.rows + 1, shape, local, policy(ordinary)).unwrap(),
            LayoutTier::Ceiling
        );
    }

    #[test]
    fn large_whole_admission_respects_the_verifiers_air_height_limit() {
        let ceiling = Budget {
            rows: 40_000_000,
            memory_mib: 196_608,
        };
        let policy = Some(LayoutPolicy {
            version: LayoutPolicy::VERSION,
            ordinary: Budget {
                rows: 1_000_000,
                memory_mib: 32_768,
            },
        });
        let mut shape = cut::KernelShape {
            padded_cells: Budget::MAX_AIR_HEIGHT,
            gkr_leaves: 1 << 25,
            interaction_slots: Budget::MAX_AIR_HEIGHT,
            max_air_height: Budget::MAX_AIR_HEIGHT,
        };
        assert_eq!(
            choose_layout(1, false, 20_000_000, shape, ceiling, policy).unwrap(),
            LayoutTier::Ceiling,
        );
        shape.max_air_height *= 2;
        shape.padded_cells *= 2;
        assert!(choose_layout(1, false, 20_000_000, shape, ceiling, policy)
            .unwrap_err()
            .is::<super::super::ProofLimit>());
    }

    #[test]
    fn large_whole_admission_uses_the_explicit_ceiling() {
        let ordinary = Budget {
            rows: 1_000_000,
            memory_mib: 32_768,
        };
        // Shape measured on the Mathlib whole-declaration retry.
        let shape = cut::KernelShape {
            padded_cells: 1_158_229_378,
            interaction_slots: 367_635_488,
            gkr_leaves: 1 << 29,
            ..Default::default()
        };
        for rows in [10_000_000, 20_000_000, 40_000_000] {
            let ceiling = Budget {
                rows,
                memory_mib: 196_608,
            };
            let policy = Some(LayoutPolicy {
                version: LayoutPolicy::VERSION,
                ordinary,
            });
            assert_eq!(
                recording_layout(1, rows, shape, ceiling, policy, Some(196_608)).unwrap(),
                LayoutTier::Ceiling,
            );
            assert!(recording_layout(1, rows + 1, shape, ceiling, policy, None).is_err());
            assert!(recording_layout(1, rows, shape, ceiling, policy, Some(65_536)).is_err());
            assert!(choose_layout(2, false, rows, shape, ceiling, policy).is_err());
            assert!(choose_layout(1, true, rows, shape, ceiling, policy).is_err());
        }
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
            0,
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
                0,
                &[2],
                budget,
                &selection,
                Some(cache),
                Some(&dir),
                &units,
                attempt,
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
    fn impossible_whole_grant_cuts_the_checked_recording() -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut src = Source::new(&export)?;
        let units = units(&src, &Coverage::default())?;
        let run = std::env::temp_dir().join(format!("vlean-cut-grant-{}", std::process::id()));
        std::fs::create_dir(&run)?;
        let cache = pipeline::Candidates::new(&run)?;
        let ceiling = Budget {
            rows: 256,
            memory_mib: 10_240,
        };
        let selection = Selection {
            layout: LayoutPolicy::new(ceiling, Some(12), None)?,
            ..Selection::default()
        };
        for use_checkpoint in [false, true] {
            if use_checkpoint {
                let before = record(
                    &mut src,
                    0,
                    &[2],
                    ceiling,
                    &selection,
                    Some(&cache),
                    Some(&run),
                    &units,
                    Attempt::default(),
                )?;
                assert!(matches!(before.outcome, Outcome::Recorded { rows, .. } if rows > 12));
            }
            let reply = record_with_replay(
                &mut src,
                0,
                &[2],
                ceiling,
                &selection,
                Some(&cache),
                Some(&run),
                &units,
                Attempt {
                    machine_mib: Some(1),
                    ..Attempt::default()
                },
                |cert| {
                    assert!(!use_checkpoint, "the completed witness must be reused");
                    Ok(vlean_refcheck::check(cert)?)
                },
            )?;
            assert_eq!(reply.cached, use_checkpoint);
            assert!(
                matches!(reply.outcome, Outcome::Cut { pieces, .. } if pieces.len() > 1 && pieces.iter().all(|p| p.cost.rows <= 12))
            );
            cache.discard_recording(
                &[2],
                recording_cap(&[2], selection.layout.unwrap().ordinary, &selection),
            );
        }
        std::fs::remove_dir_all(run)?;
        Ok(())
    }

    #[test]
    fn direct_extensions_consume_each_ordered_request_once() {
        let mut next = 0;
        let mut pending = VecDeque::from([Request::new(8, vec![2]), Request::new(9, vec![3])]);
        let mut extended = Request::new(next, vec![0]);
        extended.extended = true;
        OrderedSource::Range.consume(&extended, &mut next, &mut pending);
        assert_eq!(next, 1);
        assert_eq!(pending.front().unwrap().index, 8);
        extended.index = 8;
        OrderedSource::Pending.consume(&extended, &mut next, &mut pending);
        assert_eq!(pending.front().unwrap().index, 9);
        extended.index = 0;
        OrderedSource::Probe.consume(&extended, &mut next, &mut pending);
        assert_eq!(next, 1);
        assert_eq!(pending.front().unwrap().index, 9);
    }

    #[test]
    fn extension_window_leaves_an_ordinary_recorder_and_respects_the_cap() {
        let ordinary = 2796;
        let extended = FIRST_EXTENDED_GRANT_MIB;
        let minimum = pipeline::COORDINATOR_MIB + extended + ordinary;
        let window = |workers, demand, ceiling| {
            extension_window(workers, demand, ordinary, extended, ceiling)
        };
        assert_eq!(window(1, 1, 90_000), (0, 0));
        assert_eq!(window(18, 0, 90_000), (0, 0));
        assert_eq!(window(18, 1, minimum - 1), (0, 0));
        assert_eq!(window(18, 1, minimum), (1, minimum));
        assert_eq!(window(18, 2, 25_600), (1, 25_600));
        assert_eq!(window(18, 4, 90_000), (4, 90_000));
        assert_eq!(window(3, 10, 90_000), (2, minimum + extended));
    }

    #[test]
    fn extended_grant_preserves_the_measured_start_and_actual_max() {
        let link = pipeline::link_mib();
        assert_eq!(extended_grant_mib(13_056, 19_584 + link), 19_584);
        assert_eq!(extended_grant_mib(5_350, 13_056 + link), 13_056);
        assert_eq!(extended_grant_mib(5_350, 15_000 + link), 15_000);
        assert_eq!(extended_grant_mib(17_000, 15_000 + link), 17_000);
        assert_eq!(extended_grant_mib(13_056, 16_000), 16_000);
        assert_eq!(extended_grant_mib(22_000, 28_000), 22_000);
    }

    #[test]
    fn scoped_oom_requires_killed_recorder_and_new_oom_event() {
        let start = Some((1, 1));
        let end = Some((2, 2));
        assert!(confirmed_recorder_oom(Some(libc::SIGKILL), start, end));
        assert!(!confirmed_recorder_oom(
            Some(libc::SIGKILL),
            start,
            Some((1, 2))
        ));
        assert!(!confirmed_recorder_oom(
            Some(libc::SIGKILL),
            start,
            Some((2, 1))
        ));
        assert!(!confirmed_recorder_oom(Some(1 << 8), start, end));
        assert!(!confirmed_recorder_oom(None, start, end));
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
            0,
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
            |_| panic!("a failed emission cannot be replayed"),
        );
        let error = result.err().expect("invalid request must abort planning");
        assert!(format!("{error:#}").contains("duplicate unit index"));
        Ok(())
    }

    #[test]
    fn a_large_singleton_reserves_space_for_its_cut() {
        let budget = Budget {
            rows: 1_000_000,
            memory_mib: 28_000,
        };
        let ordinary = reserve_mib(budget.rows * 65 / 100);
        let cut = recording_reservation(ordinary, budget, budget.rows, true);
        assert_eq!(recording_reservation(ordinary, budget, 1, true), cut);
        assert_eq!(recording_reservation(ordinary, budget, 1, false), ordinary);
        let available = ordinary + cut - 1;
        assert!(cut > ordinary);
        assert!(recording_fits(ordinary, ordinary, available));
        assert!(!recording_fits(ordinary, cut, available));
        assert!(!recording_fits(cut, ordinary, available));
        assert!(recording_fits(0, cut, available));
        assert_eq!(
            ordered_singleton_mib(ordinary, budget, budget.rows, true),
            13_056
        );
        assert_eq!(
            ordered_singleton_mib(ordinary, budget, budget.rows, false),
            pipeline::COORDINATOR_MIB + cut
        );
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
                0,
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
