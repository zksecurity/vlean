use super::cut_jobs::{self, CutPiece, CutQueueStats, CutTiming, PreparedCut};
use super::fork_workers::{
    memory_headroom_mib, send, single_threaded, Completion, Job, ProcessPool, WorkerUsage,
};
use super::{
    checked_boundary, Budget, MeasuredBoundary, PhaseTimer, Selection, Source, Unit, Words, Work,
    WorkerLimit,
};
use eyre::{ensure, eyre, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    time::{Duration, Instant},
};

// A required singleton transport fault causes a fresh serial plan.
#[derive(Debug)]
pub(super) struct WorkerFailure(pub eyre::Report, pub SingletonQueueStats, pub CutQueueStats);

impl std::fmt::Display for WorkerFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:#}", self.0)
    }
}

impl std::error::Error for WorkerFailure {}

const WORKER_FLOOR_MIB: u64 = 256;
const LOOKAHEAD_PER_WORKER: usize = 4;

type Outcome<T> = std::result::Result<T, String>;

pub(super) enum CutReply {
    MissingImports(MeasuredBoundary),
    Finished(MeasuredBoundary, Vec<CutPiece>),
    Rejected(String),
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    id: usize,
    elapsed: Duration,
    usage: WorkerUsage,
    prefix_time: Duration,
    result: ReplyResult,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
enum ReplyResult {
    Recorded(Outcome<MeasuredBoundary>),
    Prepared(MeasuredBoundary),
    CutRejected(String),
    Cut(Outcome<Vec<CutPiece>>),
}

impl super::fork_workers::IndexedReply for Reply {
    fn index(&self) -> usize {
        self.id
    }

    fn terminal(&self) -> bool {
        !matches!(self.result, ReplyResult::Prepared(_))
    }
}

// The shared transport correlates numeric IDs. The low bit distinguishes a
// unit's bounded singleton probe from its optional whole recording and cut.
#[derive(Clone, Copy)]
enum SelectionJob {
    Record(usize),
    Cut(usize),
}

impl SelectionJob {
    fn id(self) -> usize {
        match self {
            Self::Record(index) => 2 * index,
            Self::Cut(index) => 2 * index + 1,
        }
    }

    fn from_id(id: usize) -> Self {
        if id.is_multiple_of(2) {
            Self::Record(id / 2)
        } else {
            Self::Cut(id / 2)
        }
    }

    fn is_cut(self) -> bool {
        matches!(self, Self::Cut(_))
    }
}

#[derive(Default)]
struct ReplyState {
    prepared: Option<MeasuredBoundary>,
    terminal: Option<Result<ReplyResult>>,
    // Parsed pieces already count against measured memory headroom.
    has_pieces: bool,
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
pub struct SingletonQueueStats {
    pub workers: usize,
    pub dispatched: usize,
    pub collected: usize,
    pub used: usize,
    pub discarded: usize,
    pub discarded_faults: usize,
    pub cancelled: usize,
    pub max_in_flight: usize,
    pub coordinator_recordings: usize,
    pub serial_retries: usize,
    pub busy: Duration,
    pub wall: Duration,
    pub recording: Duration,
    pub prefix_time: Duration,
    pub lookahead_idle: Duration,
    pub usage: WorkerUsage,
}

pub(super) struct SingletonWorkers {
    processes: ProcessPool<Reply>,
    candidates: Vec<usize>,
    can_cut: Vec<bool>,
    export_indices: Vec<usize>,
    pending_cuts: BTreeSet<usize>,
    distant_candidates: Vec<usize>,
    prefetched: Option<usize>,
    last_unit: Vec<usize>,
    cursor: usize,
    next: usize,
    budget: Budget,
    record_limit: u64,
    export_private_mib: u64,
    limit: WorkerLimit,
    memory_available: fn() -> Result<u64>,
    stats: SingletonQueueStats,
    cuts: CutQueueStats,
    start: Instant,
    replies: BTreeMap<usize, ReplyState>,
}

pub(super) fn recording_mib(work: Work, cap: u64) -> u64 {
    let bounded = if work.rows == 0 {
        Work::new(cap, cap / 2)
    } else if work.rows > cap {
        Work::new(cap, work.expressions.saturating_mul(cap) / work.rows)
    } else {
        work
    };
    WORKER_FLOOR_MIB + bounded.mib().saturating_sub(Work::default().mib())
}

impl SingletonWorkers {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn start(
        source: &mut Source,
        units: &[Unit],
        budget: Budget,
        selection: &Selection,
        base: &HashSet<Words>,
        limit: WorkerLimit,
        export_private_mib: u64,
        startup: &mut Duration,
    ) -> Option<Self> {
        if selection.first == Some(0) {
            limit.report(1, "selection requests zero units");
            return None;
        }
        let can_cut = units
            .iter()
            .map(|unit| cut_jobs::may_split(unit, source))
            .collect::<Vec<_>>();
        let candidates = units
            .iter()
            .enumerate()
            .filter(|(index, unit)| {
                unit.reason
                    .as_deref()
                    .is_none_or(|reason| can_cut[*index] && cut_jobs::can_retry(reason, selection))
                    && unit.cores.iter().any(|core| !base.contains(core))
                    && (selection.names.is_empty()
                        || unit
                            .entries
                            .iter()
                            .any(|e| selection.names.contains(&e.name)))
            })
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        let distant_candidates = if selection.first.is_none() {
            candidates
                .iter()
                .copied()
                .filter(|&i| units[i].reason.is_some())
                .collect()
        } else {
            Vec::new()
        };
        let mut count = limit.requested.min(candidates.len());
        let mut reason = "candidate count";
        if limit.automatic && count > 1 {
            let headroom = match memory_headroom_mib() {
                Ok(headroom) => headroom,
                Err(error) => {
                    limit.report(1, &format!("cannot read memory headroom: {error}"));
                    return None;
                }
            };
            let slots = (headroom / WORKER_FLOOR_MIB) as usize;
            if slots < count {
                count = slots;
                reason = "available memory for selection workers";
            }
        }
        if count <= 1 {
            limit.report(1, reason);
            return None;
        }

        // The pinned kernel keygen is serial. Share its model before any fork.
        let mut phase = PhaseTimer::start();
        if !super::fork_workers::wait_for_coordinator_threads() {
            limit.report(1, "cannot verify a single-threaded loader");
            return None;
        }
        source.costs(&mut phase);
        if !single_threaded() {
            limit.report(1, "cost-model setup left a multithreaded loader");
            return None;
        }
        source.env.store.separate_input_index();
        let record_limit = cut_jobs::row_limit(selection);
        let processes = match ProcessPool::start_streaming("selection", count, |id, socket| {
            let index = id / 2;
            ensure!(index < units.len(), "invalid selection index {index}");
            let mut phase = PhaseTimer::start();
            let usage = WorkerUsage::read();
            let prefix_time = source.prefix_time;
            let result = match SelectionJob::from_id(id) {
                SelectionJob::Record(_) => ReplyResult::Recorded(
                    checked_boundary(source, units, &[index], budget, &mut phase)
                        .map_err(|e| e.to_string()),
                ),
                SelectionJob::Cut(_) => {
                    unsafe { libc::prctl(libc::PR_SET_NAME, c"vlean-cut".as_ptr()) };
                    let unit = &units[index];
                    let result = match PreparedCut::record(source, unit, record_limit) {
                        Err(error) => ReplyResult::CutRejected(error.to_string()),
                        Ok(prepared) => {
                            send(
                                socket,
                                &Reply {
                                    id,
                                    elapsed: phase.elapsed(),
                                    usage: WorkerUsage::default(),
                                    prefix_time: Duration::ZERO,
                                    result: ReplyResult::Prepared(prepared.boundary.clone()),
                                },
                            )?;
                            ReplyResult::Cut(
                                prepared
                                    .split(source, unit, budget, &mut phase)
                                    .map(|pieces| pieces.into_iter().map(CutPiece::from).collect())
                                    .map_err(|e| e.to_string()),
                            )
                        }
                    };
                    unsafe { libc::prctl(libc::PR_SET_NAME, c"vlean-selection".as_ptr()) };
                    result
                }
            };
            Ok(Reply {
                id,
                elapsed: phase.elapsed(),
                usage: WorkerUsage::read().since(usage),
                prefix_time: source.prefix_time - prefix_time,
                result,
            })
        }) {
            Ok(processes) => processes,
            Err(error) => {
                limit.report(1, &format!("cannot start selection pool: {error:#}"));
                return None;
            }
        };
        let this = Self {
            processes,
            candidates,
            can_cut,
            export_indices: units.iter().map(|unit| unit.index).collect(),
            pending_cuts: BTreeSet::new(),
            distant_candidates,
            prefetched: None,
            last_unit: vec![0; count],
            cursor: 0,
            next: 0,
            budget,
            record_limit,
            export_private_mib,
            limit,
            memory_available: memory_headroom_mib,
            stats: SingletonQueueStats {
                workers: count,
                ..Default::default()
            },
            cuts: CutQueueStats::default(),
            start: Instant::now(),
            replies: BTreeMap::new(),
        };
        if count < limit.requested {
            limit.report(count, reason);
        }
        *startup += phase.elapsed();
        Some(this)
    }

    // The coordinator may skip a unit without waiting for either stage.
    pub(super) fn advance(&mut self, index: usize, units: &[Unit], speculate: bool) {
        self.cursor = index;
        self.next = self
            .next
            .max(self.candidates.partition_point(|&i| i < index));
        if self.prefetched.is_some_and(|i| i < index) {
            self.prefetched = None;
        }
        self.pending_cuts.retain(|&i| i >= index);
        self.collect();
        while self
            .replies
            .first_key_value()
            .is_some_and(|(&id, _)| id / 2 < index)
        {
            let (id, reply) = self.replies.pop_first().unwrap();
            self.discard_fault(id, &reply);
        }
        if speculate {
            self.fill(units);
        }
    }

    fn discard_fault(&mut self, id: usize, state: &ReplyState) {
        if state.terminal.as_ref().is_some_and(Result::is_err) {
            if SelectionJob::from_id(id).is_cut() {
                self.cuts.discarded_faults += 1;
            } else {
                self.stats.discarded_faults += 1;
            }
        }
    }

    fn wait_for(
        &mut self,
        id: usize,
        units: &[Unit],
        ready: impl Fn(&ReplyState) -> bool,
    ) -> Result<()> {
        while !self.replies.get(&id).is_some_and(&ready)
            && self
                .processes
                .workers
                .iter()
                .any(|w| w.job.as_ref().is_some_and(|job| job.index == id))
        {
            // Real recordings can legitimately take many minutes. Detect a
            // kernel-stopped process without setting a deadline on computation.
            let frontier = self.candidates.partition_point(|&i| i < self.cursor);
            let horizon = (frontier + self.processes.workers.len() * LOOKAHEAD_PER_WORKER)
                .min(self.candidates.len());
            let idle = if self.next >= horizon && horizon < self.candidates.len() {
                self.processes
                    .workers
                    .iter()
                    .filter(|w| w.job.is_none() && w.dispatch.is_some())
                    .count()
            } else {
                0
            };
            let wait = Instant::now();
            let event = self.processes.complete.recv_timeout(Duration::from_secs(2));
            self.stats.lookahead_idle += wait.elapsed() * idle as u32;
            let event = match event {
                Ok(event) => event,
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    let stopped = self
                        .processes
                        .workers
                        .iter()
                        .enumerate()
                        .find(|(_, worker)| {
                            worker.job.as_ref().is_some_and(|job| job.index == id)
                                && worker.is_stopped()
                        });
                    let Some((slot, _)) = stopped else { continue };
                    Completion {
                        slot,
                        index: id,
                        end: Instant::now(),
                        reply: Err(eyre!("selection worker stopped during required job {id}")),
                    }
                }
                Err(error) => return Err(error.into()),
            };
            self.completed(event);
            self.collect();
            if !self
                .replies
                .get(&id)
                .and_then(|r| r.terminal.as_ref())
                .is_some_and(Result::is_err)
            {
                self.fill(units);
            }
        }
        Ok(())
    }

    pub(super) fn record(
        &mut self,
        index: usize,
        units: &[Unit],
    ) -> Result<Option<Result<MeasuredBoundary>>> {
        let id = SelectionJob::Record(index).id();
        let result = self
            .wait_for(id, units, |state| state.terminal.is_some())
            .and_then(
                |()| match self.replies.remove(&id).and_then(|state| state.terminal) {
                    Some(result) => result.map(Some),
                    None => Ok(None),
                },
            );
        match result {
            Ok(Some(ReplyResult::Recorded(result))) => {
                self.stats.used += 1;
                Ok(Some(result.map_err(eyre::Report::msg)))
            }
            Ok(None) => {
                self.stats.coordinator_recordings += 1;
                Ok(None)
            }
            Ok(Some(_)) => unreachable!("recording reply validated at receipt"),
            Err(error) => {
                let (singletons, cuts) = self.stop();
                Err(WorkerFailure(error, singletons, cuts).into())
            }
        }
    }

    pub(super) fn cut(
        &mut self,
        index: usize,
        units: &[Unit],
        available: &HashSet<Words>,
    ) -> Result<Option<CutReply>> {
        let id = SelectionJob::Cut(index).id();
        self.pending_cuts.remove(&index);
        self.wait_for(id, units, |state| {
            state.prepared.is_some() || state.terminal.is_some()
        })?;
        if let Some(boundary) = self.replies.get_mut(&id).and_then(|s| s.prepared.take()) {
            if boundary.0.iter().any(|core| !available.contains(core)) {
                // Leave the worker running under its reservation. A late fault,
                // partial reply or slow split has no bearing on this unit.
                if let Some(state) = self.replies.remove(&id) {
                    self.discard_fault(id, &state);
                }
                return Ok(Some(CutReply::MissingImports(boundary)));
            }
            self.wait_for(id, units, |state| state.terminal.is_some())?;
            let result = self
                .replies
                .remove(&id)
                .and_then(|state| state.terminal)
                .ok_or_else(|| eyre!("missing terminal reply for cut {index}"))??;
            let ReplyResult::Cut(pieces) = result else {
                return Err(eyre!("unexpected terminal reply for cut {index}"));
            };
            self.mark_cut_used(index);
            return Ok(Some(match pieces {
                Ok(pieces) => CutReply::Finished(boundary, pieces),
                Err(error) => CutReply::Rejected(error),
            }));
        }
        if let Some(result) = self.replies.remove(&id).and_then(|state| state.terminal) {
            let ReplyResult::CutRejected(error) = result? else {
                return Err(eyre!("cut {index} completed without recording metadata"));
            };
            self.mark_cut_used(index);
            return Ok(Some(CutReply::Rejected(error)));
        }
        Ok(None)
    }

    fn mark_cut_used(&mut self, index: usize) {
        self.cuts.used += 1;
        let unit = self.export_indices[index];
        if let Some(timing) = self
            .cuts
            .cuts
            .iter_mut()
            .rev()
            .find(|timing| timing.unit == unit)
        {
            timing.used = true;
        }
    }

    pub(super) fn note_cut_retry(&mut self) {
        self.cuts.serial_retries += 1;
    }

    fn collect(&mut self) {
        while let Ok(completion) = self.processes.complete.try_recv() {
            self.completed(completion);
        }
    }

    fn completed(&mut self, event: Completion<Reply>) {
        let worker = &mut self.processes.workers[event.slot];
        let Some(job) = worker.job.as_ref() else {
            return; // The coordinator reclaimed this worker after the bridge sent the event.
        };
        debug_assert_eq!(job.index, event.index);
        let id = event.index;
        let index = id / 2;
        let cut = SelectionJob::from_id(id).is_cut();
        if let Ok(Reply {
            result: ReplyResult::Prepared(boundary),
            ..
        }) = &event.reply
        {
            if cut {
                if index >= self.cursor {
                    self.replies.entry(id).or_default().prepared = Some(boundary.clone());
                }
                return;
            }
        }
        let job = worker.job.take().unwrap();
        let occupied = event.end.saturating_duration_since(job.start);
        if cut {
            self.cuts.busy += occupied;
        } else {
            self.stats.busy += occupied;
        }
        let result = event.reply.and_then(|reply| {
            ensure!(
                matches!(
                    (cut, &reply.result),
                    (true, ReplyResult::Cut(_) | ReplyResult::CutRejected(_))
                        | (false, ReplyResult::Recorded(_))
                ),
                "unexpected reply for selection job {id}"
            );
            if cut {
                self.cuts.recording += reply.elapsed;
                self.cuts.usage.add(reply.usage);
                self.cuts.cuts.push(CutTiming {
                    unit: self.export_indices[index],
                    elapsed: reply.elapsed,
                    worker: true,
                    used: false,
                });
            } else {
                self.stats.collected += 1;
                self.stats.recording += reply.elapsed;
                self.stats.usage.add(reply.usage);
                self.stats.prefix_time += reply.prefix_time;
            }
            Ok(reply.result)
        });
        if let Err(error) = &result {
            // A speculative fault retires the slot. Shutdown reaps it.
            worker.terminate();
            self.report_retirement(&format!("lost worker on job {id}: {error:#}"));
        }
        if index < self.cursor {
            self.discard_fault(
                id,
                &ReplyState {
                    terminal: Some(result),
                    ..Default::default()
                },
            );
            return;
        }
        if !cut
            && self.can_cut[index]
            && matches!(&result,
                Ok(ReplyResult::Recorded(Err(e))) if cut_jobs::needs_cut(e)
            )
        {
            self.pending_cuts.insert(index);
        }
        let state = self.replies.entry(id).or_default();
        if matches!(&result, Ok(ReplyResult::Cut(Ok(_)))) {
            state.has_pieces = true;
        }
        state.terminal = Some(result);
    }

    fn fill(&mut self, units: &[Unit]) {
        let beginning = self.candidates.partition_point(|&i| i < self.cursor);
        let last_slot = self.processes.workers.len().saturating_sub(1);
        let horizon = beginning
            .saturating_add(
                self.processes
                    .workers
                    .len()
                    .saturating_mul(LOOKAHEAD_PER_WORKER),
            )
            .min(self.candidates.len());
        let near = self.candidates.get(horizon).copied().unwrap_or(units.len());
        let distant_candidate = self
            .distant_candidates
            .get(self.distant_candidates.partition_point(|&i| i < near))
            .copied();
        if self.next >= horizon && self.pending_cuts.is_empty() && distant_candidate.is_none() {
            return;
        }
        let mut reserved = self.reserved();
        let mut live = self
            .processes
            .workers
            .iter()
            .filter(|worker| worker.dispatch.is_some())
            .count();
        let mut memory = None;
        let mut in_flight = self
            .processes
            .workers
            .iter()
            .filter(|w| w.job.is_some())
            .count();
        let mut cuts_in_flight = self
            .processes
            .workers
            .iter()
            .filter(|w| {
                w.job
                    .as_ref()
                    .is_some_and(|job| SelectionJob::from_id(job.index).is_cut())
            })
            .count();
        let recording_cap = self.budget.recording_limit();
        for (slot, worker) in self.processes.workers.iter_mut().enumerate() {
            let Some(dispatch) = worker.dispatch.as_ref().filter(|_| worker.job.is_none()) else {
                continue;
            };
            if self.next < horizon && self.prefetched == Some(self.candidates[self.next]) {
                self.next += 1;
                self.prefetched = None;
            }
            let distant_slot = slot == last_slot && slot != 0 && self.next >= horizon;
            let record = if self.next < horizon {
                Some(self.candidates[self.next])
            } else {
                distant_candidate.filter(|_| distant_slot && self.prefetched.is_none())
            };
            let choices = self
                .pending_cuts
                .iter()
                .copied()
                .take_while(|&index| index < near || distant_slot)
                .map(SelectionJob::Cut)
                .chain(record.map(SelectionJob::Record));
            let mut admitted = None;
            for job in choices {
                let (index, mut mib) = match job {
                    SelectionJob::Cut(i) => (
                        i,
                        cut_jobs::cut_mib(units[i].work, self.record_limit, self.budget),
                    ),
                    SelectionJob::Record(i) => (i, recording_mib(units[i].work, recording_cap)),
                };
                let distant = index >= near;
                if index < self.last_unit[slot] {
                    // Rewinding the native prefix may copy the export's pages.
                    mib = mib.saturating_add(self.export_private_mib);
                }
                if self.limit.automatic
                    || job.is_cut()
                    || distant
                    || cuts_in_flight != 0
                    || self.replies.values().any(|r| r.has_pieces)
                {
                    let headroom =
                        *memory.get_or_insert_with(|| (self.memory_available)().unwrap_or(0));
                    if distant && mib > headroom / 4 {
                        continue;
                    }
                    if reserved.saturating_add(mib) > headroom {
                        // A pending oversized job may be too large for this
                        // pool. Keep sending ordinary probes before its turn.
                        continue;
                    }
                }
                admitted = Some((job, index, mib, distant));
                break;
            }
            let Some((job, index, mib, distant)) = admitted else {
                continue;
            };
            if job.is_cut() {
                self.pending_cuts.remove(&index);
            } else if distant {
                self.prefetched = Some(index);
            } else {
                self.next += 1;
            }
            let id = job.id();
            let start = Instant::now();
            if dispatch.send(id).is_err() {
                // The request never reached this worker. The coordinator
                // can do it inline if ordered selection asks for it.
                worker.terminate();
                live -= 1;
                self.limit
                    .report_for("selection", live, "worker dispatch failed");
                continue;
            }
            worker.job = Some(Job {
                index: id,
                mib,
                start,
            });
            self.last_unit[slot] = index;
            if job.is_cut() {
                self.cuts.dispatched += 1;
                self.cuts.distant_dispatched += usize::from(distant);
                cuts_in_flight += 1;
            } else {
                self.stats.dispatched += 1;
            }
            in_flight += 1;
            reserved = reserved.saturating_add(mib);
        }
        self.stats.max_in_flight = self.stats.max_in_flight.max(in_flight - cuts_in_flight);
        self.cuts.max_in_flight = self.cuts.max_in_flight.max(cuts_in_flight);
    }

    fn reserved(&self) -> u64 {
        self.processes
            .workers
            .iter()
            .filter_map(|w| w.job.as_ref().map(|job| job.mib))
            .fold(0, u64::saturating_add)
    }

    // While ordered selection runs a cut here, it cannot dispatch more jobs.
    // Wait for healthy workers to release their scratch and keep the slots.
    pub(super) fn reserve_for_coordinator(&mut self, reserve: u64, cut: bool) -> bool {
        self.collect();
        let sharing_cut = self.processes.workers.iter().any(|w| {
            w.job
                .as_ref()
                .is_some_and(|job| SelectionJob::from_id(job.index).is_cut())
        });
        if !self.limit.automatic
            && !cut
            && !sharing_cut
            && !self.replies.values().any(|r| r.has_pieces)
        {
            return false;
        }
        let headroom = (self.memory_available)().unwrap_or(0);
        if self.reserved().saturating_add(reserve) <= headroom {
            return cut && self.reserved() == 0;
        }

        if cut {
            // A skipped job cannot delay a required cut. Other in-flight jobs
            // may still have useful results, so drain them without refilling.
            self.retire_jobs(|worker, cursor| {
                worker
                    .job
                    .as_ref()
                    .is_some_and(|job| job.index / 2 < cursor)
            });
            self.drain_for_cut();
        } else {
            // Reclaim only as much speculative work as the recorder requires.
            while self.reserved().saturating_add(reserve) > (self.memory_available)().unwrap_or(0) {
                let Some(slot) = self
                    .processes
                    .workers
                    .iter()
                    .enumerate()
                    .filter(|(_, w)| w.job.is_some())
                    .max_by_key(|(_, w)| {
                        let id = w.job.as_ref().unwrap().index;
                        (
                            id / 2 < self.cursor,
                            self.prefetched == Some(id / 2),
                            !SelectionJob::from_id(id).is_cut(),
                            id,
                        )
                    })
                    .map(|(slot, _)| slot)
                else {
                    break;
                };
                self.cancel_job(slot);
            }
        }

        // Kept results have no running reservation. Recheck actual available
        // memory after dropping each payload, starting with the furthest unit.
        while reserve > (self.memory_available)().unwrap_or(0) {
            let Some((&id, _)) = self
                .replies
                .iter()
                .rev()
                .find(|(_, reply)| reply.has_pieces)
            else {
                break;
            };
            self.replies.remove(&id);
        }
        cut
    }

    fn drain_for_cut(&mut self) {
        let mut checked = Instant::now();
        let deadline = checked + Duration::from_secs(120);
        while self
            .processes
            .workers
            .iter()
            .any(|worker| worker.job.is_some())
        {
            match self.processes.complete.recv_timeout(Duration::from_secs(2)) {
                Ok(event) => self.completed(event),
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                Err(_) => break,
            }
            if checked.elapsed() >= Duration::from_secs(2) {
                self.retire_jobs(|worker, _| worker.job.is_some() && worker.is_stopped());
                checked = Instant::now();
            }
            if Instant::now() >= deadline {
                // A stuck speculative probe must not hold an ordered cut forever.
                self.retire_jobs(|worker, _| worker.job.is_some());
            }
        }
    }

    fn retire_jobs(&mut self, retire: impl Fn(&super::fork_workers::Worker, usize) -> bool) {
        for slot in 0..self.processes.workers.len() {
            if retire(&self.processes.workers[slot], self.cursor) {
                self.cancel_job(slot);
            }
        }
    }

    fn cancel_job(&mut self, slot: usize) {
        let worker = &mut self.processes.workers[slot];
        let job = worker.job.take().expect("cancel active job");
        self.replies.remove(&job.index);
        if SelectionJob::from_id(job.index).is_cut() {
            self.cuts.busy += job.start.elapsed();
            self.cuts.cancelled += 1;
        } else {
            self.stats.busy += job.start.elapsed();
            self.stats.cancelled += 1;
        }
        worker.terminate();
        worker.reap();
        self.report_retirement("reclaimed speculative worker for coordinator work");
    }

    fn report_retirement(&self, reason: &str) {
        let live = self
            .processes
            .workers
            .iter()
            .filter(|worker| worker.dispatch.is_some())
            .count();
        self.limit.report_for("selection", live, reason);
    }

    pub(super) fn stop(&mut self) -> (SingletonQueueStats, CutQueueStats) {
        self.collect();
        for worker in &mut self.processes.workers {
            if let Some(job) = worker.job.take() {
                if SelectionJob::from_id(job.index).is_cut() {
                    self.cuts.busy += job.start.elapsed();
                    self.cuts.cancelled += 1;
                } else {
                    self.stats.busy += job.start.elapsed();
                    self.stats.cancelled += 1;
                }
            }
        }
        self.processes.stop();
        for (id, result) in std::mem::take(&mut self.replies) {
            self.discard_fault(id, &result);
        }
        self.stats.wall = self.start.elapsed();
        self.stats.discarded = self.stats.dispatched - self.stats.used;
        self.cuts.discarded = self.cuts.dispatched - self.cuts.used;
        // Drop calls stop again, so reset both sides of the counters together.
        (
            std::mem::take(&mut self.stats),
            std::mem::take(&mut self.cuts),
        )
    }
}

impl Drop for SingletonWorkers {
    fn drop(&mut self) {
        self.stop();
    }
}
#[cfg(test)]
mod tests {
    use super::super::fork_workers::{receive, send, Worker};
    use super::*;
    use eyre::WrapErr;
    use std::{
        io::{BufReader, Write},
        os::unix::net::UnixStream,
        sync::mpsc,
        thread,
    };

    fn socket_pool(
        count: usize,
    ) -> Result<(SingletonWorkers, Vec<BufReader<UnixStream>>, [Unit; 2])> {
        let (complete, receiver) = mpsc::channel();
        let mut pool = SingletonWorkers {
            processes: ProcessPool {
                workers: Vec::new(),
                complete: receiver,
            },
            candidates: vec![0, 1],
            can_cut: vec![false; 2],
            export_indices: vec![0, 1],
            pending_cuts: BTreeSet::new(),
            distant_candidates: Vec::new(),
            prefetched: None,
            last_unit: vec![0; count],
            budget: Budget {
                rows: 12,
                memory_mib: 10240,
            },
            record_limit: 100,
            export_private_mib: 0,
            cursor: 0,
            next: 0,
            limit: WorkerLimit {
                requested: count,
                automatic: false,
            },
            memory_available: || Ok(u64::MAX),
            cuts: CutQueueStats::default(),
            stats: SingletonQueueStats {
                workers: count,
                ..Default::default()
            },
            start: Instant::now(),
            replies: BTreeMap::new(),
        };
        let mut endpoints = Vec::new();
        for slot in 0..count {
            let (socket, endpoint) = UnixStream::pair()?;
            endpoint.set_read_timeout(Some(Duration::from_secs(5)))?;
            pool.processes.workers.push(Worker {
                pid: None,
                socket,
                dispatch: None,
                bridge: None,
                job: None,
            });
            pool.processes.workers[slot].bridge("singleton", slot, complete.clone())?;
            endpoints.push(BufReader::new(endpoint));
        }
        let units = std::array::from_fn(|index| Unit {
            index,
            entries: vec![],
            cores: vec![],
            deps: vec![],
            work: Work::default(),
            reason: None,
        });
        Ok((pool, endpoints, units))
    }

    fn reply(socket: &UnixStream, index: usize) -> Result<()> {
        send(
            socket,
            &Reply {
                id: SelectionJob::Record(index).id(),
                elapsed: Duration::from_millis(1),
                usage: WorkerUsage::default(),
                prefix_time: Duration::ZERO,
                result: ReplyResult::Recorded(Ok((vec![], Work::default()))),
            },
        )
    }

    #[test]
    fn skipped_partial_frame_does_not_block_other_work_or_cleanup() -> Result<()> {
        for count in [1, 2] {
            let (completed, done) = mpsc::channel();
            thread::spawn(move || {
                let result: Result<()> = (|| {
                    let (mut pool, mut sockets, units) = socket_pool(count)?;
                    pool.advance(0, &units, true);
                    assert_eq!(receive::<usize>(&mut sockets[0])?, Some(0));
                    // The skipped worker sends a header, then never sends a
                    // payload or closes the socket. The bridge blocks in read.
                    sockets[0].get_ref().write_all(&100u64.to_le_bytes())?;
                    if count == 2 {
                        assert_eq!(
                            receive::<usize>(&mut sockets[1])?,
                            Some(SelectionJob::Record(1).id())
                        );
                        reply(sockets[1].get_ref(), 1)?;
                    }
                    pool.advance(1, &units, true);
                    assert_eq!(pool.record(1, &units)?.is_some(), count == 2);
                    let (stats, _) = pool.stop();
                    assert_eq!(stats.discarded, 1);
                    assert_eq!(stats.cancelled, 1);
                    assert_eq!(stats.coordinator_recordings, usize::from(count == 1));
                    Ok(())
                })();
                let _ = completed.send(result);
            });
            done.recv_timeout(Duration::from_secs(8))
                .wrap_err("waited for a skipped job")??;
        }
        Ok(())
    }

    #[test]
    fn jobs_above_the_memory_allowance_go_to_the_coordinator() -> Result<()> {
        let (mut pool, _, units) = socket_pool(2)?;
        pool.limit.automatic = true;
        pool.memory_available = || Ok(WORKER_FLOOR_MIB - 1);
        pool.advance(0, &units, true);
        assert!(pool.record(0, &units)?.is_none());
        let (stats, _) = pool.stop();
        assert_eq!(stats.dispatched, 0);
        assert_eq!(stats.coordinator_recordings, 1);
        Ok(())
    }

    fn cut_frame(socket: &UnixStream, index: usize, result: ReplyResult) -> Result<()> {
        send(
            socket,
            &Reply {
                id: SelectionJob::Cut(index).id(),
                elapsed: Duration::from_millis(1),
                usage: WorkerUsage::default(),
                prefix_time: Duration::ZERO,
                result,
            },
        )
    }

    #[test]
    fn a_spare_slot_can_cut_beyond_the_singleton_lookahead() -> Result<()> {
        let (mut pool, mut sockets, _) = socket_pool(2)?;
        let near = 2 * LOOKAHEAD_PER_WORKER;
        let far = near + 1;
        let units = (0..=far)
            .map(|index| Unit {
                index,
                entries: vec![],
                cores: vec![],
                deps: vec![],
                work: Work::new(20, 10),
                reason: None,
            })
            .collect::<Vec<_>>();
        pool.candidates = (0..=far).collect();
        pool.can_cut = vec![true; far + 1];
        pool.export_indices = (0..=far).collect();
        pool.distant_candidates = vec![far];
        pool.next = near; // The ordinary two-worker lookahead is already assigned.
        pool.fill(&units);
        assert!(pool.processes.workers[0].job.is_none());
        let far_record = SelectionJob::Record(far).id();
        assert_eq!(receive::<usize>(&mut sockets[1])?, Some(far_record));
        send(
            sockets[1].get_ref(),
            &Reply {
                id: far_record,
                elapsed: Duration::from_millis(1),
                usage: WorkerUsage::default(),
                prefix_time: Duration::ZERO,
                result: ReplyResult::Recorded(Err("over budget".into())),
            },
        )?;
        let event = pool
            .processes
            .complete
            .recv_timeout(Duration::from_secs(5))?;
        pool.completed(event);
        pool.fill(&units);
        assert_eq!(
            receive::<usize>(&mut sockets[1])?,
            Some(SelectionJob::Cut(far).id())
        );
        pool.advance(2, &units, true);
        assert_eq!(
            receive::<usize>(&mut sockets[0])?,
            Some(SelectionJob::Record(near).id())
        );
        reply(sockets[0].get_ref(), near)?;
        assert!(pool.record(near, &units)?.unwrap().is_ok());
        assert!(
            matches!(pool.record(far, &units)?, Some(Err(error)) if error.to_string() == "over budget")
        );
        let (records, cuts) = pool.stop();
        assert_eq!(records.dispatched, 2);
        assert_eq!(cuts.distant_dispatched, 1);
        Ok(())
    }

    #[test]
    fn cuts_and_recordings_share_the_memory_limit() -> Result<()> {
        let (mut pool, mut sockets, units) = socket_pool(2)?;
        pool.memory_available = || Ok(400);
        pool.next = 2;
        pool.pending_cuts.extend([0, 1]);
        pool.fill(&units);
        assert_eq!(
            receive::<usize>(&mut sockets[0])?,
            Some(SelectionJob::Cut(0).id())
        );
        assert!(pool.processes.workers[1].job.is_none());
        // A singleton would also exceed the same limit while cut zero runs.
        pool.pending_cuts.clear();
        pool.next = 1;
        pool.fill(&units);
        assert!(pool.processes.workers[1].job.is_none());
        pool.next = 2;
        pool.pending_cuts.insert(1);
        cut_frame(
            sockets[0].get_ref(),
            0,
            ReplyResult::CutRejected("stop".into()),
        )?;
        assert!(matches!(
            pool.cut(0, &units, &HashSet::new())?,
            Some(CutReply::Rejected(_))
        ));
        assert_eq!(
            receive::<usize>(&mut sockets[0])?,
            Some(SelectionJob::Cut(1).id())
        );
        assert_eq!(pool.stop().1.max_in_flight, 1);
        Ok(())
    }

    #[test]
    fn a_later_cut_can_fit_while_an_earlier_cut_waits() -> Result<()> {
        let (mut pool, mut sockets, mut units) = socket_pool(2)?;
        pool.memory_available = || Ok(400);
        pool.record_limit = 100_000;
        units[0].work = Work::new(100_000, 30_000);
        units[1].work = Work::new(20, 10);
        pool.next = 2;
        pool.pending_cuts.extend([0, 1]);
        pool.fill(&units);
        assert_eq!(
            receive::<usize>(&mut sockets[0])?,
            Some(SelectionJob::Cut(1).id())
        );
        assert!(pool.pending_cuts.contains(&0));
        Ok(())
    }

    #[test]
    fn an_exclusive_cut_drains_healthy_workers_without_retiring_them() -> Result<()> {
        let (mut pool, mut sockets, units) = socket_pool(2)?;
        pool.memory_available = || Ok(400);
        pool.advance(0, &units, true);
        for (index, socket) in sockets.iter_mut().enumerate() {
            assert_eq!(
                receive::<usize>(socket)?,
                Some(SelectionJob::Record(index).id())
            );
            reply(socket.get_ref(), index)?;
        }
        assert!(pool.reserve_for_coordinator(800, true));
        assert!(pool
            .processes
            .workers
            .iter()
            .all(|worker| worker.dispatch.is_some() && worker.job.is_none()));
        assert!(pool.record(0, &units)?.unwrap().is_ok());
        assert!(pool.record(1, &units)?.unwrap().is_ok());
        assert_eq!(pool.stop().0.cancelled, 0);
        Ok(())
    }

    #[test]
    fn a_cut_above_headroom_leaves_the_worker_free_to_record() -> Result<()> {
        let (mut pool, mut sockets, mut units) = socket_pool(2)?;
        pool.memory_available = || Ok(400);
        pool.record_limit = 100_000;
        units[0].work = Work::new(100_000, 30_000);
        pool.next = 1;
        pool.pending_cuts.insert(0);
        pool.fill(&units);
        assert_eq!(
            receive::<usize>(&mut sockets[0])?,
            Some(SelectionJob::Record(1).id())
        );
        assert!(pool.pending_cuts.contains(&0));
        Ok(())
    }

    #[test]
    fn reclaim_drops_prepared_imports_and_preserves_idle_workers() -> Result<()> {
        let (mut pool, mut sockets, units) = socket_pool(2)?;
        pool.memory_available = || Ok(400);
        pool.next = 2;
        pool.pending_cuts.insert(0);
        pool.fill(&units);
        assert_eq!(
            receive::<usize>(&mut sockets[0])?,
            Some(SelectionJob::Cut(0).id())
        );
        cut_frame(
            sockets[0].get_ref(),
            0,
            ReplyResult::Prepared((vec![], Work::default())),
        )?;
        let event = pool
            .processes
            .complete
            .recv_timeout(Duration::from_secs(5))?;
        pool.completed(event);
        pool.reserve_for_coordinator(800, false);
        assert!(pool.processes.workers[1].dispatch.is_some());
        assert!(pool.cut(0, &units, &HashSet::new())?.is_none());
        let (_, cuts) = pool.stop();
        assert_eq!(cuts.cancelled, 1);
        assert_eq!(cuts.discarded_faults, 0);
        Ok(())
    }

    #[test]
    fn unavailable_import_does_not_wait_for_the_cut_payload() -> Result<()> {
        let (completed, done) = mpsc::channel();
        thread::spawn(move || {
            let result: Result<()> = (|| {
                let (mut pool, mut sockets, units) = socket_pool(2)?;
                pool.next = 2;
                pool.pending_cuts.insert(0);
                pool.fill(&units);
                assert_eq!(
                    receive::<usize>(&mut sockets[0])?,
                    Some(SelectionJob::Cut(0).id())
                );
                cut_frame(
                    sockets[0].get_ref(),
                    0,
                    ReplyResult::Prepared((vec![[1; 8]], Work::default())),
                )?;
                sockets[0].get_ref().write_all(&100u64.to_le_bytes())?;
                assert!(matches!(
                    pool.cut(0, &units, &HashSet::new())?,
                    Some(CutReply::MissingImports(_))
                ));
                let (_, stats) = pool.stop();
                assert_eq!(stats.discarded, 1);
                assert_eq!(stats.cancelled, 1);
                Ok(())
            })();
            let _ = completed.send(result);
        });
        done.recv_timeout(Duration::from_secs(8))
            .wrap_err("waited for an unused cut")??;
        Ok(())
    }

    #[test]
    fn malformed_cut_payload_matters_only_if_imports_are_available() -> Result<()> {
        for available in [HashSet::new(), HashSet::from([[1; 8]])] {
            let (mut pool, mut sockets, units) = socket_pool(1)?;
            pool.next = 2;
            pool.pending_cuts.insert(0);
            pool.fill(&units);
            assert_eq!(
                receive::<usize>(&mut sockets[0])?,
                Some(SelectionJob::Cut(0).id())
            );
            cut_frame(
                sockets[0].get_ref(),
                0,
                ReplyResult::Prepared((vec![[1; 8]], Work::default())),
            )?;
            send(sockets[0].get_ref(), &serde_json::json!({"unexpected": 0}))?;
            // Collect both bridge events so the malformed reply is present even
            // when the coordinator asks only for the imports.
            for _ in 0..2 {
                let event = pool
                    .processes
                    .complete
                    .recv_timeout(Duration::from_secs(5))?;
                pool.completed(event);
            }
            let result = pool.cut(0, &units, &available);
            if available.is_empty() {
                assert!(matches!(result?, Some(CutReply::MissingImports(_))));
                assert_eq!(pool.stop().1.discarded_faults, 1);
            } else {
                assert!(result.is_err());
                assert_eq!(pool.stop().1.used, 0);
            }
        }
        Ok(())
    }

    #[test]
    fn malformed_reply_matters_only_if_requested() -> Result<()> {
        for (count, needed) in [(1, true), (2, true), (4, true), (2, false), (4, false)] {
            for wrong_index in [false, true] {
                let (mut pool, mut sockets, units) = socket_pool(count)?;
                pool.advance(0, &units, true);
                assert_eq!(receive::<usize>(&mut sockets[0])?, Some(0));
                if wrong_index {
                    reply(sockets[0].get_ref(), 9)?;
                } else {
                    send(sockets[0].get_ref(), &serde_json::json!({"unexpected": 0}))?;
                }
                let event = pool
                    .processes
                    .complete
                    .recv_timeout(Duration::from_secs(5))?;
                assert!(event.reply.is_err());
                pool.completed(event);
                if needed {
                    let Err(error) = pool.record(0, &units) else {
                        eyre::bail!("accepted a malformed reply for a required recording");
                    };
                    assert!(error.is::<WorkerFailure>(), "{error:#}");
                } else {
                    assert_eq!(
                        receive::<usize>(&mut sockets[1])?,
                        Some(SelectionJob::Record(1).id())
                    );
                    reply(sockets[1].get_ref(), 1)?;
                    pool.advance(1, &units, true);
                    assert!(pool.record(1, &units)?.unwrap().is_ok());
                    assert_eq!(pool.stop().0.discarded_faults, 1);
                }
            }
        }
        Ok(())
    }
}
