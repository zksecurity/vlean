//! Plan several consecutive batches at the same time, also within one partition.
//!
//! The first candidate of a batch usually is the batch, so the batch after it can be planned from
//! the end of that candidate as soon as the end is selected. Only the planner decides: it admits
//! candidates in order, and takes one only if serial planning would try the same one. When a cut
//! ends elsewhere, everything planned after it is discarded.
use super::*;
use std::{collections::VecDeque, sync::OnceLock, thread::ScopedJoinHandle};

/// How often to look for a selected end, or a new partition, while the planner waits.
const POLL: Duration = Duration::from_millis(20);

/// How to select the first candidate from some unit.
#[derive(Clone, Copy)]
struct Guess {
    /// Rows that should fit.
    target: u64,
    /// Whether `target` comes from a measured batch.
    calibrated: bool,
    /// Whether serial planning starts at this unit with this target.
    sure: bool,
}

/// The first candidate from `start`, planned on its own thread.
struct Slot<'s> {
    start: usize,
    sure: bool,
    /// Where the next slot starts. Set once it is selected, unless the guess is too poor.
    end: Arc<OnceLock<usize>>,
    cancelled: Arc<AtomicBool>,
    thread: Option<ScopedJoinHandle<'s, Result<Option<First>>>>,
    result: Option<Result<Option<First>>>,
}

impl<'s> Slot<'s> {
    fn open<'i: 's>(
        scope: &'s Scope<'s, 'i>,
        inputs: Inputs<'i>,
        start: usize,
        guess: Guess,
    ) -> Result<Self> {
        let end = Arc::new(OnceLock::new());
        let cancelled = Arc::new(AtomicBool::new(false));
        let (selected, stop) = (end.clone(), cancelled.clone());
        let thread = thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, move || {
                prepare(inputs, start, guess, &selected, &stop)
            })?;
        Ok(Self {
            start,
            sure: guess.sure,
            end,
            cancelled,
            thread: Some(thread),
            result: None,
        })
    }

    fn cancel(&self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }

    /// Nothing runs after this. Only the packed rows are left.
    fn wait(&mut self) {
        if let Some(thread) = self.thread.take() {
            self.result = Some(
                thread
                    .join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
            );
        }
    }

    fn finish(mut self) -> Result<Option<First>> {
        self.wait();
        self.result.take().ok_or_eyre("a slot has no result")?
    }

    /// Host memory of this slot, where a running one needs `lane`. As for a finished
    /// [`Lane`], half of it covers the packed rows.
    fn reservation(&mut self, lane: u64) -> u64 {
        if self.thread.as_ref().is_some_and(|t| !t.is_finished()) {
            return lane;
        }
        self.wait();
        match &self.result {
            Some(Ok(Some(_))) => lane / 2,
            _ => 0,
        }
    }
}

/// The scope still joins the thread. It stops before its next step.
impl Drop for Slot<'_> {
    fn drop(&mut self) {
        self.cancel();
    }
}

/// A slot that is not sure gives up if its target alone ends it within a partition. The next
/// measurement changes the target, so that end is almost never the one of serial planning.
fn prepare(
    inputs: Inputs<'_>,
    start: usize,
    guess: Guess,
    end: &OnceLock<usize>,
    cancelled: &AtomicBool,
) -> Result<Option<First>> {
    if cancelled.load(Ordering::Relaxed) {
        return Ok(None);
    }
    let mut selection = Selection::initial(inputs, start, guess.target)?;
    let whole = selection.end == selection.rows.end;
    let likely = selection.predicted.is_some() || (guess.calibrated && (guess.sure || whole));
    if cancelled.load(Ordering::Relaxed) || !(likely || guess.sure) {
        return Ok(None);
    }
    if likely {
        let _ = end.set(selection.end);
    }
    let units = start..selection.end;
    let candidate = Candidate::assemble(inputs, units, &mut selection.phases);
    Ok(Some(First {
        selection,
        candidate,
    }))
}

/// Continue the search with the current `target`. Returns whether serial planning selects the same
/// candidate with it. A forecast does not depend on the target.
fn retarget(selection: &mut Selection, start: usize, target: u64) -> Result<bool> {
    selection.search = Search::new(start, selection.rows.end, target);
    Ok(selection.predicted.is_some()
        || selection.search.clamp(selection.rows.last_within(target)?) == selection.end)
}

/// What the window may open now.
#[derive(Clone, Copy)]
struct Filling<'i, 'c> {
    inputs: Inputs<'i>,
    target: u64,
    calibrated: bool,
    /// The end of the batch that is handed over. A slot that starts here is sure.
    exact: Option<usize>,
    /// Host memory for all slots.
    room: u64,
    /// The last partition to read ahead.
    last: usize,
    cancel: &'c AtomicBool,
}

/// Slots for the batches after the current one. Each starts where the one before it ends.
struct Window<'s> {
    slots: VecDeque<Slot<'s>>,
    /// Slots beside the current batch.
    limit: usize,
    /// Host memory of a running slot.
    lane: u64,
    /// The end of the current batch, once it is selected.
    anchor: Arc<OnceLock<usize>>,
}

impl<'s> Window<'s> {
    /// Plan up to `jobs` batches at the same time, including the current one.
    fn new(jobs: usize, lane: u64) -> Self {
        Self {
            slots: VecDeque::new(),
            limit: jobs - 1,
            lane,
            anchor: Arc::default(),
        }
    }

    /// Take the slot of the current batch, which starts at `start`, or open one.
    fn current<'i: 's>(
        &mut self,
        scope: &'s Scope<'s, 'i>,
        inputs: Inputs<'i>,
        start: usize,
        guess: Guess,
    ) -> Result<Slot<'s>> {
        if !self.starts_at(start) {
            self.discard();
        }
        let slot = match self.slots.pop_front() {
            Some(slot) => slot,
            None => Slot::open(scope, inputs, start, guess)?,
        };
        self.anchor = slot.end.clone();
        Ok(slot)
    }

    fn starts_at(&self, start: usize) -> bool {
        self.slots.front().is_some_and(|slot| slot.start == start)
    }

    /// Open every slot that is possible now. It never waits for a selection or for the recorder.
    fn fill<'i: 's>(
        &mut self,
        scope: &'s Scope<'s, 'i>,
        ahead: &mut ReadAhead<'s>,
        to: &Filling<'i, '_>,
    ) -> Result<()> {
        if to.cancel.load(Ordering::Relaxed) {
            return Ok(());
        }
        let registry = to.inputs.registry;
        ahead.advance(scope, registry, to.last)?;
        while self.slots.len() < self.limit {
            let end = self.slots.back().map_or(&self.anchor, |slot| &slot.end);
            let Some(&start) = end.get() else { break };
            if start >= registry.units()
                || !registry.ready(start / registry.partition_size())
                || self.reservation().saturating_add(self.lane) > to.room
            {
                break;
            }
            let guess = Guess {
                target: to.target,
                calibrated: to.calibrated,
                sure: to.exact == Some(start),
            };
            self.slots
                .push_back(Slot::open(scope, to.inputs, start, guess)?);
        }
        Ok(())
    }

    fn reservation(&mut self) -> u64 {
        let lane = self.lane;
        self.slots.iter_mut().map(|s| s.reservation(lane)).sum()
    }

    /// Keep the first `count` slots. The others have ended after this.
    fn truncate(&mut self, count: usize) {
        for slot in self.slots.iter().skip(count) {
            slot.cancel();
        }
        for slot in self.slots.iter_mut().skip(count) {
            slot.wait();
        }
        self.slots.truncate(count);
    }

    /// Drop all slots and what is known of the current end.
    fn discard(&mut self) {
        self.truncate(0);
        self.anchor = Arc::default();
    }

    /// Reduce the memory of the slots to `room`. Slots that fit once they are finished are kept.
    fn make_room(&mut self, room: u64) {
        let half = (self.lane / 2).max(1);
        self.truncate(usize::try_from(room / half).unwrap_or(usize::MAX));
        for i in 0..self.slots.len() {
            if self.reservation() <= room {
                break;
            }
            self.slots[i].wait();
        }
    }
}

/// Ends the thread that fills the window, also when the planner panics.
struct Stop<'a> {
    done: &'a AtomicBool,
    thread: thread::Thread,
}

impl Drop for Stop<'_> {
    fn drop(&mut self) {
        self.done.store(true, Ordering::Release);
        self.thread.unpark();
    }
}

/// Run `work` on this thread, and open slots in the meantime.
fn filling<'s, 'i: 's, T>(
    scope: &'s Scope<'s, 'i>,
    window: &mut Window<'s>,
    ahead: &mut ReadAhead<'s>,
    to: Filling<'i, '_>,
    work: impl FnOnce() -> Result<T>,
) -> Result<T> {
    let done = AtomicBool::new(false);
    thread::scope(|inner| {
        let filler = thread::Builder::new().spawn_scoped(inner, || -> Result<()> {
            while !done.load(Ordering::Acquire) {
                window.fill(scope, ahead, &to)?;
                thread::park_timeout(POLL);
            }
            Ok(())
        })?;
        let stop = Stop {
            done: &done,
            thread: filler.thread().clone(),
        };
        let value = work()?;
        drop(stop);
        filler
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))?;
        Ok(value)
    })
}

impl<'i> Planner<'_, 'i> {
    /// As [`Self::cut_all`], with up to `jobs` batches planned at the same time. The plan is the
    /// same. It needs [`Certificates::Direct`], and host memory for `jobs` lanes, which
    /// [`AcceptedBatch::planning_mib`] has to cover.
    pub(super) fn cut_window<'s>(&mut self, scope: &'s Scope<'s, 'i>, jobs: usize) -> Result<()> {
        let inputs = self.inputs;
        ensure!(
            inputs.certificates == Certificates::Direct && inputs.fast && jobs > 1,
            "a planning window needs direct lowering without replay and several jobs"
        );
        let registry = inputs.registry;
        let (units, size) = (registry.units(), registry.partition_size());
        let mut start = 0;
        // An error drops both, which cancels their threads, and the scope joins them.
        let mut window = Window::new(jobs, inputs.lane_mib());
        let mut ahead = ReadAhead::new();
        while start < units {
            self.check_cancelled()?;
            let partition = start / size;
            if !registry.ready(partition) {
                self.phases.measure("follow_wait", || {
                    ahead.stop();
                    registry.dag(partition).map(|_| ())
                })?;
            }
            let to = Filling {
                inputs,
                target: self.target(),
                calibrated: self.cells != FIRST_CELLS,
                exact: None,
                room: u64::MAX,
                last: partition + jobs,
                cancel: self.cancel,
            };
            let first = self.first_of_window(scope, &mut window, &mut ahead, to, start)?;
            let first = self.admit_first(start, first)?;
            if matches!(&first.candidate, Candidate::Measured(result) if result.is_err()) {
                // The search needs the memory, and the batch ends before all of the slots.
                self.discard(&mut window, "miss");
            }
            let cut = self.cut(start, first)?;
            let end = cut.end;
            if !window.starts_at(end) {
                self.discard(&mut window, "moved");
                window.anchor = Arc::new(OnceLock::from(end));
            }
            // The consumer prepares this batch while the slots run. Until it takes the batch,
            // `planning_mib` covers both beside the batch before.
            let room = match self.consumer {
                Some(_) => inputs.budget.host_mib.saturating_sub(cut.shape.host_mib()),
                None => u64::MAX,
            };
            self.phases.measure("room_wait", || window.make_room(room));
            let to = Filling {
                target: self.target(),
                calibrated: true,
                exact: Some(end),
                room,
                ..to
            };
            filling(scope, &mut window, &mut ahead, to, || {
                self.accept(start, cut)
            })?;
            start = end;
        }
        Ok(())
    }

    fn check_cancelled(&self) -> Result<()> {
        ensure!(
            !self.cancel.load(Ordering::Relaxed),
            "planning was cancelled"
        );
        Ok(())
    }

    /// The candidate that serial planning tries first from `start`.
    fn first_of_window<'s>(
        &mut self,
        scope: &'s Scope<'s, 'i>,
        window: &mut Window<'s>,
        ahead: &mut ReadAhead<'s>,
        to: Filling<'i, '_>,
        start: usize,
    ) -> Result<First> {
        let guess = Guess {
            target: to.target,
            calibrated: to.calibrated,
            sure: true,
        };
        loop {
            let current = window.current(scope, to.inputs, start, guess)?;
            let sure = current.sure;
            let result = self.phases.measure("window_wait", || {
                filling(scope, window, ahead, to, || Ok(current.finish()))
            })?;
            self.check_cancelled()?;
            let first = match result {
                Err(error) if sure => return Err(error),
                // Repeat a failed attempt, and report the error in its place.
                Err(_) => None,
                Ok(None) if sure => bail!("no candidate from unit {start}"),
                Ok(None) => None,
                Ok(Some(mut first)) => {
                    let same = retarget(&mut first.selection, start, to.target)?;
                    (sure || same).then_some(first)
                }
            };
            println!(
                "{}",
                json!({"event": "window", "batch": self.batches.len(), "unit": start,
                    "ahead": !sure, "used": first.is_some(), "slots": window.slots.len()})
            );
            if let Some(first) = first {
                return Ok(first);
            }
            self.discard(window, "stale");
        }
    }

    /// Measure a direct candidate before [`Self::cut`], which then continues from the result.
    fn admit_first(&self, start: usize, first: First) -> Result<First> {
        let First {
            mut selection,
            candidate,
        } = first;
        let Candidate::Direct(packed) = candidate else {
            bail!("the candidate from unit {start} was not lowered directly");
        };
        let units = start..selection.end;
        let result = match *packed {
            Ok(packed) => selection.phases.measure("admit", || {
                self.inputs.admit_direct(units, self.published(), packed)
            })?,
            Err(error) if error.is::<Oversize>() => Err(Load::oversize()),
            Err(error) => return Err(error),
        };
        Ok(First {
            selection,
            candidate: Candidate::Measured(Box::new(result)),
        })
    }

    fn discard(&mut self, window: &mut Window<'_>, reason: &str) {
        let slots = window.slots.len();
        let ((), seconds) = timed(|| window.discard());
        if slots > 0 {
            self.phases.add("window_discard", seconds);
            println!(
                "{}",
                json!({"event": "window_discard", "batch": self.batches.len(),
                    "reason": reason, "slots": slots, "seconds": seconds})
            );
        }
    }
}

#[cfg(test)]
mod tests;
