//! Plan the next partition while the current one is planned.
//!
//! A lane uses the DAG forecast when available. Otherwise it guesses that the
//! first candidate fills the partition. Only the candidate that serial planning
//! would try can be handed to the committer.
use super::*;
use std::thread::{Scope, ScopedJoinHandle};

/// The first candidate from `start`, planned before its turn.
pub(super) struct Lane<'s> {
    start: usize,
    /// Declarations before `start`, which the measurement depends on.
    published: usize,
    cancelled: Arc<AtomicBool>,
    thread: Option<ScopedJoinHandle<'s, Option<First>>>,
    first: Option<First>,
}

impl<'s> Lane<'s> {
    /// `target` is the current guess of the rows that fit.
    pub fn start<'i: 's>(
        scope: &'s Scope<'s, 'i>,
        inputs: Inputs<'i>,
        start: usize,
        target: u64,
    ) -> Result<Self> {
        let published = inputs.registry.published_before(start)?;
        let cancelled = Arc::new(AtomicBool::new(false));
        let stop = cancelled.clone();
        // Serial planning repeats a failed attempt and reports the error in its place.
        let run = move || {
            first_candidate(inputs, start, target, published, &stop)
                .ok()
                .flatten()
        };
        let thread = thread::Builder::new()
            .stack_size(crate::STACK)
            .spawn_scoped(scope, run)?;
        Ok(Self {
            start,
            published,
            cancelled,
            thread: Some(thread),
            first: None,
        })
    }

    pub fn starts_at(&self, start: usize) -> bool {
        self.start == start
    }

    /// Before prefetching, collect a finished lane. Its scan, assembly
    /// buffers and replay have gone away. The next handoff still reserves
    /// both full lanes since it may open a new one.
    pub fn reservation(&mut self, planning: u64) -> u64 {
        if let Some(thread) = &self.thread {
            if !thread.is_finished() {
                return planning;
            }
            self.wait();
        }
        if self.first.is_some() {
            planning / 2
        } else {
            0
        }
    }

    /// Nothing runs after this. Only the certificate and the packed rows are left.
    pub fn wait(&mut self) {
        if let Some(thread) = self.thread.take() {
            self.first = thread
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        }
    }

    /// The finished candidate, if serial planning tries the same one with this `target` and this
    /// many `published` declarations.
    pub fn take(mut self, target: u64, published: usize) -> Option<First> {
        self.wait();
        let mut first = self.first.take()?;
        let selection = &mut first.selection;
        selection.search = Search::new(self.start, selection.rows.end, target);
        // A forecast depends only on the DAG and capacity. The current row
        // target matters only for the fallback search after a miss.
        let same = selection.predicted.is_some()
            || selection
                .search
                .clamp(selection.rows.last_within(target).ok()?)
                == selection.end;
        (same && published == self.published).then_some(first)
    }
}

/// The scope of the lane still joins the thread. It stops before its next step.
impl Drop for Lane<'_> {
    fn drop(&mut self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }
}

/// Only speculate on a partial partition if the DAG determines its end.
fn first_candidate(
    inputs: Inputs<'_>,
    start: usize,
    target: u64,
    published: usize,
    cancelled: &AtomicBool,
) -> Result<Option<First>> {
    let mut selection = Selection::initial(inputs, start, target)?;
    if (selection.predicted.is_none() && selection.end != selection.rows.end)
        || cancelled.load(Ordering::Relaxed)
    {
        return Ok(None);
    }
    let units = start..selection.end;
    if inputs.certificates == Certificates::Direct {
        let candidate = Candidate::assemble(inputs, units, &mut selection.phases);
        return Ok(Some(First {
            selection,
            candidate,
        }));
    }
    let certificate = selection
        .phases
        .measure("assemble", || assemble(inputs.registry, units))?;
    if cancelled.load(Ordering::Relaxed) {
        return Ok(None);
    }
    let certificate = Arc::new(certificate);
    let replay = (!inputs.fast)
        .then(|| Replay::start(&certificate, &Arc::new(())))
        .transpose()?;
    let result = inputs.measure_and_name(
        &certificate,
        selection.end,
        published,
        &mut selection.phases,
    );
    let replay = replay.map(Replay::finish);
    let mut result = result?;
    if let Ok(cut) = &mut result {
        cut.replay = replay;
    }
    Ok(Some(First {
        selection,
        candidate: Candidate::Measured(Box::new(result)),
    }))
}
