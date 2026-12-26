//! Plan the next partition while the current one is planned.
//!
//! A lane guesses that the first candidate of a partition is the whole partition, and does all the
//! work on it that needs no earlier batch. The guess is only used if serial planning would try the
//! same candidate, so the plan does not depend on it.
use super::*;
use std::thread::{Scope, ScopedJoinHandle};

/// The whole partition from `start` on, planned before its turn.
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
        let roots = &inputs.registry.roots()[..start];
        let published = roots.iter().map(|root| root.names.len()).sum();
        let cancelled = Arc::new(AtomicBool::new(false));
        let stop = cancelled.clone();
        // Serial planning repeats a failed attempt and reports the error in its place.
        let run = move || {
            whole_partition(inputs, start, target, published, &stop)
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
        let last = selection.rows.last_within(target).ok()?;
        selection.search = Search::new(self.start, selection.rows.end, target);
        let same = selection.search.clamp(last) == selection.end;
        (same && published == self.published).then_some(first)
    }
}

/// The scope of the lane still joins the thread. It stops before its next step.
impl Drop for Lane<'_> {
    fn drop(&mut self) {
        self.cancelled.store(true, Ordering::Relaxed);
    }
}

/// `None` if the partition has more than `target` rows. No thread outlives the call.
fn whole_partition(
    inputs: Inputs<'_>,
    start: usize,
    target: u64,
    published: usize,
    cancelled: &AtomicBool,
) -> Result<Option<First>> {
    let mut selection = Selection::new(inputs.registry, start, target)?;
    if selection.end != selection.rows.end || cancelled.load(Ordering::Relaxed) {
        return Ok(None);
    }
    let units = start..selection.end;
    let certificate = selection
        .phases
        .measure("assemble", || assemble(inputs.registry, units))?;
    if cancelled.load(Ordering::Relaxed) {
        return Ok(None);
    }
    let certificate = Arc::new(certificate);
    let replay = Replay::start(&certificate, &Arc::new(()))?;
    let (result, key) = thread::scope(|scope| {
        let key = inputs
            .hash_ahead
            .then(|| scope.spawn(|| timed(|| files::certificate_name(&certificate))));
        let result = inputs.measure(
            &certificate,
            selection.end,
            published,
            &mut selection.phases,
        );
        let key = key.map(|key| {
            key.join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
        (result, key)
    });
    let replay = replay.finish();
    let mut result = result?;
    if let Ok(cut) = &mut result {
        cut.replay = Some(replay);
        if let Some((key, seconds)) = key {
            selection.phases.add("certificate", seconds);
            cut.key = Some(key?);
        }
    }
    Ok(Some(First {
        selection,
        candidate: Candidate::Measured(Box::new(result)),
    }))
}
