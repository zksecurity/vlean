//! Verify the next partitions of a registry that is still recorded while earlier ones are planned.
use super::*;
use std::thread::ScopedJoinHandle;

/// Reads one partition at a time. An error is dropped: planning reads the partition again when it
/// needs it, and reports the error in its place.
pub(super) struct ReadAhead<'s> {
    /// The next partition to try. Each one is tried once.
    next: usize,
    pub(super) running: Option<(Arc<AtomicBool>, ScopedJoinHandle<'s, ()>)>,
}

impl<'s> ReadAhead<'s> {
    pub fn new() -> Self {
        Self {
            next: 0,
            running: None,
        }
    }

    /// Start to read the next partition up to `last`, unless one is still read or an earlier one
    /// failed. Does nothing for a registry that is already verified.
    pub fn advance<'i: 's>(
        &mut self,
        scope: &'s Scope<'s, 'i>,
        registry: &'i dyn Source,
        last: usize,
    ) -> Result<()> {
        if matches!(&self.running, Some((_, thread)) if !thread.is_finished()) {
            return Ok(());
        }
        self.join();
        let last = last.min(registry.partitions() - 1);
        while self.next <= last && registry.ready(self.next) {
            self.next += 1;
        }
        if self.next > last || (self.next > 0 && !registry.ready(self.next - 1)) {
            return Ok(());
        }
        let partition = self.next;
        let stop = Arc::new(AtomicBool::new(false));
        let stopped = stop.clone();
        let read = move || {
            let _ = registry.read_ahead(partition, &stopped);
        };
        let thread = thread::Builder::new().spawn_scoped(scope, read)?;
        self.running = Some((stop, thread));
        self.next += 1;
        Ok(())
    }

    /// End a wait for the recorder, but let a check that already started finish. Nothing runs after
    /// this, so the caller can wait with its own time limit.
    pub fn stop(&mut self) {
        if let Some((stop, _)) = &self.running {
            stop.store(true, Ordering::Relaxed);
        }
        self.join();
    }

    pub fn join(&mut self) {
        if let Some((_, thread)) = self.running.take() {
            thread
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        }
    }
}

/// The scope still joins the thread.
impl Drop for ReadAhead<'_> {
    fn drop(&mut self) {
        if let Some((stop, _)) = &self.running {
            stop.store(true, Ordering::Relaxed);
        }
    }
}
