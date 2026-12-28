//! Record several partitions at a time, so that a long unit at the end of one
//! does not leave the other workers idle.
//!
//! `VLEAN_RECORD_PARTITION_JOBS` limits the number of pools. A pool takes
//! the next partition when it finishes one. Each recorder retains its installed
//! declarations even when workers are shared between pools.
//! Graphs wait in unnamed files next to the output, which only
//! ever receives the next partition in export order. A pool stops ahead of
//! the output once `window` partitions are recorded or in progress.
use super::Stats;
use eyre::{ensure, eyre, Report, Result, WrapErr};
use std::{
    collections::BTreeMap,
    fs::File,
    io::{Read, Seek, SeekFrom},
    os::unix::fs::FileExt,
    sync::{
        atomic::{AtomicBool, Ordering::Relaxed},
        Condvar, Mutex, MutexGuard,
    },
};

const JOBS: &str = "VLEAN_RECORD_PARTITION_JOBS";
/// The size of the checksum at the end of a graph.
const TRAILER: u64 = 32;

/// The requested number of pools, one by default.
pub(super) fn jobs() -> Result<usize> {
    let Some(value) = std::env::var_os(JOBS) else {
        return Ok(1);
    };
    let jobs = value.to_str().and_then(|value| value.parse().ok());
    jobs.filter(|&jobs| jobs > 0)
        .ok_or_else(|| eyre!("expected a positive integer for {JOBS}"))
}

/// Pool sizes. They add up to `workers`, and no pool is empty.
pub(super) fn split(workers: usize, jobs: usize) -> Vec<usize> {
    let jobs = jobs.clamp(1, workers.max(1));
    (0..jobs)
        .map(|i| workers / jobs + usize::from(i < workers % jobs))
        .collect()
}

/// Partitions that can be recorded or in progress before the output has them.
/// Each pool can finish one partition while an earlier one is still running.
pub(super) fn window(pools: usize) -> usize {
    2 * pools
}

/// A finished graph in an unnamed file, whose space is free once it is closed.
pub(super) struct Staged {
    pub file: File,
    pub stats: Stats,
}

impl Staged {
    /// Append the graph to the library and return its size. A reader that
    /// follows the library takes the checksum as the end of the graph, so
    /// write that last.
    pub fn append(mut self, library: &mut File) -> Result<(Stats, u64)> {
        let len = self.file.metadata()?.len();
        ensure!(len > TRAILER, "incomplete graph");
        let body = len - TRAILER;
        let mut trailer = [0; TRAILER as usize];
        self.file.read_exact_at(&mut trailer, body)?;
        self.file.seek(SeekFrom::Start(0))?;
        let end = library.seek(SeekFrom::End(0))?;
        let copied = std::io::copy(&mut (&self.file).take(body), library)
            .wrap_err("cannot copy the graph")?;
        ensure!(copied == body, "the graph is shorter than expected");
        library.write_all_at(&trailer, end + body)?;
        Ok((self.stats, len))
    }
}

struct State<T> {
    /// The next partition to record.
    next: usize,
    /// Partitions in the output.
    committed: usize,
    ready: BTreeMap<usize, T>,
    /// The failure of the earliest partition that had one.
    error: Option<(usize, Report)>,
}

struct Shared<T> {
    count: usize,
    window: usize,
    state: Mutex<State<T>>,
    changed: Condvar,
    stop: AtomicBool,
}

impl<T> Shared<T> {
    fn lock(&self) -> MutexGuard<'_, State<T>> {
        // Every update is a single step, so a panic leaves a usable state.
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn wait<'a>(&self, state: MutexGuard<'a, State<T>>) -> MutexGuard<'a, State<T>> {
        self.changed.wait(state).unwrap_or_else(|e| e.into_inner())
    }

    fn take(&self) -> Option<usize> {
        let mut state = self.lock();
        while !self.stop.load(Relaxed) && state.next < self.count {
            if state.next - state.committed < self.window {
                state.next += 1;
                return Some(state.next - 1);
            }
            state = self.wait(state);
        }
        None
    }

    fn fail(&self, partition: usize, error: Report) {
        let mut state = self.lock();
        if state.error.as_ref().is_none_or(|(i, _)| partition < *i) {
            state.error = Some((partition, error));
        }
        drop(state);
        self.cancel();
    }

    fn cancel(&self) {
        // Under the lock, so that no thread misses it on its way to sleep.
        let _state = self.lock();
        self.stop.store(true, Relaxed);
        self.changed.notify_all();
    }
}

/// Stops all pools when its thread returns early or unwinds.
struct Guard<'a, T>(&'a Shared<T>);

impl<T> Drop for Guard<'_, T> {
    fn drop(&mut self) {
        self.0.cancel();
    }
}

/// Gives the calling thread the finished partitions in order.
pub(super) struct Finished<'a, T>(&'a Shared<T>);

impl<T> Finished<'_, T> {
    /// Wait for the next partition and commit it. This makes room for one more.
    pub fn commit(&mut self, commit: impl FnOnce(T) -> Result<()>) -> Result<()> {
        let mut state = self.0.lock();
        let partition = state.committed;
        let item = loop {
            ensure!(!self.0.stop.load(Relaxed), "recording stopped");
            if let Some(item) = state.ready.remove(&partition) {
                break item;
            }
            state = self.0.wait(state);
        };
        drop(state);
        if let Err(error) = commit(item) {
            self.0.fail(partition, error);
            eyre::bail!("recording stopped");
        }
        self.0.lock().committed += 1;
        self.0.changed.notify_all();
        Ok(())
    }
}

/// Record partitions `0..count` with one thread for each pool, while `output`
/// commits all of them in order on the calling thread. `record` returns
/// nothing if it gave up because of the flag. After a failure every pool stops
/// at the end of its current units, and all threads end before this returns.
pub(super) fn run<P: Send, T: Send>(
    pools: &mut [P],
    count: usize,
    window: usize,
    record: impl Fn(&mut P, usize, &AtomicBool) -> Result<Option<T>> + Sync,
    output: impl FnOnce(&mut Finished<'_, T>) -> Result<()>,
) -> Result<()> {
    ensure!(!pools.is_empty() && window > 0, "expected a worker pool");
    let shared = Shared {
        count,
        window,
        state: Mutex::new(State {
            next: 0,
            committed: 0,
            ready: BTreeMap::new(),
            error: None,
        }),
        changed: Condvar::new(),
        stop: AtomicBool::new(false),
    };
    let work = |pool: &mut P| {
        while let Some(partition) = shared.take() {
            match record(pool, partition, &shared.stop) {
                Ok(Some(item)) => {
                    shared.lock().ready.insert(partition, item);
                    shared.changed.notify_all();
                }
                Ok(None) => return,
                Err(error) => return shared.fail(partition, error),
            }
        }
    };
    let result = std::thread::scope(|scope| {
        let guard = Guard(&shared);
        let mut handles = Vec::new();
        for pool in pools {
            let (shared, work) = (&shared, &work);
            handles.push(std::thread::Builder::new().spawn_scoped(scope, move || {
                // Only a panic ends a pool without a result for its partition.
                let guard = Guard(shared);
                work(pool);
                std::mem::forget(guard);
            })?);
        }
        let result = output(&mut Finished(&shared));
        drop(guard);
        for handle in handles {
            handle
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        }
        result
    });
    let state = shared.state.into_inner().unwrap_or_else(|e| e.into_inner());
    match state.error {
        Some((_, error)) => Err(error),
        None => result,
    }
}

#[cfg(test)]
mod tests;
