//! Parallelism across batches only. Within a batch keep the requested order,
//! shared facts and a single rank sequence, regardless of worker count.
use super::Recorder;
use eyre::{ensure, Result, WrapErr};
use serde::Deserialize;
use std::{
    sync::atomic::{AtomicUsize, Ordering},
    thread,
    time::{Duration, Instant},
};
use vlean_cert::Certificate;

/// A planner batch can also be used directly as a job. The estimate affects
/// dispatch order only and never controls allocation or acceptance.
#[derive(Deserialize, Debug, Clone)]
pub struct Job {
    pub indices: Vec<usize>,
    #[serde(default)]
    pub rows: u64,
}

pub struct Recorded<T> {
    pub rows: usize,
    pub elapsed: Duration,
    pub output: T,
}

impl Recorder {
    /// Independent admission state over the same read-only export.
    pub(super) fn worker(&self) -> Self {
        Self {
            input_sha256: self.input_sha256,
            decls: self.decls.clone(),
            boundary: self.boundary.clone(),
            env: self.env.for_worker(),
            next: self.next,
        }
    }

    /// Run the largest estimated jobs first, writing results in input order.
    /// Consume each certificate where it was built so at most one is live per
    /// worker. A failed sink may leave partial output, never a successful run.
    pub fn record<T: Send>(
        &self,
        jobs: &[Job],
        workers: usize,
        max_rows: Option<usize>,
        sink: impl Fn(usize, &Certificate) -> Result<T> + Sync,
    ) -> Result<Vec<Recorded<T>>> {
        self.run(jobs, workers, |recorder, i| {
            let start = Instant::now();
            let cert = recorder
                .emit(&jobs[i].indices, max_rows, None)
                .map_err(|failure| failure.error)?;
            Ok(Recorded {
                rows: cert.rules.len(),
                elapsed: start.elapsed(),
                output: sink(i, &cert)?,
            })
        })
    }

    /// Visit independent jobs with a private recorder on each worker. The
    /// callback can split an oversized batch or inspect failure details.
    /// Returned values follow the input order, callbacks can run in any order.
    pub fn run<T: Send>(
        &self,
        jobs: &[Job],
        workers: usize,
        visit: impl Fn(&mut Self, usize) -> Result<T> + Sync,
    ) -> Result<Vec<T>> {
        ensure!(workers > 0, "expected a positive worker count");
        ensure!(!jobs.is_empty(), "expected at least one batch");
        let mut order: Vec<_> = (0..jobs.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(jobs[i].rows));
        let next = AtomicUsize::new(0);
        let work = || {
            let mut recorder = self.worker();
            let mut results = Vec::new();
            while let Some(&i) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                match visit(&mut recorder, i) {
                    Ok(record) => results.push((i, record)),
                    Err(error) => {
                        next.store(jobs.len(), Ordering::Relaxed);
                        return Err(error).wrap_err_with(|| format!("recording batch {i}"));
                    }
                }
            }
            Ok(results)
        };
        thread::scope(|scope| {
            let handles = (0..workers.min(jobs.len()))
                .map(|_| {
                    thread::Builder::new()
                        .stack_size(128 << 20)
                        .spawn_scoped(scope, work)
                })
                .collect::<std::io::Result<Vec<_>>>()?;
            let mut results = Vec::with_capacity(jobs.len());
            for handle in handles {
                results.extend(
                    handle
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))?,
                );
            }
            results.sort_unstable_by_key(|(i, _)| *i);
            Ok(results.into_iter().map(|(_, record)| record).collect())
        })
    }
}
