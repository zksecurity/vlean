use super::{
    fork_workers::{wait_for_coordinator_threads, IndexedReply, ProcessPool, WorkerUsage},
    record_boundary, recording_mib, try_on_planner_stack, Budget, Source, Unit, Words, WorkerLimit,
};
use crate::pipeline::Candidates;
use eyre::{ensure, Result};
use serde::{Deserialize, Serialize};
use std::time::{Duration, Instant};
use vlean_cert::Certificate;

pub(super) struct Job {
    pub index: usize,
    pub key: String,
    pub imports: Vec<Words>,
}

impl Job {
    fn record(&self, source: &mut Source, units: &[Unit], budget: Budget) -> Result<Certificate> {
        let ((imports, _), cert) = record_boundary(source, units, &[self.index], budget)?;
        ensure!(imports == self.imports, "singleton imports changed");
        Ok(cert)
    }
}

#[derive(Default)]
pub(super) struct Timings {
    pub coordinator_recordings: usize,
    pub coordinator_time: Duration,
    pub worker_recordings: usize,
    pub worker_cpu: Duration,
}

#[derive(Deserialize, Serialize)]
struct Reply {
    index: usize,
    recording: std::result::Result<Option<Duration>, String>,
}

impl IndexedReply for Reply {
    fn index(&self) -> usize {
        self.index
    }
}

fn record_in_coordinator(
    source: &mut Source,
    units: &[Unit],
    budget: Budget,
    candidates: &Candidates,
    jobs: &[Job],
) -> Timings {
    let mut timing = Timings::default();
    for job in jobs.iter().take_while(|_| candidates.writes_enabled()) {
        timing.coordinator_recordings += 1;
        let start = Instant::now();
        let recorded = job.record(source, units, budget);
        timing.coordinator_time += start.elapsed();
        match recorded {
            Ok(cert) => candidates.write(&job.key, &cert),
            Err(error) => eprintln!("cannot record planned singleton certificate: {error:#}"),
        }
    }
    timing
}

fn record_on_planner_stack(
    source: &mut Source,
    units: &[Unit],
    budget: Budget,
    candidates: &Candidates,
    jobs: &[Job],
) -> Timings {
    try_on_planner_stack(|| record_in_coordinator(source, units, budget, candidates, jobs))
        .unwrap_or_else(|error| {
            eprintln!("cannot start singleton certificate recorder: {error:#}");
            Timings::default()
        })
}

pub(super) fn record(
    source: &mut Source,
    units: &[Unit],
    budget: Budget,
    candidates: &Candidates,
    jobs: &[Job],
    parallel: Option<(WorkerLimit, Option<u64>)>,
) -> Timings {
    let mut timing = Timings::default();
    if jobs.is_empty() || !candidates.writes_enabled() {
        return timing;
    }
    let Some((limit, export_private_mib)) = parallel else {
        return record_in_coordinator(source, units, budget, candidates, jobs);
    };

    let reserve = jobs.iter().fold(0, |max, job| {
        max.max(recording_mib(
            units[job.index].work,
            budget.recording_limit(),
        ))
    });
    // Still admit against memory for a single job. It can use an isolated
    // worker even when only one slot fits.
    let (count, reason) = limit.bounded_count(
        jobs.len().max(2),
        export_private_mib.map(|export| reserve.saturating_add(export)),
        "singleton certificate count",
    );
    let count = count.min(jobs.len());
    let decline = if count == 0 {
        Some(reason.as_str())
    } else if !wait_for_coordinator_threads() {
        Some("cannot verify a single-threaded coordinator")
    } else {
        None
    };
    if let Some(reason) = decline {
        limit.report_for("singleton certificate", 0, reason);
        return record_on_planner_stack(source, units, budget, candidates, jobs);
    }

    let pool = ProcessPool::start("singleton certificate", count, |index| {
        let job = &jobs[index];
        let recording = if candidates.writes_enabled() {
            let usage = WorkerUsage::read();
            job.record(source, units, budget)
                .map(|cert| {
                    let cpu = WorkerUsage::read().since(usage).cpu;
                    candidates.write_at(&candidates.singleton(index), &job.key, &cert);
                    Some(cpu)
                })
                .map_err(|error| format!("{error:#}"))
        } else {
            Ok(None)
        };
        Ok(Reply { index, recording })
    });
    match pool {
        Ok(pool) => {
            let result = pool.run_jobs(
                "singleton certificate",
                (0..jobs.len()).take_while(|_| candidates.writes_enabled()),
                |index, reply| {
                    match reply.recording {
                        Ok(Some(cpu)) => {
                            timing.worker_recordings += 1;
                            timing.worker_cpu += cpu;
                            candidates.note_failure(
                                candidates.publish(&candidates.singleton(index), &jobs[index].key),
                            );
                        }
                        Ok(None) => {}
                        Err(error) => {
                            eprintln!("singleton certificate {index} unavailable: {error}")
                        }
                    }
                    Ok(())
                },
                |index, error, _| {
                    candidates.note_failure(Candidates::discard(&candidates.singleton(index)));
                    eprintln!("singleton certificate {index} unavailable: {error:#}");
                },
            );
            if let Err(error) = result {
                eprintln!("cannot finish singleton certificate jobs: {error:#}");
            }
        }
        Err(error) => {
            eprintln!("cannot start singleton certificate workers: {error:#}");
            return record_on_planner_stack(source, units, budget, candidates, jobs);
        }
    }
    timing
}
