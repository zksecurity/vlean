//! Scoped worker threads.
use std::{
    collections::VecDeque,
    num::NonZeroUsize,
    sync::{
        atomic::{AtomicU32, AtomicUsize, Ordering::AcqRel, Ordering::Relaxed},
        Condvar, Mutex,
    },
    thread,
};

/// Threads for `items` pieces of work, with at least `grain` for each.
fn workers(items: usize, grain: usize) -> usize {
    let available = thread::available_parallelism().map_or(1, NonZeroUsize::get);
    available.min(items / grain).max(1)
}

/// Run `work` on several threads and collect the results in no particular order.
fn run<T: Send>(workers: usize, work: impl Fn() -> T + Sync) -> Vec<T> {
    if workers == 1 {
        return vec![work()];
    }
    thread::scope(|scope| {
        let threads: Vec<_> = (0..workers).map(|_| scope.spawn(&work)).collect();
        threads
            .into_iter()
            .map(|t| {
                t.join()
                    .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
            })
            .collect()
    })
}

/// Map a few large pieces of work, in order.
pub fn each<I: Send, T: Send>(items: Vec<I>, work: impl Fn(I) -> T + Sync) -> Vec<T> {
    let workers = workers(items.len(), 1);
    let items = Mutex::new(items.into_iter().enumerate());
    let mut out: Vec<_> = run(workers, || {
        let mut out = Vec::new();
        loop {
            // The lock is released before the work starts.
            let item = items.lock().unwrap().next();
            let Some((i, item)) = item else { return out };
            out.push((i, work(item)));
        }
    })
    .into_iter()
    .flatten()
    .collect();
    out.sort_unstable_by_key(|(i, _)| *i);
    out.into_iter().map(|(_, result)| result).collect()
}

/// Map many small `items`, in order. Every thread keeps the state that `init` creates.
pub fn map<I: Sync, S, T: Send>(
    items: &[I],
    init: impl Fn() -> S + Sync,
    apply: impl Fn(&mut S, &I) -> T + Sync,
) -> Vec<T> {
    const GRAIN: usize = 128;
    let next = AtomicUsize::new(0);
    let mut parts: Vec<_> = run(workers(items.len(), GRAIN), || {
        let mut state = init();
        let mut parts = Vec::new();
        loop {
            let start = next.fetch_add(GRAIN, Relaxed);
            let Some(rest) = items.get(start..).filter(|rest| !rest.is_empty()) else {
                return parts;
            };
            let part = rest[..GRAIN.min(rest.len())].iter();
            let part: Vec<_> = part.map(|item| apply(&mut state, item)).collect();
            parts.push((start, part));
        }
    })
    .into_iter()
    .flatten()
    .collect();
    parts.sort_unstable_by_key(|(start, _)| *start);
    let mut out = Vec::with_capacity(items.len());
    out.extend(parts.into_iter().flat_map(|(_, part)| part));
    out
}

/// Edges from each job to the jobs it needs. All of them are earlier jobs.
#[derive(Default)]
pub(crate) struct Dependencies {
    ends: Vec<usize>,
    edges: Vec<u32>,
}

impl Dependencies {
    /// Append a job. `needs` may repeat a job.
    pub(crate) fn push(&mut self, needs: &mut Vec<u32>) {
        needs.sort_unstable();
        needs.dedup();
        debug_assert!(needs.last().is_none_or(|&j| (j as usize) < self.ends.len()));
        self.edges.extend_from_slice(needs);
        self.ends.push(self.edges.len());
    }

    fn of(&self, job: usize) -> &[u32] {
        let start = job.checked_sub(1).map_or(0, |j| self.ends[j]);
        &self.edges[start..self.ends[job]]
    }
}

struct Queue {
    ready: VecDeque<u32>,
    unfinished: usize,
}

struct Schedule {
    queue: Mutex<Queue>,
    changed: Condvar,
}

/// Lets the other threads leave when one of them panics.
struct Abort<'a>(&'a Schedule);
impl Drop for Abort<'_> {
    fn drop(&mut self) {
        if thread::panicking() {
            if let Ok(mut queue) = self.0.queue.lock() {
                queue.ready.clear();
                queue.unfinished = 0;
            }
            self.0.changed.notify_all();
        }
    }
}

/// Run every job after the jobs it needs. `work` receives groups of at most `group` jobs that
/// are ready at the same time. Return the thread states.
pub(crate) fn run_ordered<S: Send>(
    dependencies: &Dependencies,
    group: usize,
    init: impl Fn() -> S + Sync,
    work: impl Fn(&mut S, &[u32]) + Sync,
) -> Vec<S> {
    let jobs = dependencies.ends.len();
    let missing: Vec<AtomicU32> = (0..jobs)
        .map(|job| AtomicU32::new(dependencies.of(job).len() as u32))
        .collect();
    // The reverse edges, grouped by the job they start from.
    let mut starts = vec![0usize; jobs + 1];
    for &need in &dependencies.edges {
        starts[need as usize + 1] += 1;
    }
    for i in 0..jobs {
        starts[i + 1] += starts[i];
    }
    let mut at = starts.clone();
    let mut users = vec![0u32; dependencies.edges.len()];
    for job in 0..jobs {
        for &need in dependencies.of(job) {
            users[at[need as usize]] = job as u32;
            at[need as usize] += 1;
        }
    }
    drop(at);

    let threads = workers(jobs, 32);
    let schedule = Schedule {
        queue: Mutex::new(Queue {
            ready: (0..jobs as u32)
                .filter(|&job| dependencies.of(job as usize).is_empty())
                .collect(),
            unfinished: jobs,
        }),
        changed: Condvar::new(),
    };
    run(threads, || {
        let _abort = Abort(&schedule);
        let mut state = init();
        let mut mine: Vec<u32> = Vec::new();
        let mut ready = Vec::new();
        loop {
            {
                let mut queue = schedule.queue.lock().unwrap();
                queue.unfinished = queue.unfinished.saturating_sub(mine.len());
                let waking = ready.len();
                queue.ready.extend(ready.drain(..));
                if queue.unfinished == 0 || waking > group {
                    schedule.changed.notify_all();
                } else if waking > 1 {
                    schedule.changed.notify_one();
                }
                mine.clear();
                while queue.ready.is_empty() {
                    if queue.unfinished == 0 {
                        return state;
                    }
                    queue = schedule.changed.wait(queue).unwrap();
                }
                // Leave a share for the others when few jobs are ready.
                let share = queue.ready.len().div_ceil(threads).min(group);
                mine.extend(queue.ready.drain(..share));
                if !queue.ready.is_empty() {
                    schedule.changed.notify_one();
                }
            }
            work(&mut state, &mine);
            for &job in &mine {
                for &user in &users[starts[job as usize]..starts[job as usize + 1]] {
                    // A job sees the results of all the jobs it needs.
                    if missing[user as usize].fetch_sub(1, AcqRel) == 1 {
                        ready.push(user);
                    }
                }
            }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicBool;

    #[test]
    fn every_job_runs_once_after_its_dependencies() {
        let mut dependencies = Dependencies::default();
        for job in 0..5000u32 {
            let mut needs: Vec<_> = (1..=3)
                .filter_map(|k| job.checked_sub(k * k * (1 + job % 7)))
                .collect();
            needs.extend(needs.first().copied());
            dependencies.push(&mut needs);
        }
        let done: Vec<_> = (0..5000).map(|_| AtomicBool::new(false)).collect();
        let states = run_ordered(&dependencies, 16, Vec::new, |state, jobs| {
            for &job in jobs {
                assert!(dependencies
                    .of(job as usize)
                    .iter()
                    .all(|&need| done[need as usize].load(Relaxed)));
                assert!(!done[job as usize].swap(true, Relaxed));
                state.push(job);
            }
        });
        let mut all: Vec<_> = states.into_iter().flatten().collect();
        all.sort_unstable();
        assert_eq!(all, (0..5000).collect::<Vec<_>>());
    }

    #[test]
    fn a_panic_reaches_the_caller() {
        let mut dependencies = Dependencies::default();
        for job in 0..1000u32 {
            dependencies.push(&mut job.checked_sub(1).into_iter().collect());
        }
        let result = std::panic::catch_unwind(|| {
            run_ordered(&dependencies, 4, || (), |_, jobs| assert!(jobs[0] != 500))
        });
        assert!(result.is_err());
    }

    #[test]
    fn map_keeps_the_order() {
        let items: Vec<_> = (0..10_000).collect();
        assert_eq!(map(&items, || (), |_, &i: &i32| i), items);
        assert_eq!(each(items.clone(), |i| i), items);
    }
}
