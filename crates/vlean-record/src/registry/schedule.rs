//! Workers advance through the export independently. A large declaration only
//! blocks dispatch when the workers already have many live rules between them.
use std::{
    collections::BTreeSet,
    sync::{
        atomic::{AtomicUsize, Ordering::Relaxed},
        Arc, Condvar, Mutex,
    },
    time::{Duration, Instant},
};

/// Each worker writes its counter from the trace hook every 4096 rows.
#[repr(align(64))]
#[derive(Default)]
struct Live(AtomicUsize);

/// Fixed pools have disjoint ranges. Shared workers carry their own counter
/// between partitions. In both cases admission looks at all live rows.
#[derive(Clone)]
pub(super) struct Counters {
    live: Arc<[Live]>,
    first: usize,
    len: usize,
    shared: bool,
}

impl Counters {
    pub fn split(sizes: &[usize]) -> Vec<Self> {
        let n: usize = sizes.iter().sum();
        let live: Arc<[Live]> = (0..n).map(|_| Live::default()).collect();
        let mut first = 0;
        sizes
            .iter()
            .map(|&len| {
                let group = Self {
                    live: live.clone(),
                    first,
                    len,
                    shared: false,
                };
                first += len;
                group
            })
            .collect()
    }

    pub fn shared(workers: usize) -> Self {
        let mut counters = Self::split(&[workers]).remove(0);
        counters.shared = true;
        counters
    }

    pub fn len(&self) -> usize {
        self.len
    }

    fn busy(&self) -> usize {
        self.live.iter().map(|n| n.0.load(Relaxed)).sum()
    }
}

pub(super) struct Schedule {
    count: usize,
    counters: Counters,
    pressure: usize,
    progress: Mutex<Progress>,
    changed: Condvar,
    start: Option<Instant>,
}

#[derive(Default)]
struct Progress {
    next: usize,
    active: BTreeSet<usize>,
    completed: usize,
    occurrences: u64,
    elapsed: [Duration; 4],
    paused: Duration,
    #[cfg(test)]
    waited: bool,
}

/// In-flight declaration. Dropping an unfinished job cancels dispatch, even
/// when a worker unwinds while other workers are blocked on memory.
pub(super) struct Job<'a> {
    queue: &'a Schedule,
    pub unit: usize,
    pub live: &'a AtomicUsize,
    finished: bool,
}

impl Schedule {
    pub fn new(count: usize, counters: Counters, pressure: usize, verbose: bool) -> Self {
        Self {
            count,
            counters,
            pressure: pressure.max(1),
            progress: Mutex::default(),
            changed: Condvar::new(),
            start: verbose.then(Instant::now),
        }
    }

    pub fn take(&self, worker: usize) -> Option<Job<'_>> {
        assert!(worker < self.counters.len);
        let mut p = self.progress.lock().unwrap();
        while p.next < self.count {
            if self.counters.busy() < self.pressure {
                let unit = p.next;
                p.next += 1;
                if self.start.is_some() {
                    p.active.insert(unit);
                }
                return Some(Job {
                    queue: self,
                    unit,
                    live: &self.counters.live[self.counters.first + worker].0,
                    finished: false,
                });
            }
            let start = Instant::now();
            #[cfg(test)]
            {
                p.waited = true;
            }
            // Only local completions notify this queue. When several pools
            // share the budget, also recheck after progress in another pool.
            p = if !self.counters.shared && self.counters.len == self.counters.live.len() {
                self.changed.wait(p).unwrap()
            } else {
                self.changed
                    .wait_timeout(p, Duration::from_millis(25))
                    .unwrap()
                    .0
            };
            p.paused += start.elapsed();
        }
        None
    }
}

impl Job<'_> {
    pub fn complete(mut self, rows: usize, elapsed: [Duration; 4]) {
        self.finished = true;
        let mut p = self.queue.progress.lock().unwrap();
        self.live.store(0, Relaxed);
        if let Some(start) = self.queue.start {
            p.active.remove(&self.unit);
            p.completed += 1;
            p.occurrences += rows as u64;
            for (sum, time) in p.elapsed.iter_mut().zip(elapsed) {
                *sum += time;
            }
            if p.completed.is_multiple_of(1000) || p.completed == self.queue.count {
                let prefix = p.active.first().copied().unwrap_or(p.next);
                let [emit, replay, encode, intern] = p.elapsed.map(|d| d.as_secs_f64());
                eprintln!(
                    "Recorded {}/{} units (prefix {prefix}), {} occurrences in {:.3}s (worker seconds: emit {emit:.2}, replay {replay:.2}, encode {encode:.2}, intern {intern:.2}, waiting for memory {:.2})",
                    p.completed, self.queue.count, p.occurrences, start.elapsed().as_secs_f64(), p.paused.as_secs_f64()
                );
            }
        }
        self.queue.changed.notify_all();
    }
}

impl Drop for Job<'_> {
    fn drop(&mut self) {
        if !self.finished {
            self.live.store(0, Relaxed);
            let mut p = self.queue.progress.lock().unwrap();
            p.next = self.queue.count;
            self.queue.changed.notify_all();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pools_borrow_unused_capacity_and_release_it_on_cancellation() {
        let mut counters = Counters::split(&[2, 1]);
        let b = Schedule::new(2, counters.pop().unwrap(), 10, false);
        let a = Schedule::new(3, counters.pop().unwrap(), 10, false);
        let first = a.take(0).unwrap();
        first.live.store(7, Relaxed); // Larger than half, below the shared limit.
        let second = a.take(1).unwrap();
        second.live.store(2, Relaxed);
        let other = b.take(0).unwrap();
        other.live.store(4, Relaxed);
        second.complete(2, Default::default());
        assert_eq!(a.counters.busy(), 11);
        std::thread::scope(|scope| {
            let next = scope.spawn(|| {
                let job = a.take(1).unwrap();
                assert_eq!(a.counters.busy(), 7);
                job.complete(1, Default::default());
            });
            let deadline = Instant::now() + Duration::from_secs(5);
            while !a.progress.lock().unwrap().waited {
                assert!(Instant::now() < deadline);
                std::thread::yield_now();
            }
            drop(other);
            next.join().unwrap();
        });
        first.complete(7, Default::default());
        assert_eq!(b.counters.busy(), 0);
        assert!(b.take(0).is_none());
    }

    #[test]
    fn dropping_a_job_cancels_waiters() {
        let queue = Schedule::new(4, Counters::split(&[2]).remove(0), 1, false);
        let job = queue.take(0).unwrap();
        job.live.store(5, Relaxed);
        std::thread::scope(|s| {
            let other = s.spawn(|| assert!(queue.take(1).is_none()));
            drop(job);
            other.join().unwrap();
        });
        assert!(queue.take(0).is_none());
    }

    #[test]
    fn pressure_only_delays_dispatch() {
        let queue = Schedule::new(3, Counters::split(&[2]).remove(0), 1, false);
        let job = queue.take(0).unwrap();
        job.live.store(10, Relaxed);
        std::thread::scope(|s| {
            let other = s.spawn(|| {
                let next = queue.take(1).unwrap();
                assert_eq!(next.unit, 1);
                assert_eq!(queue.counters.live[0].0.load(Relaxed), 0);
                next.complete(5, Default::default());
            });
            job.complete(10, Default::default());
            other.join().unwrap();
        });
        let last = queue.take(0).unwrap();
        assert_eq!(last.unit, 2);
        last.complete(1, Default::default());
        assert!(queue.take(1).is_none());
    }
}
