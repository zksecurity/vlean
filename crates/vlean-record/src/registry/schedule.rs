//! Workers advance through the export independently. A large declaration only
//! blocks dispatch when the workers already have many live rules between them.
use std::{
    collections::BTreeSet,
    sync::{
        atomic::{AtomicUsize, Ordering::Relaxed},
        Condvar, Mutex,
    },
    time::{Duration, Instant},
};

/// Each worker writes its counter from the trace hook every 4096 rows.
#[repr(align(64))]
#[derive(Default)]
struct Live(AtomicUsize);

pub(super) struct Schedule {
    count: usize,
    live: Vec<Live>,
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
    pub fn new(count: usize, workers: usize, pressure: usize, verbose: bool) -> Self {
        Self {
            count,
            live: (0..workers).map(|_| Live::default()).collect(),
            pressure: pressure.max(1),
            progress: Mutex::default(),
            changed: Condvar::new(),
            start: verbose.then(Instant::now),
        }
    }

    pub fn take(&self, worker: usize) -> Option<Job<'_>> {
        let mut p = self.progress.lock().unwrap();
        while p.next < self.count {
            let busy = self.live.iter().map(|n| n.0.load(Relaxed)).sum::<usize>();
            if busy < self.pressure {
                let unit = p.next;
                p.next += 1;
                if self.start.is_some() {
                    p.active.insert(unit);
                }
                return Some(Job {
                    queue: self,
                    unit,
                    live: &self.live[worker].0,
                    finished: false,
                });
            }
            let start = Instant::now();
            p = self.changed.wait(p).unwrap();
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
    fn dropping_a_job_cancels_waiters() {
        let queue = Schedule::new(4, 2, 1, false);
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
        let queue = Schedule::new(3, 2, 1, false);
        let job = queue.take(0).unwrap();
        job.live.store(10, Relaxed);
        std::thread::scope(|s| {
            let other = s.spawn(|| {
                let next = queue.take(1).unwrap();
                assert_eq!(next.unit, 1);
                assert_eq!(queue.live[0].0.load(Relaxed), 0);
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
