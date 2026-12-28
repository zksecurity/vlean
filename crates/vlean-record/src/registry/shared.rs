//! Keep the existing limit on open partitions and lend whole recorders to
//! the oldest partition with undispatched units. A worker returning from an
//! empty queue can move on while the tail of that partition is still busy.
use super::{schedule::Counters, Pool, Recorder};
use eyre::Result;
use std::{
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
        Condvar, Mutex, MutexGuard,
    },
    time::Duration,
};

struct State<T> {
    next: usize,
    free: Vec<(usize, T)>,
}

pub(super) struct Workers<T> {
    state: Mutex<State<T>>,
    changed: Condvar,
    counters: Counters,
}

// Return reservations on success, error, panic, and thread creation failure.
// Multiple workers can drain a single queue, so the cursor only advances.
pub(super) struct Lease<'a, T> {
    owner: &'a Workers<T>,
    slots: Vec<(usize, T)>,
    end: usize,
}

impl<T> Drop for Lease<'_, T> {
    fn drop(&mut self) {
        let mut state = self.owner.state.lock().unwrap_or_else(|e| e.into_inner());
        state.free.append(&mut self.slots);
        state.next = state.next.max(self.end);
        self.owner.changed.notify_all();
    }
}

impl Workers<Recorder> {
    pub fn from_pools(pools: &mut [Pool]) -> Self {
        Self::new(pools.iter_mut().flat_map(|p| p.workers.drain(..)))
    }
}

impl<T: Send> Workers<T> {
    fn new(workers: impl Iterator<Item = T>) -> Self {
        let free: Vec<_> = workers.enumerate().collect();
        Self {
            counters: Counters::shared(free.len()),
            state: Mutex::new(State { next: 0, free }),
            changed: Condvar::new(),
        }
    }

    pub fn counters(&self) -> Counters {
        self.counters.clone()
    }

    fn lock(&self) -> MutexGuard<'_, State<T>> {
        self.state.lock().unwrap_or_else(|e| e.into_inner())
    }

    // The outer partition scheduler signals cancellation independently.
    fn wait<'a>(&self, state: MutexGuard<'a, State<T>>) -> MutexGuard<'a, State<T>> {
        self.changed
            .wait_timeout(state, Duration::from_millis(25))
            .unwrap_or_else(|e| e.into_inner())
            .0
    }

    pub fn record(
        &self,
        start: usize,
        end: usize,
        stop: &AtomicBool,
        run: impl Fn(&mut T, usize) -> Result<()> + Sync,
    ) -> Result<Option<Lease<'_, T>>> {
        let active = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            let active = &active;
            let mut tasks = Vec::new();
            let run = &run;
            let mut state = self.lock();
            while state.next <= start && !stop.load(Relaxed) {
                if state.next != start || state.free.is_empty() {
                    state = self.wait(state);
                    continue;
                }
                let mut lease = Lease {
                    owner: self,
                    slots: vec![state.free.pop().unwrap()],
                    end,
                };
                active.fetch_add(1, Relaxed);
                drop(state);
                let task = std::thread::Builder::new()
                    .stack_size(128 << 20)
                    .spawn_scoped(scope, move || {
                        let (id, worker) = &mut lease.slots[0];
                        run(worker, *id)?;
                        // No more workers can join this queue after its first
                        // successful return. Keep the last worker for layout.
                        // Otherwise later queues can claim every slot and a
                        // finished partition can stall the entire output.
                        let mut state = self.lock();
                        state.next = state.next.max(end);
                        self.changed.notify_all();
                        let last = active.fetch_sub(1, Relaxed) == 1;
                        drop(state);
                        Ok::<_, eyre::Report>(last.then_some(lease))
                    })?;
                tasks.push(task);
                state = self.lock();
                if tasks.len() == end - start {
                    state.next = state.next.max(end);
                    self.changed.notify_all();
                    break;
                }
            }
            drop(state);
            let mut last = None;
            for task in tasks {
                if let Some(lease) = task
                    .join()
                    .unwrap_or_else(|e| std::panic::resume_unwind(e))?
                {
                    last = Some(lease);
                }
            }
            Ok(last)
        })
    }
}

impl<T: Send> Lease<'_, T> {
    /// Start immediately with the last worker and any currently free helpers.
    pub fn layout<R>(mut self, limit: usize, work: impl FnOnce(usize) -> R) -> R {
        let mut state = self.owner.lock();
        let offset = state.free.len().saturating_sub(limit - 1);
        self.slots.extend(state.free.drain(offset..));
        drop(state);
        work(self.slots.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        sync::{mpsc, Barrier},
        time::Duration,
    };

    #[test]
    fn workers_transfer_while_the_previous_partition_is_busy() {
        let team = Workers::new(0..3);
        let stop = AtomicBool::new(false);
        let started = Barrier::new(3);
        let (send, receive) = mpsc::channel();
        let receive = Mutex::new(receive);
        std::thread::scope(|s| {
            let first = s.spawn(|| {
                team.record(0, 7, &stop, |id, slot| {
                    assert_eq!(*id, slot);
                    started.wait();
                    if slot == 0 {
                        receive
                            .lock()
                            .unwrap()
                            .recv_timeout(Duration::from_secs(5))
                            .unwrap();
                    }
                    Ok(())
                })
            });
            team.record(7, 8, &stop, |id, slot| {
                assert_eq!(*id, slot);
                assert_ne!(slot, 0);
                send.send(()).unwrap();
                Ok(())
            })
            .unwrap();
            first.join().unwrap().unwrap();
        });
        assert_eq!(team.lock().free.len(), 3);
    }

    #[test]
    fn layout_keeps_one_worker_even_if_the_next_queue_is_full() {
        let team = Workers::new(0..3);
        let stop = AtomicBool::new(false);
        let first = team.record(0, 1, &stop, |_, _| Ok(())).unwrap().unwrap();
        let next = team.record(1, 2, &stop, |_, _| Ok(())).unwrap().unwrap();
        let last = team.record(2, 3, &stop, |_, _| Ok(())).unwrap().unwrap();
        assert_eq!(team.lock().free.len(), 0);
        first.layout(3, |n| assert_eq!(n, 1));
        next.layout(3, |n| assert_eq!(n, 2));
        last.layout(2, |n| assert_eq!(n, 2));
        assert_eq!(team.lock().free.len(), 3);
    }

    #[test]
    fn errors_and_unwinds_return_every_slot() {
        let team = Workers::new(0..2);
        let stop = AtomicBool::new(false);
        assert!(team
            .record(0, 2, &stop, |_, _| eyre::bail!("worker failed"))
            .is_err());
        let slot = team.record(2, 3, &stop, |_, _| Ok(())).unwrap().unwrap();
        let lost = std::panic::catch_unwind(|| slot.layout(2, |_| panic!("layout")));
        assert!(lost.is_err());
        assert_eq!(team.lock().free.len(), 2);
        let lost = std::panic::catch_unwind(|| team.record(3, 4, &stop, |_, _| panic!("worker")));
        assert!(lost.is_err());
        assert_eq!(team.lock().free.len(), 2);
        stop.store(true, Relaxed);
        team.record(9, 10, &stop, |_, _| panic!("cancelled dispatch"))
            .unwrap();
    }
}
