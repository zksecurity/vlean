use eyre::Result;
use std::{
    collections::BTreeMap,
    sync::{
        atomic::{AtomicUsize, Ordering},
        mpsc::channel,
    },
    thread,
};

/// Run `work` on `0..count` in parallel and `take` the results in order on this thread. The first
/// error in that order is returned, whichever comes first in time.
pub fn ordered<W: Send, T: Send>(
    workers: &mut [W],
    count: usize,
    work: impl Fn(&mut W, usize) -> Result<T> + Sync,
    mut take: impl FnMut(T) -> Result<()>,
) -> Result<()> {
    let (next, work) = (&AtomicUsize::new(0), &work);
    thread::scope(|scope| {
        let (send, receive) = channel();
        for worker in workers.iter_mut().take(count) {
            let send = send.clone();
            thread::Builder::new().spawn_scoped(scope, move || loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                // Nothing is received after an error.
                if i >= count || send.send((i, work(worker, i))).is_err() {
                    break;
                }
            })?;
        }
        drop(send);
        let mut waiting = BTreeMap::new();
        let mut due = 0;
        for (i, result) in receive {
            waiting.insert(i, result);
            while let Some(result) = waiting.remove(&due) {
                take(result?)?;
                due += 1;
            }
        }
        Ok(())
    })
}
