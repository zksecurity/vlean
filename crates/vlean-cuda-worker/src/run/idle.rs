//! Single-device scheduling. A ready kernel always wins. On disconnect we
//! leave any backlog to the sealed plan, even when the planner failed.
use std::sync::mpsc::{Receiver, TryRecvError};
use std::time::{Duration, Instant};

#[derive(Default)]
pub(super) struct Idle {
    pub completed: usize,
    pub busy: Duration,
}

impl Idle {
    pub fn receive<T, E>(
        &mut self,
        channel: &Receiver<T>,
        available: usize,
        mut run: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Option<T>, E> {
        while self.completed < available {
            match channel.try_recv() {
                Ok(work) => return Ok(Some(work)),
                Err(TryRecvError::Disconnected) => return Ok(None),
                Err(TryRecvError::Empty) => {}
            }
            let start = Instant::now();
            run(self.completed)?;
            self.busy += start.elapsed();
            self.completed += 1;
        }
        Ok(channel.recv().ok())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::mpsc::sync_channel;

    #[test]
    fn ready_kernels_preempt_the_backlog_between_links() {
        let (send, receive) = sync_channel(1);
        let mut idle = Idle::default();
        send.send(1).unwrap();
        for next in 1..=4 {
            let item = idle
                .receive(&receive, 10, |index| {
                    assert_eq!(index, next - 2);
                    send.send(next)
                })
                .unwrap();
            assert_eq!(item, Some(next));
            assert_eq!(idle.completed, next - 1);
        }
        drop(send);
        assert!(idle
            .receive(&receive, 10, |_| -> Result<(), ()> { panic!() })
            .unwrap()
            .is_none());
    }

    #[test]
    fn rendezvous_waits_after_exhausting_only_completed_kernels() {
        let (send, receive) = sync_channel(0);
        let mut idle = Idle::default();
        let (signal, wait) = sync_channel(0);
        std::thread::scope(|s| {
            s.spawn(move || {
                wait.recv().unwrap();
                send.send(42).unwrap();
            });
            let work = idle
                .receive(&receive, 3, |index| {
                    if index == 2 {
                        signal.send(())?;
                    }
                    Ok::<_, std::sync::mpsc::SendError<()>>(())
                })
                .unwrap();
            assert_eq!(work, Some(42));
        });
        assert_eq!(idle.completed, 3);
    }

    #[test]
    fn errors_do_not_advance_the_cursor_or_wait_for_another_batch() {
        let (_send, receive) = sync_channel::<()>(0);
        let mut idle = Idle::default();
        assert_eq!(
            idle.receive(&receive, 2, |i| if i == 0 { Ok(()) } else { Err(i) }),
            Err(1)
        );
        assert_eq!(idle.completed, 1);
    }
}
