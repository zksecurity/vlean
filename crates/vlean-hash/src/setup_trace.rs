//! Compression events for the offline K setup exporter.

use crate::{to_u32s, Digest, SMALL_LIMIT};
use std::cell::RefCell;

pub enum Event {
    Literal(Digest),
    Compression {
        left: Digest,
        right: Digest,
        digest: Digest,
    },
}

thread_local! {
    static EVENTS: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

/// Record calls on this thread. Discard the trace even if the closure unwinds.
pub fn capture<T>(f: impl FnOnce() -> T) -> (T, Vec<Event>) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            EVENTS.with(|slot| {
                slot.take();
            });
        }
    }

    EVENTS.with(|slot| {
        let mut slot = slot.borrow_mut();
        assert!(slot.is_none(), "nested setup trace");
        *slot = Some(Vec::new());
    });
    let _reset = Reset;
    let result = f();
    (result, EVENTS.with(|slot| slot.take().unwrap()))
}

pub(crate) fn record(event: Event) {
    EVENTS.with(|slot| {
        if let Some(events) = slot.borrow_mut().as_mut() {
            if let Event::Literal(words) = &event {
                assert!(to_u32s(words).into_iter().all(|word| word < SMALL_LIMIT));
            }
            events.push(event);
        }
    });
}

pub(crate) fn literal(words: Digest) {
    record(Event::Literal(words));
}
