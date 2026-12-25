//! Opt-in, thread-local profiling for one active Recording per thread.
//! Reset only outside transactions. Counters are diagnostic, never witness state.
use super::rollback::Undo;
use serde::Serialize;
use std::cell::RefCell;

#[derive(Clone, Debug, Default, Serialize)]
pub struct NativeCacheHits {
    pub infer: u64,
    pub whnf: u64,
    pub whnf_core: u64,
    pub equality: u64,
    pub equal_head_failure: u64,
}

#[derive(Clone, Debug, Default, Serialize)]
pub struct Metrics {
    pub cache_hits: NativeCacheHits,
    pub native_events: u64,
    pub row_attempts: u64,
    pub fvb_ns: u64,
    pub scope_ns: u64,
    pub materialize_ns: u64,
    pub slot_scan_ns: u64,
    pub fvb_calls: u64,
    pub fvb_nodes: u64,
    pub scope_calls: u64,
    pub scope_expression_nodes: u64,
    pub row_scope_fields: u64,
    pub journal_entries_peak: usize,
    pub journal_reserved_bytes_peak: usize,
    pub journal_payload_bytes_peak: usize,
    /// Retained for comparisons with recordings before index-based undo.
    pub cloned_memo_key_bytes: usize,
    /// New memo inserts no longer clone keys for the journal.
    pub cloned_memo_key_allocations: usize,
    #[serde(skip)]
    live_payload: usize,
}
thread_local! { static METRICS: RefCell<Metrics> = RefCell::new(Metrics::default()); }
pub fn reset() {
    METRICS.with(|m| *m.borrow_mut() = Metrics::default());
}
pub fn snapshot() -> Metrics {
    METRICS.with(|m| m.borrow().clone())
}
pub(crate) fn update(f: impl FnOnce(&mut Metrics)) {
    METRICS.with(|m| f(&mut m.borrow_mut()));
}
fn payload(u: &Undo) -> usize {
    match u {
        Undo::MemoArray(_, v) => v.capacity() * size_of::<super::L>(),
        Undo::Admission(_, v) => v
            .as_ref()
            .map_or(0, |v| v.lparams.capacity() * size_of::<super::N>()),
        _ => 0,
    }
}
pub(super) fn pushed(u: &Undo, len: usize, capacity: usize) {
    update(|m| {
        m.live_payload += payload(u);
        m.journal_payload_bytes_peak = m.journal_payload_bytes_peak.max(m.live_payload);
        m.journal_entries_peak = m.journal_entries_peak.max(len);
        m.journal_reserved_bytes_peak = m
            .journal_reserved_bytes_peak
            .max(capacity * size_of::<Undo>());
    });
}
pub(super) fn popped(u: &Undo) {
    update(|m| {
        let bytes = payload(u);
        debug_assert!(
            m.live_payload >= bytes,
            "journal metrics reset during transaction"
        );
        m.live_payload = m.live_payload.saturating_sub(bytes);
    });
}
pub(super) fn cleared() {
    update(|m| m.live_payload = 0);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn misplaced_reset_is_detected_in_debug_and_does_not_wrap_in_release() {
        reset();
        let entry = Undo::MemoArray(0, vec![1]);
        pushed(&entry, 1, 1);
        reset();
        let result = std::panic::catch_unwind(|| popped(&entry));
        assert_eq!(result.is_err(), cfg!(debug_assertions));
        assert_eq!(snapshot().live_payload, 0);
        assert_eq!(snapshot().journal_payload_bytes_peak, 0);
    }
    #[test]
    fn journal_peaks_include_payload_and_clear_after_rollback_and_commit() {
        reset();
        let mut r = super::super::Recording::new();
        r.set_scope(vec![10]);
        let failed: crate::tc::R<()> = r.attempt(|r| {
            let key = r.key("probe", &[], vec![1, 2]);
            r.memo_insert(key.clone(), 1);
            r.memo_array_insert(key.clone(), vec![1, 2]);
            assert!(snapshot().journal_entries_peak == 0);
            r.memo_array_insert(key, vec![3]);
            Err(crate::tc::KernelError::operational("probe".into()))
        });
        assert!(failed.is_err());
        let m = snapshot();
        assert_eq!(m.journal_entries_peak, 1);
        assert_eq!(m.journal_payload_bytes_peak, 8);
        assert_eq!(m.cloned_memo_key_bytes, 0);
        assert_eq!(m.cloned_memo_key_allocations, 0);
        assert_eq!(m.live_payload, 0);
        r.attempt(|r| {
            let key = r.key("probe", &[], vec![3]);
            r.memo_insert(key, 2);
            Ok(())
        })
        .unwrap();
        assert_eq!(snapshot().live_payload, 0);
    }
}
