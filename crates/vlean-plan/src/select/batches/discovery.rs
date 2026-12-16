use super::*;

/// Use some of the existing lookahead slots for expensive proposals and
/// for the far end of the export, where the size estimate may miss a cut.
pub(super) struct Discovery {
    priority: Vec<usize>,
    distant: HashSet<usize>,
    dispatched: usize,
}

impl Discovery {
    pub(super) fn new(groups: &[Vec<usize>], units: &[Unit], prefix: usize, rows: u64) -> Self {
        let mut priority: Vec<_> = (prefix..groups.len()).collect();
        priority.sort_unstable_by_key(|&i| {
            let peak = groups[i]
                .iter()
                .map(|&u| units[u].work.rows)
                .max()
                .unwrap_or_default();
            (if peak >= rows / 2 { peak } else { 0 }, i)
        });
        Self {
            priority,
            distant: HashSet::new(),
            dispatched: 0,
        }
    }

    pub(super) fn restart(&mut self) {
        self.distant.clear();
    }

    pub(super) fn advance(&mut self, next: usize) -> bool {
        self.distant.remove(&next)
    }

    pub(super) fn choose(
        &mut self,
        next: usize,
        required: bool,
        buffered: &BTreeMap<usize, Reply>,
    ) -> usize {
        if required || self.dispatched % 3 != 1 {
            return next;
        }
        while let Some(&i) = self.priority.last() {
            if i > next && !buffered.contains_key(&i) && !self.distant.contains(&i) {
                return i;
            }
            self.priority.pop();
        }
        next
    }

    pub(super) fn dispatched(&mut self, job: usize, next: usize) {
        self.dispatched += 1;
        if job != next {
            self.distant.insert(job);
        }
    }

    pub(super) fn dispatched_early(&self, job: usize) -> bool {
        self.distant.contains(&job)
    }

    pub(super) fn ahead(&self) -> usize {
        self.distant.len()
    }
}

pub(super) fn partition(group: &[usize], unit: usize) -> impl DoubleEndedIterator<Item = &[usize]> {
    let at = group.iter().position(|&i| i == unit).unwrap();
    [&group[..at], &group[at..=at], &group[at + 1..]]
        .into_iter()
        .filter(|part| !part.is_empty())
}

pub(super) fn probe(index: usize, unit: usize) -> Reply {
    Reply {
        index,
        indices: vec![unit],
        cached: false,
        outcome: Outcome::Escalate,
        timings: RecordingTimings::default(),
    }
}

impl Recorder<'_> {
    /// A range hit the cap inside one expensive admission. The ordinary
    /// extension queue can now service it before the consumer reaches it.
    pub(super) fn isolate(&mut self, unit: usize, group: &[usize], timings: &mut PlanTimings) {
        if self.splits.scheduled.contains_key(&[unit][..]) {
            return;
        }
        let job = self.next_retry;
        self.next_retry += 1;
        self.splits.scheduled.insert(vec![unit], job);
        self.buffered.insert(job, probe(job, unit));
        timings.outliers += 1;
        eprintln!(
            "{}",
            serde_json::json!({"event": "plan_outlier", "unit": unit, "range_units": group.len()})
        );
    }
}
