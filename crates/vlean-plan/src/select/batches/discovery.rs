use super::*;

/// Use some of the existing lookahead slots for expensive proposals and
/// for the far end of the export, where the size estimate may miss a cut.
pub(super) struct Discovery {
    priority: Vec<usize>,
    distant: HashSet<usize>,
    // Already published, but the ordered consumer still has to visit the
    // original range to account for skipped units. No reply or slot is needed.
    published: HashSet<usize>,
    isolated: BTreeSet<usize>,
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
            published: HashSet::new(),
            isolated: BTreeSet::new(),
            dispatched: 0,
        }
    }

    pub(super) fn restart(&mut self) {
        // The dispatch cursor resets to the ordered range. Skip every
        // already published range on the way back to its former position.
        self.distant.clone_from(&self.published);
    }

    pub(super) fn publish(&mut self, job: usize) {
        self.published.insert(job);
    }

    pub(super) fn take_published(&mut self, job: usize) -> bool {
        self.published.remove(&job)
    }

    pub(super) fn window_end(&self, group: usize, lookahead: usize) -> usize {
        // next + distant.len() counts all dispatched top-level ranges.
        // Only the ones still awaiting publication consume the window.
        group + lookahead + self.published.len()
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

    pub(super) fn isolated(&self, unit: usize) -> bool {
        self.isolated.contains(&unit)
    }

    pub(super) fn finish_through(&mut self, through: usize) {
        while self.isolated.first().is_some_and(|&unit| unit <= through) {
            self.isolated.pop_first();
        }
    }
}

pub(super) fn partition(group: &[usize], unit: usize) -> impl DoubleEndedIterator<Item = &[usize]> {
    let at = group.partition_point(|&i| i < unit);
    let end = at + usize::from(group.get(at) == Some(&unit));
    [&group[..at], &group[at..end], &group[end..]]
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
    /// Keep a single retry for the isolated admission. A soft hit only
    /// justifies dedicated recording with the ordinary singleton limit.
    pub(super) fn isolate(
        &mut self,
        unit: usize,
        rows: u64,
        soft: bool,
        group: &[usize],
        timings: &mut PlanTimings,
    ) {
        let discovery = self.discovery.as_mut().unwrap();
        if !discovery.isolated.insert(unit) {
            return;
        }
        if self.splits.scheduled.contains_key(&[unit][..]) {
            return;
        }
        let job = self.next_retry;
        self.next_retry += 1;
        self.splits.scheduled.insert(vec![unit], job);
        if soft {
            if self.pool.is_some() {
                self.pending.push_back(Request::new(job, vec![unit]));
            }
        } else {
            self.buffered.insert(job, probe(job, unit));
        }
        timings.outliers += 1;
        eprintln!(
            "{}",
            serde_json::json!({"event": "plan_outlier", "unit": unit, "rows": rows,
                "soft": soft, "range_units": group.len()})
        );
    }
}
