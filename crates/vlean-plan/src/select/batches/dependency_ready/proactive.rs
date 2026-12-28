use super::*;
use serde::Deserialize;
use std::{fs::File, io::BufReader};

pub(super) const MAX_EXTENSIONS: usize = 2;

#[derive(Default)]
pub(super) struct Priority {
    by_rank: BTreeSet<(usize, usize)>,
    ranks: HashMap<usize, usize>,
}

impl Priority {
    pub(super) fn new(consumer: &Consumer<'_>, budget: Budget, run: Option<&Path>) -> Self {
        let hints = run
            .zip(std::env::var_os("VLEAN_RECORDING_HINTS"))
            .and_then(|(run, path)| hints(run, Path::new(&path), consumer.units))
            .unwrap_or_default();
        let mut candidates: Vec<_> = consumer
            .units
            .iter()
            .filter_map(|unit| {
                let i = unit.index;
                let seconds = hints.get(&i).copied();
                if seconds.is_none() && !large_proposal(unit, budget) {
                    return None;
                }
                if consumer.speculate(&[i]).is_empty() {
                    return None;
                }
                // Dependents are sorted by unit index, with one edge per core.
                let fanout = consumer.dependents[i]
                    .chunk_by(|a, b| a == b)
                    .map(|children| children[0])
                    .filter(|&child| consumer.statuses[child].is_none() && !consumer.blocked[child])
                    .count();
                Some((i, seconds.unwrap_or(0.0), fanout))
            })
            .collect();
        candidates.sort_unstable_by(|a, b| {
            b.1.total_cmp(&a.1)
                .then_with(|| b.2.cmp(&a.2))
                .then_with(|| a.0.cmp(&b.0))
        });
        let by_rank: BTreeSet<_> = candidates
            .into_iter()
            .enumerate()
            .map(|(rank, (index, ..))| (rank, index))
            .collect();
        let ranks = by_rank.iter().map(|&(rank, index)| (index, rank)).collect();
        Self { by_rank, ranks }
    }

    pub(super) fn ranked(&self) -> impl Iterator<Item = usize> + '_ {
        self.by_rank.iter().map(|&(_, i)| i)
    }

    pub(super) fn candidate(
        &self,
        missing: &[usize],
        mut reserve: impl FnMut(usize) -> bool,
    ) -> Option<usize> {
        // A full allowance still permits ready work. Do not retry the same
        // failed allocation for every blocked unit in the library.
        let mut space = true;
        self.ranked().find(|&i| {
            if missing[i] == 0 {
                return true;
            }
            space = space && reserve(i);
            space
        })
    }

    pub(super) fn first_ready(&self, ready: &BTreeSet<usize>) -> Option<usize> {
        self.by_rank
            .iter()
            .map(|&(_, i)| i)
            .find(|i| ready.contains(i))
    }

    pub(super) fn remove(&mut self, i: usize) {
        if let Some(rank) = self.ranks.remove(&i) {
            self.by_rank.remove(&(rank, i));
        }
    }
}

#[derive(Deserialize)]
struct ExportBinding {
    export: String,
}

#[derive(Deserialize)]
struct HintFile {
    export_sha256: String,
    admissions: Vec<serde_json::Value>,
}

#[derive(Deserialize)]
struct Hint {
    index: usize,
    name: String,
    seconds: f64,
}

/// Read an optional JSON sidecar keyed by the SHA-256 in binding.json.
/// Each admission has a zero-based unit index, a member name and positive seconds.
fn hints(run: &Path, path: &Path, units: &[Unit]) -> Option<HashMap<usize, f64>> {
    let binding: ExportBinding =
        serde_json::from_reader(BufReader::new(File::open(run.join("binding.json")).ok()?)).ok()?;
    let file: HintFile = serde_json::from_reader(BufReader::new(File::open(path).ok()?)).ok()?;
    if binding.export.len() != 64
        || !binding.export.bytes().all(|byte| byte.is_ascii_hexdigit())
        || file.export_sha256 != binding.export
    {
        return None;
    }
    let mut hints = HashMap::<usize, f64>::new();
    for hint in file.admissions {
        let Ok(Hint {
            index,
            name,
            seconds,
        }) = serde_json::from_value(hint)
        else {
            continue;
        };
        if seconds.is_finite()
            && seconds > 0.0
            && units
                .get(index)
                .is_some_and(|unit| unit.entries.iter().any(|entry| entry.name == name))
        {
            hints
                .entry(index)
                .and_modify(|previous| *previous = previous.max(seconds))
                .or_insert(seconds);
        }
    }
    Some(hints)
}

/// Only spend memory already granted to the planner. Keep an ordinary
/// recorder available and leave room for a required extended retry.
pub(super) fn slots(workers: usize, available: u64, ordinary: u64, extended: u64) -> usize {
    let capacity = available.saturating_sub(ordinary) / extended;
    MAX_EXTENSIONS
        .min(workers.saturating_sub(1))
        .min(capacity.saturating_sub(1) as usize)
}

#[test]
fn early_recorders_use_only_spare_memory() {
    assert_eq!(slots(18, 25_600, 2796, 19_584), 0);
    assert_eq!(slots(18, 45_000, 2796, 19_584), 1);
    assert_eq!(slots(18, 65_000, 2796, 19_584), 2);
    assert_eq!(slots(2, 65_000, 2796, 19_584), 1);
    assert_eq!(slots(1, 65_000, 2796, 19_584), 0);
}

#[test]
fn full_storage_does_not_block_a_ready_candidate() {
    let queue = Priority {
        by_rank: [(0, 2), (1, 1), (2, 0)].into(),
        ..Default::default()
    };
    let mut attempts = Vec::new();
    assert_eq!(
        queue.candidate(&[0, 1, 1], |i| {
            attempts.push(i);
            false
        }),
        Some(0)
    );
    assert_eq!(attempts, [2]);
}
