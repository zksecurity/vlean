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

    pub(super) fn len(&self) -> usize {
        self.by_rank.len()
    }

    pub(super) fn first(&self) -> Option<usize> {
        self.by_rank.first().map(|&(_, i)| i)
    }

    pub(super) fn first_ready(
        &self,
        missing: &[usize],
        ordinary: &BTreeSet<usize>,
    ) -> Option<usize> {
        if self.by_rank.is_empty() || ordinary.iter().any(|i| !self.ranks.contains_key(i)) {
            return None;
        }
        self.by_rank
            .iter()
            .map(|&(_, i)| i)
            .find(|&i| missing[i] == 0)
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
