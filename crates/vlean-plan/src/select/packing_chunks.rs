use super::{
    checked_boundary,
    fork_workers::{memory_headroom_mib, single_threaded, IndexedReply, Job, ProcessPool},
    pack, Budget, MeasuredBoundary, PhaseTimer, Source, Unit, WorkerLimit,
};
use eyre::{ensure, eyre, Result, WrapErr};
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    thread,
    time::{Duration, Instant},
};

pub(super) struct Chunk<'a> {
    pub(super) units: &'a [usize],
    pub(super) oversized: bool,
}

pub(super) fn chunks<'a>(
    selected: &'a [usize],
    units: &[Unit],
    limit: u64,
    oversized: impl Fn(usize) -> bool,
) -> (Vec<Chunk<'a>>, bool) {
    let mut out = Vec::new();
    let mut used_limit = false;
    for range in selected.chunk_by(|a, b| !oversized(*a) && !oversized(*b)) {
        if oversized(range[0]) {
            out.push(Chunk {
                units: range,
                oversized: true,
            });
            continue;
        }
        let mut start = 0;
        let mut rows = 0u64;
        for (i, &unit) in range.iter().enumerate() {
            let next = units[unit].work.rows;
            if i > start && limit != 0 && rows.saturating_add(next) > limit {
                out.push(Chunk {
                    units: &range[start..i],
                    oversized: false,
                });
                used_limit = true;
                start = i;
                rows = 0;
            }
            rows = rows.saturating_add(next);
        }
        out.push(Chunk {
            units: &range[start..],
            oversized: false,
        });
    }
    (out, used_limit)
}

#[derive(Debug, Serialize, Deserialize)]
pub struct PackingChunkTiming {
    pub units: usize,
    pub singleton_rows: u64,
    pub batches: usize,
    pub elapsed: Duration,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PackedChunk {
    groups: Vec<Vec<usize>>,
    measured: Vec<(Vec<usize>, MeasuredBoundary)>,
    diagnostics: Vec<String>,
    elapsed: Duration,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    index: usize,
    result: std::result::Result<PackedChunk, String>,
}

impl IndexedReply for Reply {
    fn index(&self) -> usize {
        self.index
    }
}

type Boundaries = HashMap<Vec<usize>, MeasuredBoundary>;

fn wait_for_coordinator_threads() -> bool {
    // Joined threads can briefly remain visible in /proc/self/task while
    // the kernel removes them. Never fork until they have disappeared.
    let start = Instant::now();
    loop {
        if single_threaded() {
            return true;
        }
        if start.elapsed() >= Duration::from_millis(50) {
            return false;
        }
        thread::sleep(Duration::from_millis(1));
    }
}

fn pack_chunk(
    units: &[Unit],
    chunk: &Chunk<'_>,
    budget: Budget,
    source: Option<&mut Source>,
    singletons: &HashMap<usize, MeasuredBoundary>,
) -> Result<PackedChunk> {
    let mut phase = PhaseTimer::start();
    let mut measured = Boundaries::new();
    let mut diagnostics = Vec::new();
    let groups = if chunk.oversized {
        Ok(vec![chunk.units.to_vec()])
    } else if let Some(src) = source {
        let mut probe = |group: &[usize], confirmed: usize| {
            let boundary = if let [i] = group {
                singletons
                    .get(i)
                    .ok_or_else(|| eyre!("missing replayed unit"))?
                    .clone()
            } else {
                checked_boundary(src, units, group, budget, &mut phase)?
            };
            let work = boundary.1;
            if confirmed != 0 {
                measured.remove(&group[..confirmed]);
            }
            measured.insert(group.to_vec(), boundary);
            Ok(work)
        };
        pack(
            units,
            chunk.units,
            budget,
            Some(&mut probe),
            Some(&mut diagnostics),
        )
    } else {
        pack(units, chunk.units, budget, None, Some(&mut diagnostics))
    }
    .map_err(|error| {
        if diagnostics.is_empty() {
            error
        } else {
            error.wrap_err(diagnostics.join("\n"))
        }
    })?;
    Ok(PackedChunk {
        groups,
        measured: measured.into_iter().collect(),
        diagnostics,
        elapsed: phase.elapsed(),
    })
}

fn validate_chunk(chunk: &Chunk<'_>, packed: &PackedChunk) -> Result<()> {
    ensure!(
        packed.groups.iter().all(|g| !g.is_empty()),
        "empty packing group"
    );
    let mut indices = packed.groups.iter().flatten().copied().collect::<Vec<_>>();
    indices.sort_unstable();
    ensure!(
        indices == chunk.units,
        "packing worker groups do not partition the chunk"
    );
    let mut keys = HashSet::new();
    for (group, _) in &packed.measured {
        keys.clear();
        ensure!(
            !group.is_empty()
                && group
                    .iter()
                    .all(|i| chunk.units.binary_search(i).is_ok() && keys.insert(*i)),
            "invalid checked packing group"
        );
    }
    Ok(())
}

fn run_workers(
    mut pool: ProcessPool<Reply>,
    chunks: &[Chunk<'_>],
    results: &mut [Option<PackedChunk>],
) -> Result<()> {
    let mut jobs = (0..chunks.len()).filter(|&i| !chunks[i].oversized);
    let mut active = 0;
    let mut submit = |worker: &mut super::fork_workers::Worker| -> Result<bool> {
        let Some(index) = jobs.next() else {
            return Ok(false);
        };
        worker
            .dispatch
            .as_ref()
            .ok_or_else(|| eyre!("packing worker unavailable"))?
            .send(index)
            .wrap_err_with(|| format!("dispatch packing chunk {index}"))?;
        worker.job = Some(Job {
            index,
            start: Instant::now(),
            mib: 0,
        });
        Ok(true)
    };
    for worker in &mut pool.workers {
        active += usize::from(submit(worker)?);
    }
    while active > 0 {
        let event = pool.complete.recv().wrap_err("wait for packing workers")?;
        let worker = &mut pool.workers[event.slot];
        let index = event.index;
        ensure!(
            worker.job.take().is_some_and(|job| job.index == index),
            "unexpected completion for packing chunk {index}"
        );
        let packed = event
            .reply
            .and_then(|reply| reply.result.map_err(eyre::Report::msg))
            .wrap_err_with(|| format!("packing chunk {index}"))?;
        validate_chunk(&chunks[index], &packed)
            .wrap_err_with(|| format!("packing chunk {index}"))?;
        ensure!(
            results[index].replace(packed).is_none(),
            "duplicate packing chunk {index}"
        );
        if !submit(worker)? {
            active -= 1;
        }
    }
    Ok(())
}

pub(super) struct Packing {
    pub groups: Vec<Vec<usize>>,
    pub measured: Boundaries,
    pub timings: Vec<PackingChunkTiming>,
    pub workers: usize,
}

pub(super) fn pack_selected(
    mut source: Option<&mut Source>,
    units: &[Unit],
    chunks: &[Chunk<'_>],
    singletons: &HashMap<usize, MeasuredBoundary>,
    budget: Budget,
    limit: Option<WorkerLimit>,
    export_private_mib: Option<u64>,
) -> Result<Packing> {
    let mut results: Vec<Option<PackedChunk>> = (0..chunks.len()).map(|_| None).collect();
    let jobs = chunks.iter().filter(|c| !c.oversized).count();
    let mut workers = 0;
    if let (Some(limit), Some(src)) = (limit.filter(|_| jobs > 1), source.as_deref_mut()) {
        let mut count = jobs.min(limit.requested);
        let mut reason = String::from("packing chunk count");
        let mut reported = false;
        if limit.automatic {
            // A 60k-row NatArithmetic packing probe used 426 MiB private
            // including the export and model. Reserve 8 KiB per permitted
            // rule row plus 256 MiB, with a 512 MiB minimum. Also allow
            // for private export pages when a worker rewinds its prefix.
            let reserve = (256 + budget.recording_limit().div_ceil(128)).max(512);
            match (export_private_mib, memory_headroom_mib()) {
                (Some(export), Ok(headroom)) => {
                    let slots = (headroom / reserve.saturating_add(export)) as usize;
                    if slots < count {
                        count = slots;
                        reason = format!("available memory for packing traces and export prefixes ({} MiB per worker)", reserve.saturating_add(export));
                    }
                }
                (_, Err(error)) => {
                    count = 1;
                    reason = format!("cannot read packing memory headroom: {error}");
                }
                (None, Ok(_)) => {
                    count = 1;
                    reason = "cannot measure private export memory".into();
                }
            }
        }
        if count > 1 && !wait_for_coordinator_threads() {
            count = 1;
            reason = "cannot verify a single-threaded packing coordinator".into();
        }
        if count > 1 {
            match ProcessPool::start("packing", count, None, |index| {
                let chunk = chunks
                    .get(index)
                    .ok_or_else(|| eyre!("unknown packing chunk {index}"))?;
                let result = pack_chunk(units, chunk, budget, Some(src), singletons)
                    .map_err(|error| format!("{error:#}"));
                Ok(Reply { index, result })
            }) {
                Ok(pool) => {
                    workers = count;
                    run_workers(pool, chunks, &mut results)?;
                }
                Err(error) => {
                    count = 1;
                    reported = true;
                    limit.report_for(
                        "packing",
                        count,
                        &format!("cannot start packing pool: {error:#}"),
                    );
                }
            }
        }
        if count < limit.requested && !reported {
            limit.report_for("packing", count.max(1), &reason);
        }
    }
    let mut out = Packing {
        groups: Vec::new(),
        measured: Boundaries::new(),
        timings: Vec::new(),
        workers,
    };
    for (chunk, result) in chunks.iter().zip(results) {
        let packed = match result {
            Some(packed) => packed,
            None => pack_chunk(units, chunk, budget, source.as_deref_mut(), singletons)?,
        };
        for diagnostic in packed.diagnostics {
            eprintln!("{diagnostic}");
        }
        if !chunk.oversized {
            out.timings.push(PackingChunkTiming {
                units: chunk.units.len(),
                singleton_rows: chunk
                    .units
                    .iter()
                    .fold(0u64, |sum, &i| sum.saturating_add(units[i].work.rows)),
                batches: packed.groups.len(),
                elapsed: packed.elapsed,
            });
        }
        out.groups.extend(packed.groups);
        for (group, boundary) in packed.measured {
            ensure!(
                out.measured.insert(group, boundary).is_none(),
                "duplicate checked packing group"
            );
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chunk_rows_reset_at_oversized_units_and_preserve_indivisible_units() {
        let units = [6, 6, 2, 20, 3, 3, 4]
            .into_iter()
            .enumerate()
            .map(|(index, rows)| Unit {
                index,
                entries: vec![],
                cores: vec![],
                deps: vec![],
                work: super::super::Work::new(rows, 0),
                reason: None,
            })
            .collect::<Vec<_>>();
        let selected = [0, 1, 2, 3, 4, 5, 6];
        let (cut, limited) = chunks(&selected, &units, 10, |i| i == 2);
        assert!(limited);
        assert_eq!(
            cut.iter().map(|c| c.units).collect::<Vec<_>>(),
            [&[0][..], &[1], &[2], &[3], &[4, 5, 6]]
        );
        assert!(cut[2].oversized);
        let (legacy, limited) = chunks(&selected, &units, 0, |i| i == 2);
        assert!(!limited);
        assert_eq!(
            legacy.iter().map(|c| c.units).collect::<Vec<_>>(),
            [&[0, 1][..], &[2], &[3, 4, 5, 6]]
        );
    }

    #[test]
    fn packed_certificate_is_independent_of_earlier_emissions() -> Result<()> {
        let input =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let indices = [0, 1, 6];
        let mut fresh = Source::new(&input)?;
        let expected = serde_json::to_vec(&fresh.emit(&indices, 1000)?)?;
        let mut reused = Source::new(&input)?;
        reused.emit(&[7, 8], 1000)?;
        reused.emit(&[3, 4], 1000)?;
        assert_eq!(serde_json::to_vec(&reused.emit(&indices, 1000)?)?, expected);
        Ok(())
    }
}
