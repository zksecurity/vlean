use super::{
    fork_workers::{wait_for_coordinator_threads, IndexedReply, Job, ProcessPool},
    measure_boundary, on_planner_stack, pack, Budget, MeasuredBoundary, PhaseTimer,
    RecordedBoundary, Source, Unit, WorkerLimit,
};
use crate::pipeline::{self, Candidates};
use eyre::{ensure, eyre, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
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
    measured: Vec<(Vec<usize>, MeasuredBoundary, Option<u64>)>,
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

type Boundaries = HashMap<Vec<usize>, (MeasuredBoundary, Option<PathBuf>)>;
type BoundariesForUnits = HashMap<usize, MeasuredBoundary>;

fn pack_chunk(
    units: &[Unit],
    chunk: &Chunk<'_>,
    budget: Budget,
    source: Option<&mut Source>,
    singletons: &HashMap<usize, MeasuredBoundary>,
    staging: Option<(&Candidates, &Path)>,
) -> Result<PackedChunk> {
    pack_chunk_with(
        units,
        chunk,
        budget,
        source.map(|src| {
            move |group: &[usize], phase: &mut PhaseTimer| {
                measure_boundary(src, units, group, budget, phase)
            }
        }),
        singletons,
        staging,
    )
}

fn pack_chunk_with(
    units: &[Unit],
    chunk: &Chunk<'_>,
    budget: Budget,
    record: Option<impl FnMut(&[usize], &mut PhaseTimer) -> Result<RecordedBoundary>>,
    singletons: &HashMap<usize, MeasuredBoundary>,
    staging: Option<(&Candidates, &Path)>,
) -> Result<PackedChunk> {
    let mut phase = PhaseTimer::start();
    let mut measured = HashMap::new();
    let mut diagnostics = Vec::new();
    let groups = if chunk.oversized {
        Ok(vec![chunk.units.to_vec()])
    } else if let Some(mut record) = record {
        let mut probe = |group: &[usize], confirmed: usize| {
            let (boundary, padded, recorded) = if let [i] = group {
                (
                    singletons
                        .get(i)
                        .ok_or_else(|| eyre!("missing replayed unit"))?
                        .clone(),
                    None,
                    None,
                )
            } else {
                let replay = record(group, &mut phase)?;
                (
                    replay.measured,
                    Some(replay.padded),
                    Some(replay.certificate),
                )
            };
            let work = boundary.1;
            if confirmed != 0 {
                measured.remove(&group[..confirmed]);
            }
            if let Some((candidates, staging)) = staging {
                let dir = staging.join(group[0].to_string());
                candidates.note_failure((|| {
                    // A successful refill supersedes its prefix before a new
                    // temporary file can occupy the same candidate slot.
                    if confirmed != 0 {
                        Candidates::discard(&dir)?;
                    }
                    if let Some(cert) = recorded {
                        let key = pipeline::certificate_key(
                            boundary.0.iter().copied(),
                            group.iter().flat_map(|&i| units[i].cores.iter().copied()),
                        )?;
                        candidates.write_at(&dir, &key, &cert);
                    }
                    Ok(())
                })());
            }
            measured.insert(group.to_vec(), (boundary, padded));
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
        if let Some((candidates, dir)) = staging {
            candidates.note_failure(Candidates::discard(dir));
        }
        if diagnostics.is_empty() {
            error
        } else {
            error.wrap_err(diagnostics.join("\n"))
        }
    })?;
    // Only final groups can contribute a boundary to ordered replay.
    let final_groups: HashSet<_> = groups.iter().collect();
    measured.retain(|group, _| {
        let keep = final_groups.contains(group);
        if let Some((candidates, dir)) = staging.filter(|_| !keep) {
            candidates.note_failure(Candidates::discard(&dir.join(group[0].to_string())));
        }
        keep
    });
    Ok(PackedChunk {
        groups,
        measured: measured
            .into_iter()
            .map(|(group, (boundary, padded))| (group, boundary, padded))
            .collect(),
        diagnostics,
        elapsed: phase.elapsed(),
    })
}

fn validate_chunk(
    chunk: &Chunk<'_>,
    packed: &PackedChunk,
    units: &[Unit],
    singletons: &BoundariesForUnits,
    budget: Budget,
) -> Result<()> {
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
    let providers: HashMap<_, _> = chunk
        .units
        .iter()
        .flat_map(|&index| units[index].cores.iter().map(move |core| (core, index)))
        .collect();
    let mut ready = HashSet::new();
    for &index in packed.groups.iter().flatten() {
        ensure!(
            units[index].deps.iter().all(|dep| {
                providers
                    .get(dep)
                    .is_none_or(|provider| ready.contains(provider))
            }),
            "packing worker placed a dependency after its user"
        );
        ready.insert(index);
    }
    let groups: HashSet<_> = packed.groups.iter().collect();
    let mut checked = HashSet::new();
    for (group, (imports, work), padded) in &packed.measured {
        ensure!(checked.insert(group), "duplicate checked packing group");
        ensure!(
            groups.contains(group),
            "checked boundary is outside the returned packing groups"
        );
        ensure!(
            work.rows > 0 && work.fits(budget),
            "checked packing group exceeds budget"
        );
        if let [index] = group.as_slice() {
            let (expected_imports, expected_work) = singletons
                .get(index)
                .ok_or_else(|| eyre!("missing replayed unit"))?;
            ensure!(
                padded.is_none()
                    && imports == expected_imports
                    && work.rows == expected_work.rows
                    && work.expressions == expected_work.expressions,
                "packing worker changed a checked singleton"
            );
        } else {
            let padded = padded.ok_or_else(|| eyre!("missing packed trace size"))?;
            ensure!(padded > 0, "empty packed trace");
            budget.check_padded(padded)?;
        }
    }
    Ok(())
}

// Check the worker's measured boundaries in replay order before allowing
// ordinary replay to bisect locally recorded groups. A successful group
// publishes all of its unit cores, including after local bisection.
fn verify_worker_imports(
    packed: &PackedChunk,
    units: &[Unit],
    before: &HashSet<super::Words>,
) -> Result<()> {
    let measured: HashMap<_, _> = packed
        .measured
        .iter()
        .map(|(group, (imports, _), _)| (group, imports))
        .collect();
    let mut within_chunk = HashSet::new();
    for group in &packed.groups {
        if let Some(imports) = measured.get(group) {
            ensure!(
                imports
                    .iter()
                    .all(|core| before.contains(core) || within_chunk.contains(core)),
                "unavailable external import in packing worker reply"
            );
        }
        within_chunk.extend(group.iter().flat_map(|&i| units[i].cores.iter().copied()));
    }
    Ok(())
}

fn groups_follow_export_order(packed: &PackedChunk) -> bool {
    packed
        .groups
        .iter()
        .all(|group| group.windows(2).all(|pair| pair[0] < pair[1]))
}

fn run_workers(
    mut pool: ProcessPool<Reply>,
    chunks: &[Chunk<'_>],
    results: &mut [Option<PackedChunk>],
    limit: WorkerLimit,
    candidates: Option<&Candidates>,
    validate: impl Fn(usize, &PackedChunk) -> Result<()>,
) -> Result<()> {
    use super::fork_workers::{Completion, PoolEvent, Worker};

    fn retry(index: usize, error: &eyre::Report) {
        eprintln!("packing chunk {index}: {error:#}. Retrying in the coordinator");
    }

    let mut jobs = (0..chunks.len()).filter(|&i| !chunks[i].oversized);
    let mut active = 0;
    let mut live = pool.workers.len();
    let mut retire = |worker: &mut Worker, index: usize, error: eyre::Report| {
        retry(index, &error);
        worker.terminate();
        worker.reap();
        if let Some(candidates) = candidates {
            candidates.note_failure(Candidates::discard(&candidates.chunk(index)));
        }
        live -= 1;
        limit.report_for("packing", live, "worker retired");
    };
    let mut submit = |worker: &mut Worker| {
        let Some(index) = jobs.next() else {
            return Ok(false);
        };
        worker
            .dispatch
            .as_ref()
            .ok_or_else(|| (index, eyre!("packing worker unavailable")))?
            .send(index)
            .map_err(|error| (index, eyre!("packing worker dispatch failed: {error}")))?;
        worker.job = Some(Job {
            index,
            start: Instant::now(),
        });
        Ok(true)
    };
    for worker in &mut pool.workers {
        match submit(worker) {
            Ok(sent) => active += usize::from(sent),
            Err((index, error)) => retire(worker, index, error),
        }
    }
    while active > 0 {
        let event = match pool.wait(|_| true) {
            Ok(PoolEvent::Reply(event)) => event,
            Ok(PoolEvent::Stopped { slot, index }) => Completion::stopped(slot, index),
            Ok(PoolEvent::Idle) => continue,
            Err(error) => {
                for worker in &mut pool.workers {
                    if let Some(job) = worker.job.take() {
                        retire(
                            worker,
                            job.index,
                            eyre!("packing worker disconnected: {error}"),
                        );
                    }
                }
                break;
            }
        };
        let worker = &mut pool.workers[event.slot];
        // A stopped worker may have had a terminal frame in flight when retired.
        if worker.job.is_none() && worker.dispatch.is_none() {
            continue;
        }
        let index = event.index;
        ensure!(
            worker.job.take().is_some_and(|job| job.index == index),
            "unexpected completion for packing chunk {index}"
        );
        active -= 1;
        let packed = event
            .reply
            .and_then(|reply| reply.result.map_err(eyre::Report::msg))
            .and_then(|packed| {
                validate(index, &packed)?;
                Ok(packed)
            });
        match packed {
            Ok(packed) => {
                if groups_follow_export_order(&packed) {
                    ensure!(
                        results[index].replace(packed).is_none(),
                        "duplicate packing chunk {index}"
                    );
                } else {
                    // The ready queue can prefer a newly released unit. Run
                    // this chunk locally while keeping its worker available.
                    if let Some(candidates) = candidates {
                        candidates.note_failure(Candidates::discard(&candidates.chunk(index)));
                    }
                    eprintln!(
                        "packing chunk {index}: recomputing locally to preserve serial order"
                    );
                }
                match submit(worker) {
                    Ok(sent) => active += usize::from(sent),
                    Err((index, error)) => retire(worker, index, error),
                }
            }
            Err(error) => retire(worker, index, error),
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

#[allow(clippy::too_many_arguments)]
pub(super) fn pack_selected(
    mut source: Option<&mut Source>,
    units: &[Unit],
    chunks: &[Chunk<'_>],
    singletons: &HashMap<usize, MeasuredBoundary>,
    budget: Budget,
    limit: Option<WorkerLimit>,
    export_private_mib: Option<u64>,
    mut before: HashSet<super::Words>,
    candidates: Option<&Candidates>,
) -> Result<Packing> {
    let mut results: Vec<Option<PackedChunk>> = (0..chunks.len()).map(|_| None).collect();
    let jobs = chunks.iter().filter(|c| !c.oversized).count();
    let mut workers = 0;
    if let (Some(limit), Some(src)) = (limit.filter(|_| jobs > 1), source.as_deref_mut()) {
        // Allow for trace scratch and private export pages when a worker rewinds.
        let reserve = (256 + budget.recording_limit().div_ceil(128)).max(512);
        let (mut count, mut reason) = limit.bounded_count(
            jobs,
            export_private_mib.map(|export| reserve.saturating_add(export)),
            "packing chunk count",
        );
        let mut reported = false;
        if count > 1 && !wait_for_coordinator_threads() {
            count = 1;
            reason = "cannot verify a single-threaded packing coordinator".into();
        }
        if count > 1 {
            match ProcessPool::start("packing", count, |index| {
                let chunk = chunks
                    .get(index)
                    .ok_or_else(|| eyre!("unknown packing chunk {index}"))?;
                let staging = candidates.map(|candidates| candidates.chunk(index));
                let result = pack_chunk(
                    units,
                    chunk,
                    budget,
                    Some(src),
                    singletons,
                    candidates.zip(staging.as_deref()),
                )
                .map_err(|error| format!("{error:#}"));
                Ok(Reply { index, result })
            }) {
                Ok(pool) => {
                    workers = count;
                    run_workers(
                        pool,
                        chunks,
                        &mut results,
                        limit,
                        candidates,
                        |index, packed| {
                            validate_chunk(&chunks[index], packed, units, singletons, budget)
                        },
                    )?;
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
    for (index, (chunk, mut result)) in chunks.iter().zip(results).enumerate() {
        let staging = candidates.map(|candidates| candidates.chunk(index));
        if let Some(packed) = &result {
            if let Err(error) = verify_worker_imports(packed, units, &before) {
                eprintln!("packing chunk {index}: {error:#}. Retrying in the coordinator");
                if let Some((candidates, dir)) = candidates.zip(staging.as_deref()) {
                    candidates.note_failure(Candidates::discard(dir));
                }
                result = None;
            }
        }
        before.extend(
            chunk
                .units
                .iter()
                .flat_map(|&i| units[i].cores.iter().copied()),
        );

        let packed = match result {
            Some(packed) => packed,
            None if limit.is_some() => on_planner_stack(|| {
                pack_chunk(
                    units,
                    chunk,
                    budget,
                    source.as_deref_mut(),
                    singletons,
                    candidates.zip(staging.as_deref()),
                )
            })?,
            None => pack_chunk(
                units,
                chunk,
                budget,
                source.as_deref_mut(),
                singletons,
                candidates.zip(staging.as_deref()),
            )?,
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
        for (group, boundary, padded) in packed.measured {
            let dir = staging
                .as_ref()
                .filter(|_| padded.is_some())
                .map(|d| d.join(group[0].to_string()));
            ensure!(
                out.measured.insert(group, (boundary, dir)).is_none(),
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
    fn checked_chunk_reply_has_to_match_the_replay_contract() -> Result<()> {
        use super::super::Work;
        let units = (0..2)
            .map(|index| Unit {
                index,
                entries: vec![],
                cores: vec![],
                deps: vec![],
                work: Work::new(6, 2),
                reason: None,
            })
            .collect::<Vec<_>>();
        let chunk = Chunk {
            units: &[0, 1],
            oversized: false,
        };
        let budget = Budget {
            rows: 12,
            memory_mib: 2048,
        };
        let mut packed = PackedChunk {
            groups: vec![vec![0, 1]],
            diagnostics: vec![],
            elapsed: Duration::ZERO,
            measured: vec![(vec![0, 1], (vec![], Work::new(12, 3)), Some(12))],
        };
        let singletons = HashMap::new();
        validate_chunk(&chunk, &packed, &units, &singletons, budget)?;
        packed.groups[0].reverse();
        assert!(!groups_follow_export_order(&packed));
        packed.groups[0].reverse();
        packed.measured[0].0 = vec![0];
        assert!(validate_chunk(&chunk, &packed, &units, &singletons, budget).is_err());
        packed.measured[0].0 = vec![0, 1];

        let import = [7; 8];
        packed.measured[0].1 .0.push(import);
        assert!(verify_worker_imports(&packed, &units, &HashSet::new()).is_err());
        verify_worker_imports(&packed, &units, &HashSet::from([import]))?;

        packed.measured[0].1 .1.rows = 999_999_999;
        assert!(validate_chunk(&chunk, &packed, &units, &singletons, budget).is_err());
        packed.measured[0].1 .1.rows = 12;
        packed.measured[0].2 = Some(999_999_999);
        assert!(validate_chunk(&chunk, &packed, &units, &singletons, budget).is_err());
        Ok(())
    }

    fn certificate_run_dir(label: &str) -> Result<PathBuf> {
        use std::fs;
        // Cargo exposes CARGO_TARGET_TMPDIR to integration tests. Use
        // the same directory for this unit test.
        let exe = std::env::current_exe()?;
        let target = exe
            .ancestors()
            .find(|path| path.join(".rustc_info.json").is_file())
            .ok_or_else(|| eyre!("cannot locate Cargo's target directory"))?
            .join("tmp");
        fs::create_dir_all(&target)?;
        let run = (0..)
            .map(|n| target.join(format!("{label}-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(error) => panic!("cannot create {}: {error}", path.display()),
            })
            .unwrap();
        Ok(run)
    }

    #[test]
    fn failed_candidate_write_leaves_the_plan_usable() -> Result<()> {
        use super::super::{records, select, Mode, Planning, Selection};
        use std::fs;

        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let input = root.join("../../tests/lean/PhaseA.ndjson");
        let coverage = records(&[root.join("tests/data/phase-a.ndjson")])?;
        let run = certificate_run_dir("certificate-write")?;
        let candidates = Candidates::new(&run)?;
        fs::create_dir(run.join("certificates"))?;
        fs::write(run.join("certificates/packing"), b"blocks staging writes")?;

        let budget = Budget {
            rows: 48,
            memory_mib: 10240,
        };
        let (plan, _) = select(
            &input,
            &coverage,
            budget,
            Mode::Strict,
            None,
            &Selection::default(),
            Planning::Serial,
            Some(&candidates),
        )?;
        let (baseline, _) = select(
            &input,
            &coverage,
            budget,
            Mode::Strict,
            None,
            &Selection::default(),
            Planning::Serial,
            None,
        )?;
        assert_eq!(serde_json::to_vec(&plan)?, serde_json::to_vec(&baseline)?);
        assert!(!candidates.writes_enabled());
        fs::remove_file(run.join("certificates/packing"))?;
        let cert = Source::new(&input)?.emit(&[0], 1000)?;
        candidates.write(&"0".repeat(64), &cert);
        assert!(fs::read_dir(run.join("certificates"))?.next().is_none());
        pipeline::save_locked_plan(&run, &plan)?;
        let timing = pipeline::prune_certificates(&plan, &run)?;
        assert_eq!(timing.kept, 0);
        assert_eq!(timing.missing, plan.batches.len());
        fs::remove_dir_all(run)?;
        Ok(())
    }

    #[test]
    fn refill_and_bisection_bound_certificate_files() -> Result<()> {
        use super::super::{check_replay_imports, replay_groups, Work};
        use std::fs;

        let run = certificate_run_dir("certificate-bound")?;
        let candidates = Candidates::new(&run)?;
        let chunk_dir = candidates.chunk(0);
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let cert = Source::new(&input)?.emit(&[0], 1000)?;
        let units: Vec<_> = (0..8)
            .map(|index| Unit {
                index,
                entries: vec![],
                cores: vec![[index as u32; 8]],
                deps: vec![],
                work: Work::new(4, 0),
                reason: None,
            })
            .collect();
        let selected: Vec<_> = (0..units.len()).collect();
        let chunk = Chunk {
            units: &selected,
            oversized: false,
        };
        let budget = Budget {
            rows: 10,
            memory_mib: 2048,
        };

        pipeline::CERTIFICATE_FILE_SAMPLES.with_borrow_mut(|samples| {
            *samples = Some((run.join("certificates"), Vec::new()));
        });
        let packed = pack_chunk_with(
            &units,
            &chunk,
            budget,
            Some(|group: &[usize], _: &mut PhaseTimer| {
                ensure!(group.len() < 5, "over memory budget");
                Ok(RecordedBoundary {
                    measured: (
                        if group[0] == 0 { vec![[30; 8]] } else { vec![] },
                        Work::new(2, 0),
                    ),
                    padded: 12,
                    certificate: cert.clone(),
                })
            }),
            &HashMap::new(),
            Some((&candidates, &chunk_dir)),
        )?;
        assert_eq!(packed.groups, [vec![0, 1, 2, 3], vec![4, 5, 6, 7]]);
        assert!(!packed.diagnostics.is_empty());

        let mut measured: HashMap<_, _> = packed
            .measured
            .into_iter()
            .map(|(group, (imports, _), _)| (group, imports))
            .collect();
        let mut before = HashSet::new();
        let mut chosen = Vec::new();
        replay_groups(packed.groups, |group| {
            let exports = group.iter().flat_map(|&i| units[i].cores.iter().copied());
            if let Some(imports) = measured.remove(group) {
                let dir = chunk_dir.join(group[0].to_string());
                assert!(dir.is_dir());
                check_replay_imports(&imports, &before, Some((&candidates, &dir)))?;
                candidates.publish(&dir, &pipeline::certificate_key(imports, exports.clone())?)?;
            } else {
                assert!(!chunk_dir.join("0").exists());
                candidates.write(&pipeline::certificate_key([], exports.clone())?, &cert);
            }
            before.extend(exports);
            chosen.push(group.to_vec());
            Ok(())
        })?;
        let (_, counts) = pipeline::CERTIFICATE_FILE_SAMPLES
            .with_borrow_mut(Option::take)
            .unwrap();
        assert_eq!(chosen, [vec![0, 1], vec![2, 3], vec![4, 5, 6, 7]]);
        // Observe the temporary certificate before every rename, including
        // when replacing the two prefixes and when recording the split halves.
        assert_eq!(counts, [1, 1, 2, 2, 2, 3]);
        fs::remove_dir_all(run)?;
        Ok(())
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
