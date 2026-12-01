use super::{
    fork_workers::{wait_for_coordinator_threads, IndexedReply, ProcessPool},
    measure_boundary, on_planner_stack, pack, Budget, MeasuredBoundary, PhaseTimer, Source, Unit,
    WorkerLimit,
};
use crate::pipeline::{self, Candidates};
use eyre::{ensure, eyre, Result};
use serde::{Deserialize, Serialize};
use std::{
    collections::{HashMap, HashSet},
    fs::File,
    io::{self, Write},
    os::fd::AsFd,
    path::{Path, PathBuf},
    time::Duration,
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
    isolated: impl Fn(usize) -> bool,
) -> (Vec<Chunk<'a>>, bool) {
    let mut out = Vec::new();
    let mut used_limit = false;
    let boundary = |index| oversized(index) || isolated(index);
    for range in selected.chunk_by(|a, b| !boundary(*a) && !boundary(*b)) {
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

#[allow(clippy::too_many_arguments)]
fn pack_chunk(
    units: &[Unit],
    chunk: &Chunk<'_>,
    budget: Budget,
    source: Option<&mut Source>,
    singletons: &HashMap<usize, MeasuredBoundary>,
    staging: Option<(&Candidates, &Path)>,
    capture_diagnostics: bool,
    progress_output: Option<&File>,
) -> Result<PackedChunk> {
    let mut phase = PhaseTimer::start();
    let mut measured: HashMap<Vec<usize>, (MeasuredBoundary, Option<u64>)> = HashMap::new();
    let mut diagnostics = Vec::new();
    let replayed = source.is_some();
    let mut progress =
        progress_output.map(|out| (crate::timing::Progress::new("packing_chunk"), out));
    let mut measured_units = 0;
    let mut measured_rows = 0;
    let mut groups = if chunk.oversized {
        Ok(vec![chunk.units.to_vec()])
    } else if let Some(source) = source {
        let mut probe = |proposal: &[usize], confirmed: usize| {
            let mut ordered = proposal.to_vec();
            ordered.sort_unstable();
            let group = ordered.as_slice();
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
                let replay = measure_boundary(source, units, group, budget, &mut phase)?;
                (
                    replay.measured,
                    Some(replay.padded),
                    Some(replay.certificate),
                )
            };
            let work = boundary.1;
            let previous = (confirmed != 0).then(|| {
                let mut previous = proposal[..confirmed].to_vec();
                previous.sort_unstable();
                if let Some(((_, old), _)) = measured.remove(&previous) {
                    measured_units -= previous.len();
                    measured_rows -= old.rows;
                }
                previous[0]
            });
            if let Some((candidates, staging)) = staging {
                let dir = staging.join(group[0].to_string());
                candidates.note_failure((|| {
                    // A successful refill supersedes its prefix before a new
                    // temporary file can occupy the same candidate slot.
                    if let Some(previous) = previous {
                        Candidates::discard(&staging.join(previous.to_string()))?;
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
            measured_units += group.len();
            measured_rows += work.rows;
            if let Some((progress, out)) = &mut progress {
                progress.update_with(measured_units, chunk.units.len(), measured_rows, |event| {
                    let line = format!("{event}\n");
                    let _ = out.write_all(line.as_bytes());
                });
            }
            Ok(work)
        };
        pack(
            units,
            chunk.units,
            budget,
            Some(&mut probe),
            capture_diagnostics.then_some(&mut diagnostics),
        )
    } else {
        pack(
            units,
            chunk.units,
            budget,
            None,
            capture_diagnostics.then_some(&mut diagnostics),
        )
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
    if replayed {
        for group in &mut groups {
            group.sort_unstable();
        }
    }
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

fn run_workers(
    pool: ProcessPool<Reply>,
    chunks: &[Chunk<'_>],
    results: &mut [Option<PackedChunk>],
    limit: WorkerLimit,
    candidates: Option<&Candidates>,
    validate: impl Fn(usize, &PackedChunk) -> Result<()>,
) -> Result<()> {
    pool.run_jobs(
        (0..chunks.len()).filter(|&i| !chunks[i].oversized),
        |index, reply| {
            let packed = reply.result.map_err(eyre::Report::msg)?;
            validate(index, &packed)?;
            ensure!(
                results[index].replace(packed).is_none(),
                "duplicate packing chunk {index}"
            );
            Ok(())
        },
        |index, error, live| {
            eprintln!("packing chunk {index}: {error:#}. Retrying in the coordinator");
            if let Some(candidates) = candidates {
                candidates.note_failure(Candidates::discard(&candidates.chunk(index)));
            }
            limit.report_for("packing", live, "worker retired");
        },
    )
}

pub(super) struct Packing {
    pub groups: Vec<Vec<usize>>,
    pub measured: Boundaries,
    pub timings: Vec<PackingChunkTiming>,
    pub workers: usize,
    pub coordinator_retries: usize,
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
    let mut progress = crate::timing::Progress::new("packing");
    // Forked workers suppress diagnostics. Keep a separate descriptor for progress lines.
    let progress_output = candidates
        .and_then(|_| io::stderr().as_fd().try_clone_to_owned().ok())
        .map(File::from);
    let progress_output = progress_output.as_ref();
    let total = chunks.iter().map(|c| c.units.len()).sum();
    if candidates.is_some() {
        progress.update(0, total, 0);
    }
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
                    true,
                    progress_output,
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
        coordinator_retries: 0,
    };
    let mut done = 0;
    let mut rows = 0;
    for (index, (chunk, mut result)) in chunks.iter().zip(results).enumerate() {
        if candidates.is_some() && index != 0 {
            progress.update(done, total, rows);
        }
        done += chunk.units.len();
        rows += chunk.units.iter().map(|&i| units[i].work.rows).sum::<u64>();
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

        if workers > 0 && !chunk.oversized && result.is_none() {
            out.coordinator_retries += 1;
        }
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
                    false,
                    progress_output,
                )
            })?,
            None => pack_chunk(
                units,
                chunk,
                budget,
                source.as_deref_mut(),
                singletons,
                candidates.zip(staging.as_deref()),
                false,
                progress_output,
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
    if candidates.is_some() && total != 0 {
        progress.update(done, total, rows);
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
        let (cut, limited) = chunks(&selected, &units, 10, |i| i == 2, |_| false);
        assert!(limited);
        assert_eq!(
            cut.iter().map(|c| c.units).collect::<Vec<_>>(),
            [&[0][..], &[1], &[2], &[3], &[4, 5, 6]]
        );
        assert!(cut[2].oversized);
        let (legacy, limited) = chunks(&selected, &units, 0, |i| i == 2, |_| false);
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
        // A nonmonotone group can still obey dependency order.
        packed.groups[0].reverse();
        packed.measured[0].0.reverse();
        validate_chunk(&chunk, &packed, &units, &singletons, budget)?;
        packed.measured[0].0 = vec![0];
        assert!(validate_chunk(&chunk, &packed, &units, &singletons, budget).is_err());
        packed.measured[0].0 = vec![1, 0];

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
        let stored = pipeline::save_locked(&run, &plan)?;
        let timing = pipeline::prune_certificates(&stored, &run)?;
        assert_eq!(timing.kept, 0);
        assert_eq!(timing.missing, plan.batches.len());
        fs::remove_dir_all(run)?;
        Ok(())
    }

    #[test]
    fn refill_and_bisection_bound_certificate_files() -> Result<()> {
        use super::super::{plan_selected_in, records, Mode, Selection, REJECT_STAGED_BOUNDARY};
        use std::fs;

        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let input = root.join("../../tests/lean/PhaseA.ndjson");
        let coverage = records(&[root.join("tests/data/phase-a.ndjson")])?;
        let run = certificate_run_dir("certificate-bound")?;
        // At 50 rows, the merged PhaseA trace exercises the refill of the first packed prefix.
        let budget = Budget {
            rows: 50,
            memory_mib: 10240,
        };
        pipeline::CERTIFICATE_FILE_SAMPLES.with_borrow_mut(|samples| {
            *samples = Some((run.join("certificates"), Vec::new()));
        });
        REJECT_STAGED_BOUNDARY.set(true);
        let selected = unsafe {
            plan_selected_in(
                &input,
                &run,
                &coverage,
                budget,
                Mode::Strict,
                None,
                &Selection::default(),
                None,
            )
        };
        let (_, counts) = pipeline::CERTIFICATE_FILE_SAMPLES
            .with_borrow_mut(Option::take)
            .unwrap();
        assert!(!REJECT_STAGED_BOUNDARY.replace(false));
        let (plan, timings) = selected?;
        assert_eq!(plan.batches.len(), 5);
        let certs = timings.certificates.unwrap();
        assert_eq!(certs.kept, 5);
        assert_eq!(certs.missing, 0);
        assert_eq!(fs::read_dir(run.join("certificates"))?.count(), 10);
        // The refill removes its prefix before writing, and the injected
        // budget refusal removes the staged certificate before bisection.
        assert_eq!(counts, [1, 1, 2, 2, 3, 4, 5]);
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
