//! Locked, content-bound planning and publication from a Lean export.
pub use crate::timing::RunTimings;
use crate::{
    pipeline::{self, StoredPlan},
    publication,
    timing::{Job, Progress},
    tree::Arena,
    Budget, Entry, Manifest, Token, WorkerLimit,
};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::time::Instant;
use std::{
    fs,
    io::{self, BufRead, BufReader},
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_verify::{
    wire::{self, Document, Hex, Kind, Record},
    Export,
};

#[derive(Serialize, Deserialize, PartialEq)]
struct Binding {
    software: String,
    export: String,
    initial: Hex,
    rows: u64,
    memory_mib: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    chunk_rows: Option<u64>,
}
struct ExportInput {
    file: fs::File,
    hash: Sha256,
}

impl io::Read for ExportInput {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.file.read(buf)?;
        self.hash.update(&buf[..n]);
        Ok(n)
    }
}

fn checksum(path: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    io::copy(&mut wire::open_input(path)?, &mut hash).wrap_err_with(|| format!("read {path:?}"))?;
    Ok(format!("{:x}", hash.finalize()))
}
fn stamp(path: &Path) -> Result<String> {
    io::read_to_string(wire::open_input(path)?).wrap_err_with(|| format!("read {path:?}"))
}
fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(BufReader::new(wire::open_input(
        path,
    )?))?)
}
fn write<T: Serialize>(path: &Path, value: &T) -> Result<()> {
    pipeline::publish(path, |w| Ok(serde_json::to_writer(w, value)?))
}
fn base_manifest(doc: &Document) -> Result<Manifest> {
    let words = |d: Hex| h::to_u32s(&d.digest());
    let mut sets: Vec<Vec<crate::Words>> = Vec::new();
    let mut before = Vec::new();
    for r in &doc.records()[1..] {
        before.push(match r {
            Record::Leaf {
                name,
                address,
                info,
                set,
                ..
            } => Token::Entry(Entry {
                name: name.clone(),
                address: words(*address),
                info: words(*info),
                axioms: sets[*set].clone(),
            }),
            Record::Set { axioms, .. } => {
                sets.push(axioms.iter().copied().map(words).collect::<Vec<_>>());
                continue;
            }
            Record::Node {} => Token::Branch,
            Record::Empty {} => Token::Empty,
            _ => eyre::bail!("expected fully expanded initial layout"),
        });
    }
    Ok(Manifest {
        before,
        before_root: words(doc.after),
        after_root: words(doc.after),
        after: None,
        library_base: None,
        batches: vec![],
        subtrees: vec![],
    })
}
#[derive(Clone, Default, Deserialize, Serialize)]
struct Recovery {
    isolated: std::collections::HashSet<usize>,
    failed: std::collections::HashMap<usize, String>,
}
#[derive(Deserialize, Serialize)]
struct PlanStamp {
    records: String,
    plan: String,
    recovery: Recovery,
}
/// Prepare the export coverage or save the ordered plan in its memory scope.
///
/// # Safety
///
/// With `workers` set, call on the process main thread before starting any
/// background work. The process must be single-threaded at each fork.
pub unsafe fn prepare_worker(
    input: &Path,
    run: &Path,
    stage: &str,
    workers: Option<WorkerLimit>,
) -> Result<()> {
    let timings = Job::start();
    let scope = pipeline::scope_directory()?;
    let result = (|| {
        let config: Binding = timings.measure("input_read", || read(&run.join("binding.json")))?;
        pipeline::check_scope(&scope, config.memory_mib)?;
        let budget = Budget {
            rows: config.rows,
            memory_mib: config.memory_mib,
        };
        let doc = timings.measure("input_read", || Document::load(&run.join("initial.vlist")))?;
        let base = base_manifest(&doc)?;
        let records = run.join("records.ndjson");
        match stage {
            "record" => {
                let mut a = Arena::default();
                a.read(&base)?;
                let cores = a.entries.keys().map(h::to_u32s).collect();
                let mut progress = Progress::new("record");
                let measured = vlean_coverage::record(
                    input,
                    &run.join("units.ndjson"),
                    &records,
                    1 << 20,
                    &cores,
                    |done, total, rows| progress.update(done, total, rows),
                )?;
                timings.account("input_read", measured.input_read);
                timings.account("native_check", measured.native_check);
                timings.account("output_write", measured.output_write);
            }
            "plan" | "recover-plan" => {
                let recovery: Recovery = if stage == "recover-plan" {
                    read(&run.join("recovery.json"))?
                } else {
                    Recovery::default()
                };
                let records = timings.measure("input_read", || crate::records(&[records]))?;
                let selection = crate::Selection {
                    chunk_rows: config.chunk_rows,
                    isolated: recovery.isolated,
                    failed: recovery.failed,
                    ..Default::default()
                };
                // The workflow supervisor holds the run lock through the scoped worker.
                let start = Instant::now();
                let (_, measured) = unsafe {
                    crate::select::plan_selected_locked(
                        input,
                        run,
                        &records,
                        budget,
                        crate::Mode::Strict,
                        Some(&base),
                        &selection,
                        workers,
                    )
                }?;
                timings.account("input_read", measured.export_load);
                timings.account("keygen", measured.cost_model_setup);
                timings.account("output_write", measured.output_write);
                timings.account(
                    "native_check",
                    start.elapsed().saturating_sub(
                        measured.export_load + measured.cost_model_setup + measured.output_write,
                    ),
                );
                measured.report_to_stderr();
            }
            _ => eyre::bail!("unknown preparation worker"),
        }
        Ok(())
    })();
    timings.report(stage, 0, result.as_ref().ok().map(|_| true), &scope);
    result
}
#[derive(Serialize)]
pub struct Report<'a> {
    pub before: Hex,
    pub after: Hex,
    #[serde(flatten)]
    inventory: &'a crate::Inventory,
    batches: Vec<BatchReport<'a>>,
}
#[derive(Serialize)]
struct BatchReport<'a> {
    members: &'a [String],
    rows: u64,
    memory_mib: u64,
}
pub fn report(p: &crate::Plan) -> Report<'_> {
    report_parts(
        &p.manifest,
        &p.inventory,
        p.batches
            .iter()
            .map(|b| (b.units.as_slice(), b.rows, b.estimate_mib)),
    )
}

pub fn stored_report(p: &StoredPlan) -> Report<'_> {
    report_parts(
        &p.manifest,
        &p.inventory,
        p.batches
            .iter()
            .map(|b| (b.units.as_slice(), b.rows, b.estimate_mib)),
    )
}

fn report_parts<'a>(
    manifest: &Manifest,
    inventory: &'a crate::Inventory,
    batches: impl Iterator<Item = (&'a [String], u64, u64)>,
) -> Report<'a> {
    Report {
        before: h::from_u32s(manifest.before_root).into(),
        after: h::from_u32s(manifest.after_root).into(),
        inventory,
        batches: batches
            .map(|(members, rows, memory_mib)| BatchReport {
                members,
                rows,
                memory_mib,
            })
            .collect(),
    }
}
pub struct Request<'a> {
    pub input: &'a Path,
    pub initial: Option<&'a Path>,
    pub bases: &'a [PathBuf],
    pub budget: Budget,
    pub chunk_rows: Option<u64>,
    pub work: &'a Path,
    pub output: Option<&'a Path>,
    pub partial: bool,
}
// A publication may live alongside the work files, but cannot itself be an
// intermediate that is replaced before the requested proof succeeds.
fn check_output(work: &Path, out: &Path) -> Result<()> {
    let directory = out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let path = directory
        .canonicalize()
        .wrap_err_with(|| format!("output {out:?}"))?
        .join(
            out.file_name()
                .ok_or_else(|| eyre::eyre!("missing publication filename"))?,
        );
    if let Ok(relative) = path.strip_prefix(work.canonicalize()?) {
        let first = relative.iter().next().and_then(|c| c.to_str());
        ensure!(
            !matches!(
                first,
                Some(
                    "after.vlist"
                        | "previous-after.vlist"
                        | "run.lock"
                        | "binding.json"
                        | "export.ndjson"
                        | "initial.vlist"
                        | "records.ndjson"
                        | "units.ndjson"
                        | "record.sha256"
                        | "record.previous"
                        | "plan.json"
                        | "plan.sha256"
                        | "plan.previous"
                        | "manifest.json"
                        | "jobs"
                        | "recovery.json"
                        | "final.proof"
                        | "certificates"
                        | "kernel"
                        | "links"
                        | "joins"
                        | "pieces"
                )
            ),
            "publication output conflicts with a work artifact"
        );
    }
    Ok(())
}
/// Return the completed plan and whether the requested operation succeeded.
pub fn run(req: Request<'_>) -> Result<(StoredPlan, bool)> {
    run_timed(req).map(|(plan, accepted, _)| (plan, accepted))
}

pub fn run_timed(req: Request<'_>) -> Result<(StoredPlan, bool, RunTimings)> {
    let start = Instant::now();
    let mut timings = RunTimings::default();
    let (plan, accepted) = run_inner(req, &mut timings)?;
    timings.seconds = start.elapsed().as_secs_f64();
    timings.packed_rows = plan.batches.iter().map(|b| b.rows).sum();
    timings.units = plan.inventory.covered.len();
    timings.batches = plan.batches.len();
    timings.singleton_rows_per_second = timings.singleton_rows as f64 / timings.seconds;
    Ok((plan, accepted, timings))
}

fn run_inner(req: Request<'_>, timings: &mut RunTimings) -> Result<(StoredPlan, bool)> {
    let start = Instant::now();
    let Request {
        input,
        initial,
        bases,
        budget,
        chunk_rows,
        work,
        output,
        partial,
    } = req;
    budget.validate()?;
    let base = match initial {
        Some(p) => wire::expanded_list_for_output(p, bases, output)?,
        None => Document::from_records(vec![
            Record::header(Kind::List, Hex::empty(), Hex::empty()),
            Record::Empty {},
        ])?,
    };
    let mut source = ExportInput {
        file: wire::open_input(input)?,
        hash: Sha256::new(),
    };
    // Release the parsed tables before the memory-limited recording and planning workers run.
    Export::read(BufReader::new(&mut source))
        .wrap_err_with(|| format!("read {}", input.display()))?;
    let export_hash = format!("{:x}", source.hash.finalize());
    fs::create_dir_all(work).wrap_err_with(|| format!("create {work:?}"))?;
    if let Some(out) = output {
        check_output(work, out)?;
    }
    let lock = pipeline::lock_run(work).wrap_err_with(|| format!("lock {work:?}"))?;
    let exe = PathBuf::from(format!("/proc/{}/exe", std::process::id()));
    let binding = Binding {
        software: checksum(&exe)?,
        export: export_hash,
        initial: base.after,
        rows: budget.rows,
        memory_mib: budget.memory_mib,
        chunk_rows: Some(chunk_rows.unwrap_or_else(|| budget.rows.saturating_mul(11))),
    };
    let after = work.join("after.vlist");
    let pinned = output.is_some() && after.try_exists()?;
    let binding_path = work.join("binding.json");
    let previous = read::<Binding>(&binding_path);
    let same = previous.as_ref().ok() == Some(&binding);
    if pinned && !same {
        let previous = previous.wrap_err_with(|| {
            format!("pinned {after:?} has an unreadable binding {binding_path:?}")
        })?;
        let differences = [
            (binding.software != previous.software, "executable"),
            (binding.export != previous.export, "export"),
            (binding.initial != previous.initial, "initial tree"),
            (binding.rows != previous.rows, "row budget"),
            (binding.memory_mib != previous.memory_mib, "memory budget"),
            (
                binding.chunk_rows != previous.chunk_rows,
                "packing chunk row limit",
            ),
        ]
        .into_iter()
        .filter_map(|(diff, name)| diff.then_some(name))
        .collect::<Vec<_>>()
        .join(", ");
        eyre::bail!("pinned {after:?} has a different {differences}; repeat plan with the new options or choose another --work-dir");
    }
    if !same {
        if after.try_exists()? {
            fs::rename(&after, work.join("previous-after.vlist"))?;
            eprintln!("Replaced pinned plan {after:?}; previous layout is in previous-after.vlist");
        }
        // Invalidating both stamps before installing the new binding survives interruption.
        for stage in ["record", "plan"] {
            let stamp = work.join(format!("{stage}.sha256"));
            if stamp.try_exists()? {
                fs::rename(&stamp, stamp.with_extension("previous"))?;
            }
        }
        write(&binding_path, &binding)?;
    }
    if !same
        || wire::expanded_list(&work.join("initial.vlist"), &[])
            .ok()
            .is_none_or(|d| d.after != base.after)
    {
        base.save(&work.join("initial.vlist"))?;
    }
    // Every worker sees the same export, even if the caller replaces the original file mid-run.
    let snapshot = work.join("export.ndjson");
    if checksum(&snapshot).ok().as_ref() != Some(&binding.export) {
        pipeline::publish(&snapshot, |w| {
            io::copy(&mut wire::open_input(input)?, w)?;
            Ok(())
        })?;
        ensure!(
            checksum(&snapshot)? == binding.export,
            "export changed during snapshot"
        );
    }
    let original_input = input;
    let input = snapshot.as_path();
    let scopes = pipeline::Scopes::new(&exe, input, work, &lock)?;
    let records = work.join("records.ndjson");
    let record_stamp = work.join("record.sha256");
    timings.add("startup", start);
    let stage_start = Instant::now();
    let recorded = checksum(&records).ok();
    if !same || recorded.is_none() || recorded != stamp(&record_stamp).ok() {
        scopes
            .launch("record", 0, budget.memory_mib, None, None)
            .wrap_err_with(|| format!("record export {original_input:?}"))?;
        pipeline::publish(&record_stamp, |w| {
            Ok(io::Write::write_all(w, checksum(&records)?.as_bytes())?)
        })?;
    }
    let records_hash = checksum(&records)?;
    timings.add("record", stage_start);
    let stage_start = Instant::now();
    let plan_file = work.join("plan.json");
    let stamp_path = work.join("plan.sha256");
    let cached = same.then(|| -> Result<PlanStamp> {
        let stamp = read::<PlanStamp>(&stamp_path)
            .wrap_err_with(|| format!("read plan checksum {stamp_path:?}"))?;
        ensure!(stamp.records == records_hash, "coverage checksum differs");
        ensure!(
            checksum(&plan_file)? == stamp.plan,
            "plan index checksum differs"
        );
        pipeline::load(work)?.check_job_files(work)?;
        Ok(stamp)
    });
    let save_state = |recovery: &Recovery| -> Result<()> {
        write(
            &stamp_path,
            &PlanStamp {
                records: records_hash.clone(),
                plan: checksum(&plan_file)?,
                recovery: recovery.clone(),
            },
        )
    };
    let mut recovery = Recovery::default();
    match cached {
        Some(Ok(stamp)) => recovery = stamp.recovery,
        cached => {
            ensure!(!pinned, "pinned plan {plan_file:?} is absent or its checksums differ; repeat plan or choose another --work-dir");
            if let Some(Err(error)) = cached {
                eprintln!("Replanning {plan_file:?}: {error:#}");
            }
            scopes.launch("plan", 0, budget.memory_mib, None, None)?;
            save_state(&recovery)?;
        }
    }
    timings.add("plan", stage_start);
    let mut stage_start = Instant::now();
    let export = Export::read(BufReader::new(wire::open_input(input)?))
        .wrap_err_with(|| format!("read {}", original_input.display()))?;
    loop {
        let p = pipeline::load(work)?;
        ensure!(
            p.assumed.is_empty() && base.after.digest() == h::from_u32s(p.manifest.before_root),
            "initial root {} differs from strict plan {} or contains assumed entries",
            base.after,
            Hex::from(h::from_u32s(p.manifest.before_root))
        );
        // The durable plan is authoritative if a run stopped before writing the manifest.
        let mut manifest_hash = Sha256::new();
        serde_json::to_writer(&mut manifest_hash, &p.manifest)?;
        let manifest_path = work.join("manifest.json");
        if checksum(&manifest_path).ok() != Some(format!("{:x}", manifest_hash.finalize())) {
            write(&manifest_path, &p.manifest)?;
        }
        let clean = p.inventory.excluded.is_empty();
        let list = clean
            .then(|| publication::after_list(&p.manifest, &export, Some(&base)))
            .transpose()?;
        if pinned {
            let old = Document::load(&after)?;
            ensure!(
                old.kind == Kind::List && list.as_ref().is_some_and(|d| d.after == old.after),
                "pinned plan changed"
            );
        }
        if let Some(out) = output {
            if p.batches.is_empty() || (!clean && !partial) {
                timings.singleton_rows = singleton_rows(&p, &records)?;
                return Ok((p, false));
            }
            timings.add("publication_setup", stage_start);
            if let Err(error) = scopes.execute(&p, timings) {
                let recovery_start = Instant::now();
                let Some(&pipeline::KernelFailure(i)) = error.downcast_ref() else {
                    return Err(error);
                };
                if !partial {
                    return Err(error).wrap_err_with(|| {
                        format!(
                            "batch {:?} failed; --partial isolates the failing declaration",
                            p.batches[i].units
                        )
                    });
                }
                if pinned {
                    return Err(error);
                }
                let indices = &p.batches[i].indices;
                if indices.len() == 1 {
                    // A fresh retry of the isolated witness must fail in K too. Signals,
                    // cgroup failures and I/O never qualify as declaration failures.
                    match scopes.retry_kernel(&p, i) {
                        Ok(()) => {
                            timings.add("kernel_retry", recovery_start);
                            stage_start = Instant::now();
                            continue;
                        }
                        Err(e) if e.is::<pipeline::KernelFailure>() => {
                            ensure!(
                                recovery
                                    .failed
                                    .insert(indices[0], format!("{e:#}"))
                                    .is_none(),
                                "failed unit was selected again"
                            );
                        }
                        Err(e) => return Err(e),
                    }
                } else {
                    recovery.isolated.extend(indices);
                }
                write(&work.join("recovery.json"), &recovery)?;
                scopes.launch("recover-plan", 0, budget.memory_mib, None, None)?;
                save_state(&recovery)?;
                timings.add("recover_plan", recovery_start);
                stage_start = Instant::now();
                continue;
            }
            let stage_start = Instant::now();
            // Publish last: an error must preserve an existing -o file.
            if !pinned {
                if let Some(list) = list {
                    list.save(&after)?;
                }
            }
            publication::write_publication(
                &p.manifest,
                &fs::read(work.join("final.proof"))?,
                &export,
                out,
            )?;
            timings.add("publication", stage_start);
        } else if let Some(list) = list {
            list.save(&after)?;
        }
        timings.singleton_rows = singleton_rows(&p, &records)?;
        return Ok((p, true));
    }
}

fn singleton_rows(plan: &StoredPlan, records: &Path) -> Result<u64> {
    #[derive(Deserialize)]
    struct RowCount {
        index: usize,
        rule_rows: Option<u64>,
    }

    // A cut unit can appear in several batches. Count its original recording once.
    let indices: std::collections::HashSet<_> = plan
        .batches
        .iter()
        .flat_map(|batch| batch.indices.iter().copied())
        .collect();
    BufReader::new(wire::open_input(records)?)
        .lines()
        .try_fold(0, |sum, line| {
            let count: RowCount = serde_json::from_str(&line?)?;
            Ok(sum
                + count.rule_rows.unwrap_or_default() * u64::from(indices.contains(&count.index)))
        })
}
