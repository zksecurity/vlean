//! Locked, content-bound planning and publication from a Lean export.
pub use crate::timing::RunTimings;
use crate::{
    pipeline::{self, StoredPlan},
    publication,
    timing::Job,
    Budget, Entry, Manifest, Token, WorkerLimit,
};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::time::Instant;
use std::{
    collections::HashMap,
    fs,
    io::{self, BufRead, BufReader, Read, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
};
use vlean_hash as h;
use vlean_verify::{
    wire::{self, Document, Hex, Kind, Record},
    Export,
};

#[derive(Clone, Serialize, Deserialize, PartialEq)]
struct Binding {
    software: String,
    export: String,
    initial: Hex,
    rows: u64,
    memory_mib: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    record_rows: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    registry: Option<RegistryBinding>,
}
/// The plan depends on the contents of a registry and not on where it is.
#[derive(Clone, Serialize, Deserialize)]
struct RegistryBinding {
    path: PathBuf,
    /// The checksum in the file's footer. Opening the registry verifies it.
    #[serde(with = "footer")]
    sha256: [u8; 32],
}
/// A checksum in hexadecimal.
mod footer {
    use serde::{de::Error, Deserialize, Deserializer, Serializer};
    pub fn serialize<S: Serializer>(bytes: &[u8; 32], s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(&format_args!(
            "{:x}",
            sha2::digest::Output::<sha2::Sha256>::from(*bytes)
        ))
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<[u8; 32], D::Error> {
        let text = String::deserialize(d)?;
        let digits = (text.len() == 64 && text.bytes().all(|b| b.is_ascii_hexdigit()))
            .then(|| std::array::from_fn(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16)));
        let digits: [_; 32] = digits.ok_or_else(|| D::Error::custom("invalid checksum"))?;
        Ok(digits.map(Result::unwrap))
    }
}
impl PartialEq for RegistryBinding {
    fn eq(&self, other: &Self) -> bool {
        self.sha256 == other.sha256
    }
}
impl RegistryBinding {
    fn new(path: &Path) -> Result<Self> {
        let read = || -> Result<_> {
            let path = path.canonicalize()?;
            let mut file = wire::open_input(&path)?;
            let mut footer = [0; 32];
            file.seek(SeekFrom::End(-32))?;
            file.read_exact(&mut footer)?;
            Ok(Self {
                path,
                sha256: footer,
            })
        };
        read().wrap_err_with(|| format!("read registry {}", path.display()))
    }
}
/// Standalone planning has no workflow binding. Keep just the graph
/// reference for subsequent certificate workers, without enabling reuse
/// of recording checkpoints across otherwise unbound runs.
pub(crate) fn pin_graph(run: &Path, graph: Option<(&Path, [u8; 32])>) -> Result<()> {
    let source = run.join("registry-source.json");
    if source.try_exists()? {
        // Only replace an existing pin. Never overwrite a graph at this path.
        read::<RegistryBinding>(&source)?;
    } else if graph.is_none() {
        return Ok(());
    }
    if let Some((path, sha256)) = graph {
        write(
            &source,
            &RegistryBinding {
                path: path.canonicalize()?,
                sha256,
            },
        )
    } else {
        Ok(fs::remove_file(source)?)
    }
}

/// The same graph and lowering must be used after a lost certificate.
pub(crate) fn recorded_graph(run: &Path) -> Result<Option<(PathBuf, [u8; 32])>> {
    let path = run.join("binding.json");
    let standalone = run.join("registry-source.json");
    let registry = if path.try_exists()? {
        #[derive(Deserialize)]
        struct Graph {
            registry: Option<RegistryBinding>,
        }
        read::<Graph>(&path)?.registry
    } else if standalone.try_exists()? {
        Some(read::<RegistryBinding>(&standalone)?)
    } else {
        None
    };
    Ok(registry.map(|r| (r.path, r.sha256)))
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

/// Copy an export and add to each omitted theorem the axioms it has in the initial tree. Workers
/// compute the axioms of its dependents from them.
fn write_with_axioms(
    input: &Path,
    omitted: &HashMap<usize, Vec<u32>>,
    output: &Path,
    expected: &str,
) -> Result<()> {
    let mut source = ExportInput {
        file: wire::open_input(input)?,
        hash: Sha256::new(),
    };
    pipeline::publish(output, |w| {
        for (i, line) in BufReader::new(&mut source).lines().enumerate() {
            let line = line?;
            match omitted.get(&(i + 1)) {
                None => writeln!(w, "{line}")?,
                Some(axioms) => {
                    let (_, mut row) = vlean_import::parse_record(&line)?;
                    row["thm"]["axioms"] = serde_json::json!(axioms);
                    writeln!(w, "{row}")?;
                }
            }
        }
        Ok(())
    })?;
    ensure!(
        format!("{:x}", source.hash.finalize()) == expected,
        "export changed during snapshot"
    );
    Ok(())
}

fn checksum(path: &Path) -> Result<String> {
    let mut hash = Sha256::new();
    io::copy(&mut wire::open_input(path)?, &mut hash).wrap_err_with(|| format!("read {path:?}"))?;
    Ok(format!("{:x}", hash.finalize()))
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
#[derive(Clone, Default, Deserialize, Serialize, PartialEq)]
struct Recovery {
    isolated: std::collections::HashSet<usize>,
    failed: std::collections::HashMap<usize, String>,
}
#[derive(Deserialize, Serialize)]
struct PlanStamp {
    plan: String,
    recovery: Recovery,
}

#[derive(Deserialize, Serialize)]
struct PendingRecovery {
    binding: Binding,
    recovery: Recovery,
}
/// Save the ordered plan in its memory scope.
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
    scope_mib: u64,
) -> Result<()> {
    let timings = Job::start();
    let scope = pipeline::scope_directory()?;
    let result = (|| {
        ensure!(
            workers.is_some(),
            "planning requires an isolated recorder and a usable supervisor stack"
        );
        let config: Binding = timings.measure("input_read", || read(&run.join("binding.json")))?;
        ensure!(scope_mib > 0, "invalid planning scope budget");
        pipeline::check_scope(&scope, scope_mib)?;
        let budget = Budget {
            rows: config.rows,
            memory_mib: config.memory_mib,
        };
        let doc = timings.measure("input_read", || Document::load(&run.join("initial.vlist")))?;
        let base = base_manifest(&doc)?;
        let recovery: Recovery = match stage {
            "recover-plan" => {
                let pending: PendingRecovery = read(&run.join("recovery.json"))?;
                ensure!(
                    pending.binding == config,
                    "recovery checkpoint has a different plan binding"
                );
                pending.recovery
            }
            "plan" => Recovery::default(),
            _ => eyre::bail!("unknown preparation worker"),
        };
        let selection = crate::Selection {
            isolated: recovery.isolated,
            failed: recovery.failed,
            record_rows: config.record_rows,
            registry: config.registry.as_ref().map(|r| r.path.clone()),
            registry_checksum: config.registry.as_ref().map(|r| r.sha256),
            ..Default::default()
        };
        // The workflow supervisor holds the run lock through the scoped worker.
        let (_, measured) = timings.measure("planning", || unsafe {
            crate::select::plan_selected_locked(
                input,
                run,
                &crate::Coverage::default(),
                budget,
                crate::Mode::Strict,
                Some(&base),
                &selection,
                workers,
            )
        })?;
        measured.report_to_stderr();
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
    pub record_rows: Option<u64>,
    /// A derivation graph of the same export, to pack and assemble K proofs.
    pub registry: Option<&'a Path>,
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
    timings.estimated_singleton_rows_per_second =
        timings.estimated_singleton_rows as f64 / timings.seconds;
    Ok((plan, accepted, timings))
}

fn run_inner(req: Request<'_>, timings: &mut RunTimings) -> Result<(StoredPlan, bool)> {
    let start = Instant::now();
    let Request {
        input,
        initial,
        bases,
        budget,
        record_rows,
        registry,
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
    let export = Export::read(BufReader::new(&mut source))
        .wrap_err_with(|| format!("read {}", input.display()))?;
    let export_hash = format!("{:x}", source.hash.finalize());
    let omitted = export.omitted_axioms(&base)?;
    ensure!(
        registry.is_none() || omitted.is_empty(),
        "--registry needs an export with every proof"
    );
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
        record_rows,
        registry: registry.map(RegistryBinding::new).transpose()?,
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
                binding.record_rows != previous.record_rows,
                "--record-rows limit",
            ),
            (binding.registry != previous.registry, "registry"),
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
        let stamp = work.join("plan.sha256");
        if stamp.try_exists()? {
            fs::rename(&stamp, stamp.with_extension("previous"))?;
        }
    }
    // The same registry can have moved.
    if !same || registry.is_some() {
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
    if !omitted.is_empty() {
        write_with_axioms(input, &omitted, &snapshot, &binding.export)?;
    } else if checksum(&snapshot).ok().as_ref() != Some(&binding.export) {
        pipeline::publish(&snapshot, |w| {
            io::copy(&mut wire::open_input(input)?, w)?;
            Ok(())
        })?;
        ensure!(
            checksum(&snapshot)? == binding.export,
            "export changed during snapshot"
        );
    }
    let input = snapshot.as_path();
    let scopes = pipeline::Scopes::new(&exe, input, work, &lock)?;
    timings.add("startup", start);
    let stage_start = Instant::now();
    let plan_file = work.join("plan.json");
    let stamp_path = work.join("plan.sha256");
    let cached = same.then(|| -> Result<PlanStamp> {
        let stamp = read::<PlanStamp>(&stamp_path)
            .wrap_err_with(|| format!("read plan checksum {stamp_path:?}"))?;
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
                plan: checksum(&plan_file)?,
                recovery: recovery.clone(),
            },
        )
    };
    let mut recovery = Recovery::default();
    let mut streamed = None;
    let recover_path = work.join("recovery.json");
    let pending = (same && partial && !pinned && output.is_some())
        .then(|| read::<PendingRecovery>(&recover_path).ok())
        .flatten()
        .filter(|pending| pending.binding == binding)
        .map(|pending| pending.recovery);
    match cached {
        Some(Ok(stamp)) if pending.as_ref().is_none_or(|want| want == &stamp.recovery) => {
            recovery = stamp.recovery
        }
        cached => {
            ensure!(!pinned, "pinned plan {plan_file:?} is absent or its checksums differ; repeat plan or choose another --work-dir");
            if let Some(Err(error)) = cached {
                eprintln!("Replanning {plan_file:?}: {error:#}");
            }
            if output.is_some() {
                let stage = if let Some(pending) = pending {
                    recovery = pending;
                    "recover-plan"
                } else {
                    "plan"
                };
                streamed =
                    Some(
                        scopes.schedule(None, Some(stage), budget, partial, timings, || {
                            save_state(&recovery)
                        })?,
                    );
            } else {
                scopes.launch("plan", 0, scopes.recording_mib()?, None, None)?;
                timings.add("plan", stage_start);
                save_state(&recovery)?;
            }
        }
    }
    let mut stage_start = Instant::now();
    loop {
        scopes.check_interrupted()?;
        let (p, proof_result) = if let Some((p, result)) = streamed.take() {
            (
                p.ok_or_else(|| eyre::eyre!("planner did not finish"))?,
                Some(result),
            )
        } else {
            (pipeline::load(work)?, None)
        };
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
                timings.estimated_singleton_rows = p.estimated_singleton_rows;
                return Ok((p, false));
            }
            timings.add("publication_setup", stage_start);
            let proof_result = match proof_result {
                Some(result) => result,
                None => {
                    scopes
                        .schedule(Some(&p), None, budget, partial, timings, || Ok(()))?
                        .1
                }
            };
            if let Err(error) = proof_result {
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
                // Confirm a K failure in a fresh worker before changing any
                // plan boundary. An operational failure or a different K
                // diagnostic does not establish a declaration failure.
                let reproduced = match scopes.retry_kernel(&p, i) {
                    Ok(()) => {
                        timings.add("kernel_retry", recovery_start);
                        stage_start = Instant::now();
                        continue;
                    }
                    Err(retry) if retry.is::<pipeline::KernelFailure>() => {
                        ensure!(
                            error.chain().nth(1).map(ToString::to_string)
                                == retry.chain().nth(1).map(ToString::to_string),
                            "K failure did not reproduce for batch {i}: {error:#}; retry: {retry:#}"
                        );
                        retry
                    }
                    Err(retry) => return Err(retry),
                };
                timings.add("kernel_retry", recovery_start);
                if indices.len() == 1 {
                    ensure!(
                        recovery
                            .failed
                            .insert(indices[0], format!("{reproduced:#}"))
                            .is_none(),
                        "failed unit was selected again"
                    );
                } else {
                    recovery.isolated.extend(indices);
                }
                write(
                    &recover_path,
                    &PendingRecovery {
                        binding: binding.clone(),
                        recovery: recovery.clone(),
                    },
                )?;
                streamed = Some(scopes.schedule(
                    None,
                    Some("recover-plan"),
                    budget,
                    partial,
                    timings,
                    || save_state(&recovery),
                )?);
                stage_start = Instant::now();
                continue;
            }
            let stage_start = Instant::now();
            scopes.check_interrupted()?;
            // Publish last: an error must preserve an existing -o file.
            if !pinned {
                if let Some(list) = list {
                    list.save(&after)?;
                }
            }
            // The root Join (including an adopted preview) has already
            // self-verified. Authenticate its serialized bytes independently
            // against the publication, then persist exactly those bytes.
            let root = p
                .nodes
                .len()
                .checked_sub(1)
                .ok_or_else(|| eyre::eyre!("missing root Join"))?;
            let proof = fs::read(work.join("joins").join(format!("{root}.proof")))?;
            let verifier = vlean_verify::Verifier::local()?;
            let doc = publication::checked_publication(&p.manifest, &proof, &export, &verifier)?;
            scopes.check_interrupted()?;
            pipeline::publish(&work.join("final.proof"), |w| Ok(w.write_all(&proof)?))?;
            doc.save(out)?;
            timings.add("publication", stage_start);
        } else if let Some(list) = list {
            list.save(&after)?;
        }
        timings.estimated_singleton_rows = p.estimated_singleton_rows;
        return Ok((p, true));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn absent_record_limit_preserves_legacy_binding_bytes() -> Result<()> {
        let before = format!(
            r#"{{"software":"exe","export":"input","initial":{},"rows":12,"memory_mib":10240}}"#,
            serde_json::to_string(&Hex::empty())?
        );
        let mut binding: Binding = serde_json::from_str(&before)?;
        assert_eq!(serde_json::to_string(&binding)?, before);
        binding.record_rows = Some(34);
        let with_limit = serde_json::to_string(&binding)?;
        assert!(with_limit.ends_with(r#","record_rows":34}"#));
        let registry = |path: &str, byte| {
            Some(RegistryBinding {
                path: path.into(),
                sha256: [byte; 32],
            })
        };
        binding.registry = registry("a", 1);
        let mut other: Binding = serde_json::from_str(&serde_json::to_string(&binding)?)?;
        other.registry = registry("b", 1);
        assert!(other == binding);
        other.registry = registry("a", 2);
        assert!(other != binding);
        other.registry = None;
        assert!(other != binding);
        Ok(())
    }
}
