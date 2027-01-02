//! Locked, content-bound planning and publication from a Lean export.
pub use crate::timing::RunTimings;
use crate::{
    pipeline::{self, StoredPlan},
    publication,
    timing::Job,
    Budget, Entry, Manifest, Token,
};
use eyre::{ensure, Result, WrapErr};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::time::Instant;
use std::{
    fs,
    io::{self, BufReader, Read, Seek, SeekFrom, Write},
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
/// reference for later certificate repair.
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
/// Record the export and save its whole plan. The caller holds the run lock.
fn save_plan(
    input: &Path,
    run: &Path,
    config: &Binding,
    base: &Document,
    recovery: &Recovery,
    timings: &Job,
) -> Result<()> {
    let base = base_manifest(base)?;
    let budget = Budget {
        rows: config.rows,
        memory_mib: config.memory_mib,
    };
    let selection = crate::Selection {
        isolated: recovery.isolated.clone(),
        failed: recovery.failed.clone(),
        record_rows: config.record_rows,
        registry: config.registry.as_ref().map(|r| r.path.clone()),
        registry_checksum: config.registry.as_ref().map(|r| r.sha256),
        ..Default::default()
    };
    let (_, measured) = timings.measure("planning", || {
        crate::select::plan_selected_locked(
            input,
            run,
            &crate::Coverage::default(),
            budget,
            crate::Mode::Strict,
            Some(&base),
            &selection,
        )
    })?;
    measured.report_to_stderr();
    Ok(())
}
/// The `--rows` that one recording and one K proof could share the available memory with.
fn suggest_rows() -> Option<u64> {
    let meminfo = fs::read_to_string("/proc/meminfo").ok()?;
    let available = meminfo
        .lines()
        .find_map(|line| line.strip_prefix("MemAvailable:"))?;
    let mib = available.split_whitespace().next()?.parse::<u64>().ok()? / 1024;
    let rows = (mib.saturating_sub(768 + 6144) / 2).saturating_mul(1024) / 25;
    (rows >= 10_000).then_some(rows / 10_000 * 10_000)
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
    fs::create_dir_all(work).wrap_err_with(|| format!("create {work:?}"))?;
    if let Some(out) = output {
        check_output(work, out)?;
    }
    let _lock = pipeline::lock_run(work).wrap_err_with(|| format!("lock {work:?}"))?;
    let binding = Binding {
        software: checksum(Path::new("/proc/self/exe"))?,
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
    // Every job reads the same export, even if the caller replaces the original file mid-run.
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
    let input = snapshot.as_path();
    timings.add("startup", start);
    let plan_file = work.join("plan.json");
    let stamp_path = work.join("plan.sha256");
    let cached = same.then(|| -> Result<(PlanStamp, StoredPlan)> {
        let stamp = read::<PlanStamp>(&stamp_path)
            .wrap_err_with(|| format!("read plan checksum {stamp_path:?}"))?;
        ensure!(
            checksum(&plan_file)? == stamp.plan,
            "plan index checksum differs"
        );
        let plan = pipeline::load(work)?;
        plan.check_inputs(work)?;
        plan.check_descriptors(work)?;
        Ok((stamp, plan))
    });
    // Finish and stamp the whole plan before any proof starts.
    let replan = |stage, recovery: &Recovery, timings: &mut RunTimings| -> Result<StoredPlan> {
        let start = Instant::now();
        if let Some(rows) = suggest_rows() {
            eprintln!("Suggested --rows for this machine: {rows}");
        }
        Job::run(stage, 0, |job| {
            save_plan(input, work, &binding, &base, recovery, job).map(|()| true)
        })?;
        timings.add(stage, start);
        let plan = pipeline::load(work)?;
        plan.check_descriptors(work)?;
        write(
            &stamp_path,
            &PlanStamp {
                plan: checksum(&plan_file)?,
                recovery: recovery.clone(),
            },
        )?;
        Ok(plan)
    };
    let mut recovery = Recovery::default();
    let recover_path = work.join("recovery.json");
    let pending = (same && partial && !pinned && output.is_some())
        .then(|| read::<PendingRecovery>(&recover_path).ok())
        .flatten()
        .filter(|pending| pending.binding == binding)
        .map(|pending| pending.recovery);
    let mut plan = match cached {
        Some(Ok((stamp, plan))) if pending.as_ref().is_none_or(|want| want == &stamp.recovery) => {
            recovery = stamp.recovery;
            // The planner has already pruned after a new plan.
            if let Err(error) = pipeline::prune_certificates(&plan, work) {
                eprintln!("cannot prune unreferenced certificates: {error:#}");
            }
            plan
        }
        cached => {
            ensure!(!pinned, "pinned plan {plan_file:?} is absent or its checksums differ; repeat plan or choose another --work-dir");
            if let Some(Err(error)) = cached {
                eprintln!("Replanning {plan_file:?}: {error:#}");
            }
            let stage = if let Some(pending) = pending {
                recovery = pending;
                "recover-plan"
            } else {
                "plan"
            };
            replan(stage, &recovery, timings)?
        }
    };
    let mut stage_start = Instant::now();
    loop {
        let p = &plan;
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
                return Ok((plan, false));
            }
            timings.add("publication_setup", stage_start);
            let proving = Instant::now();
            let prover = pipeline::Prover {
                input,
                run: work,
                plan: p,
            };
            let proved = prover.prove(timings);
            timings.add("prove", proving);
            if let Err(error) = proved {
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
                // Confirm a K failure from a fresh recording before changing
                // any plan boundary. An operational failure or a different K
                // diagnostic does not establish a declaration failure.
                let reproduced = match prover.retry_kernel(i, timings) {
                    Ok(()) => {
                        timings.add("kernel_retry", recovery_start);
                        stage_start = Instant::now();
                        continue;
                    }
                    Err(retry) if retry.is::<pipeline::KernelFailure>() => {
                        ensure!(
                            format!("{error:#}") == format!("{retry:#}"),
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
                plan = replan("recover-plan", &recovery, timings)?;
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
            // The root Join has already self-verified. Authenticate its
            // serialized bytes independently against the publication, then
            // persist exactly those bytes.
            let root = p
                .nodes
                .len()
                .checked_sub(1)
                .ok_or_else(|| eyre::eyre!("missing root Join"))?;
            let proof = fs::read(work.join("joins").join(format!("{root}.proof")))?;
            let verifier = vlean_verify::Verifier::local()?;
            let doc = publication::checked_publication(&p.manifest, &proof, &export, &verifier)?;
            pipeline::publish(&work.join("final.proof"), |w| Ok(w.write_all(&proof)?))?;
            doc.save(out)?;
            timings.add("publication", stage_start);
        } else if let Some(list) = list {
            list.save(&after)?;
        }
        timings.estimated_singleton_rows = p.estimated_singleton_rows;
        return Ok((plan, true));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::timing::simulation::with_results;
    use pipeline::{CertificateFailure, KernelFailure};

    struct Scratch(PathBuf);
    impl Scratch {
        fn new(name: &str) -> Result<Self> {
            let target = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/tmp");
            let dir = target.join(format!("workflow-{name}-{}", std::process::id()));
            fs::create_dir_all(&dir)?;
            Ok(Self(dir))
        }

        /// Plan, or prove to `result.vlean`, in the work directory `work`.
        fn run(
            &self,
            fixture: &str,
            work: &str,
            rows: u64,
            prove: bool,
            partial: bool,
        ) -> Result<(StoredPlan, bool)> {
            let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
            super::run(Request {
                input: &fixtures.join(format!("{fixture}.ndjson")),
                initial: None,
                bases: &[],
                budget: Budget {
                    rows,
                    memory_mib: 4096,
                },
                record_rows: None,
                registry: None,
                work: &self.0.join(work),
                output: prove.then(|| self.0.join("result.vlean")).as_deref(),
                partial,
            })
        }

        fn has(&self, file: &str) -> bool {
            self.0.join(file).exists()
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            if !std::thread::panicking() {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
    }

    fn rejected(batch: usize, reason: &str) -> Option<Result<bool>> {
        Some(Err(eyre::eyre!("{reason}").wrap_err(KernelFailure(batch))))
    }

    fn failure<T>(result: Result<T>) -> String {
        format!("{:#}", result.err().expect("a failed run"))
    }

    #[test]
    fn jobs_run_in_order_and_stop_at_the_first_failure() -> Result<()> {
        let scratch = Scratch::new("order")?;
        let (plan, _) = scratch.run("PhaseA", "work", 65, false, false)?;
        assert!(plan.batches.len() > 1);
        // The saved plan is pinned, so a witness failure is reported and not isolated.
        let prove = |results: fn(&str, usize, usize) -> Option<Result<bool>>| {
            let (result, started) =
                with_results(results, || scratch.run("PhaseA", "work", 65, true, true));
            assert!(!scratch.has("work/recovery.json") && !scratch.has("result.vlean"));
            (failure(result), started)
        };
        let (error, started) = prove(|_, _, _| Some(Err(eyre::eyre!("disk failed"))));
        assert_eq!(
            (error.as_str(), started),
            ("disk failed", vec!["kernel 0".into()])
        );
        let (error, started) = prove(|_, i, _| rejected(i, "witness failed"));
        assert!(error.contains("K rejected the witness for batch 0: witness failed"));
        assert_eq!(started, ["kernel 0"]);
        let (error, started) = prove(|stage, i, _| match (stage, i) {
            ("kernel", 1) => rejected(i, "witness failed"),
            _ => Some(Ok(true)),
        });
        assert!(error.contains("K rejected the witness for batch 1"));
        assert_eq!(started, ["kernel 0", "link 0", "kernel 1"]);
        // A damaged certificate is repaired once and is not a witness failure.
        let (error, started) = prove(|stage, _, _| {
            (stage == "kernel")
                .then(|| Err(eyre::eyre!("bad checksum").wrap_err(CertificateFailure)))
        });
        assert!(error.contains("cached certificate failed its integrity check"));
        assert_eq!(started, ["kernel 0", "certificate 0", "kernel 0"]);
        // Every job succeeds, but there is no root proof to publish.
        let (_, started) = prove(|_, _, _| Some(Ok(true)));
        let batches = (0..plan.batches.len()).flat_map(|i| [("kernel", i), ("link", i)]);
        let expected: Vec<_> = batches
            .chain(plan.joins().map(|i| ("join", i)))
            .map(|(stage, i)| format!("{stage} {i}"))
            .collect();
        assert_eq!(started, expected);
        Ok(())
    }

    #[test]
    fn only_a_reproduced_kernel_failure_isolates_and_excludes() -> Result<()> {
        let scratch = Scratch::new("isolation")?;
        let prove = |work: &str, partial| scratch.run("PhaseBase", work, 250_000, true, partial);
        scratch.run("PhaseBase", "pinned", 250_000, false, false)?;
        let (strict, started) = with_results(
            |stage, i, _| (stage == "kernel").then(|| rejected(i, "witness failed"))?,
            || prove("strict", false),
        );
        let error = failure(strict);
        for part in ["--partial", "baseProof", "witness failed"] {
            assert!(error.contains(part), "{error}");
        }
        assert_eq!(started, ["plan 0", "kernel 0"]);

        let unpublished = |work: &str| {
            assert!(!scratch.has("result.vlean"));
            assert!(!scratch.has(&format!("{work}/recovery.json")));
            for file in ["plan.json", "manifest.json"] {
                let read = |work| fs::read(scratch.0.join(work).join(file)).unwrap();
                assert!(read(work) == read("pinned"), "{work}/{file}");
            }
        };
        let retried = ["plan 0", "kernel 0", "certificate 0", "kernel 0"];
        // The retry can fail for another reason, or reject the witness differently.
        let (stopped, started) = with_results(
            |stage, i, earlier| match (stage, earlier) {
                ("kernel", 0) => rejected(i, "witness failed"),
                ("kernel", _) => Some(Err(eyre::eyre!("disk failed"))),
                _ => None,
            },
            || prove("stopped", true),
        );
        assert_eq!(failure(stopped), "disk failed");
        assert_eq!(started, retried);
        unpublished("stopped");
        let (changed, started) = with_results(
            |stage, i, earlier| {
                (stage == "kernel").then(|| rejected(i, &format!("witness failed at {earlier}")))?
            },
            || prove("changed", true),
        );
        let error = failure(changed);
        assert!(error.contains("K failure did not reproduce for batch 0"));
        assert!(error.contains("failed at 0") && error.contains("failed at 1"));
        assert_eq!(started, retried);
        unpublished("changed");

        // A reproduced failure isolates both units and then excludes the one that still fails.
        let check = |result: Result<(StoredPlan, bool)>, work: &str| -> Result<()> {
            let (plan, accepted) = result?;
            assert!(!accepted && plan.batches.is_empty() && !scratch.has("result.vlean"));
            let reason = |unit| {
                let excluded = plan.inventory.excluded.iter().find(|x| x.unit == unit);
                excluded.expect("excluded unit").reason.as_str()
            };
            assert!(reason("baseP").contains("witness failed"));
            assert_eq!(reason("baseProof"), "dependency: baseP");
            let stamp: PlanStamp = read(&scratch.0.join(work).join("plan.sha256"))?;
            assert_eq!(stamp.recovery.isolated.len(), 2);
            Ok(())
        };
        let recovery = ["recover-plan 0", "kernel 0", "certificate 0", "kernel 0"];
        let (interrupted, started) = with_results(
            |stage, i, earlier| match (stage, earlier) {
                ("kernel", 0 | 1) => rejected(i, "witness failed"),
                ("kernel", _) => Some(Err(eyre::eyre!("disk failed"))),
                _ => None,
            },
            || prove("resumed", true),
        );
        assert_eq!(failure(interrupted), "disk failed");
        assert_eq!(started, [&retried[..], &recovery[..2]].concat());
        let (resumed, started) = with_results(
            |stage, i, _| (stage == "kernel").then(|| rejected(i, "witness failed"))?,
            || prove("resumed", true),
        );
        check(resumed, "resumed")?;
        assert_eq!(started, [&recovery[1..], &recovery[..1]].concat());

        let (interrupted, _) = with_results(
            |stage, i, _| match stage {
                "kernel" => rejected(i, "witness failed"),
                "recover-plan" => Some(Err(eyre::eyre!("disk failed"))),
                _ => None,
            },
            || prove("replanned", true),
        );
        assert_eq!(failure(interrupted), "disk failed");
        assert!(scratch.has("replanned/recovery.json"));
        let (resumed, started) = with_results(
            |stage, i, _| (stage == "kernel").then(|| rejected(i, "witness failed"))?,
            || prove("replanned", true),
        );
        check(resumed, "replanned")?;
        assert_eq!(started, [&recovery[..], &recovery[..1]].concat());
        Ok(())
    }

    #[test]
    fn a_rejected_certificate_is_recorded_again_before_the_retry() -> Result<()> {
        let scratch = Scratch::new("transient")?;
        scratch.run("PhaseBase", "pinned", 250_000, false, false)?;
        // Damage the certificate and its checksum after planning. Trace construction rejects it.
        let work = scratch.0.join("work");
        let original = scratch.0.join("original.bin");
        let (path, copy) = (work.clone(), original.clone());
        let damage = move || -> Result<()> {
            let plan = pipeline::load(&path)?;
            let dest = path
                .join("certificates")
                .join(format!("{}.bin", plan.batches[0].certificate_key()));
            fs::copy(&dest, &copy)?;
            let file = BufReader::new(fs::File::open(&dest)?);
            let mut cert =
                vlean_cert::Certificate::read(file, vlean_cert::Format::Bincode, 1 << 24)?;
            cert.stores.expressions.rows[0].node.ax = u64::MAX;
            cert.write(fs::File::create(&dest)?, vlean_cert::Format::Bincode)?;
            let check = dest.with_extension("check");
            let mut hint: serde_json::Value = read(&check)?;
            let bytes = fs::read(&dest)?;
            hint["digest"] = serde_json::json!(<[u8; 32]>::from(Sha256::digest(&bytes)));
            hint["bytes"] = serde_json::json!(bytes.len());
            write(&check, &hint)
        };
        let (stopped, started) = with_results(
            move |stage, _, earlier| match (stage, earlier) {
                ("kernel", 0) => damage().err().map(Err),
                ("kernel" | "link", _) => Some(Ok(true)),
                ("join", _) => Some(Err(eyre::eyre!("disk failed"))),
                _ => None,
            },
            || scratch.run("PhaseBase", "work", 250_000, true, true),
        );
        assert_eq!(failure(stopped), "disk failed");
        assert_eq!(
            started,
            [
                "plan 0",
                "kernel 0",
                "certificate 0",
                "kernel 0",
                "kernel 0",
                "link 0",
                "join 1"
            ]
        );
        assert!(!scratch.has("work/recovery.json"));
        let plan = pipeline::load(&work)?;
        let key = plan.batches[0].certificate_key();
        assert!(
            fs::read(work.join("certificates").join(format!("{key}.bin")))? == fs::read(original)?
        );
        for file in ["plan.json", "manifest.json"] {
            assert!(
                fs::read(work.join(file))? == fs::read(scratch.0.join("pinned").join(file))?,
                "{file}"
            );
        }
        Ok(())
    }

    #[test]
    fn only_a_batch_without_a_proof_needs_its_certificate() -> Result<()> {
        let scratch = Scratch::new("on-demand")?;
        let (plan, _) = scratch.run("PhaseBase", "work", 250_000, false, false)?;
        assert_eq!(plan.batches.len(), 1);
        let key = plan.batches[0].certificate_key();
        let dest = scratch.0.join(format!("work/certificates/{key}.bin"));
        let original = fs::read(&dest)?;
        let prove = || scratch.run("PhaseBase", "work", 250_000, true, false);
        let damaged = [&original[..original.len() / 2], b"another certificate"];
        for bytes in [None].into_iter().chain(damaged.map(Some)) {
            let damage = || match bytes {
                Some(bytes) => fs::write(&dest, bytes),
                None => fs::remove_file(&dest),
            };
            // The first result stands for a verified cached proof.
            damage()?;
            let (stopped, started) = with_results(
                |stage, _, _| match stage {
                    "kernel" => Some(Ok(false)),
                    _ => Some(Err(eyre::eyre!("disk failed"))),
                },
                prove,
            );
            assert_eq!(failure(stopped), "disk failed");
            assert_eq!(started, ["kernel 0", "link 0"]);
            assert_eq!(fs::read(&dest).ok().as_deref(), bytes);

            // K finds the damage itself and continues after the repair.
            let (stopped, started) = with_results(
                |stage, _, earlier| match (stage, earlier) {
                    ("kernel", 0) | ("certificate", _) => None,
                    ("kernel", _) => Some(Ok(true)),
                    _ => Some(Err(eyre::eyre!("disk failed"))),
                },
                prove,
            );
            assert_eq!(failure(stopped), "disk failed");
            assert_eq!(started, ["kernel 0", "certificate 0", "kernel 0", "link 0"]);
            assert!(fs::read(&dest)? == original);
        }
        Ok(())
    }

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
