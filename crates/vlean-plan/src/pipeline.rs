//! Bounded proof workers. Only a job that passes native validation reaches its artifact path.
use crate::{
    select::{core, Source},
    timing::{Job, RunTimings},
    tree::digest,
    ImportPath, Plan, Step,
};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use openvm_stark_backend::{codec::Encode, proof::Proof, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use std::{
    fs::{self, File},
    io::{BufReader, BufWriter, Write},
    path::{Path, PathBuf},
    process::Command,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc,
    },
    time::Instant,
};
use vlean_cert::{Certificate, Format};
use vlean_hash as h;
use vlean_join::{Mode, Vk};
use vlean_spike::{Engine, F, SC};

mod certificates;
mod jobs;
mod stored;
pub use certificates::CertificateTimings;
pub(crate) use certificates::{prune as prune_certificates, Candidates};
pub(crate) use jobs::{archive_cut, check_cut_archive, BatchWriter};
use jobs::{BatchJob, Id, JoinJob, LinkData};
pub use stored::{read_plan, StoredPlan};

pub(crate) fn load(run: &Path) -> Result<StoredPlan> {
    let path = run.join("plan.json");
    serde_json::from_reader(BufReader::new(vlean_verify::wire::open_input(&path)?))
        .wrap_err_with(|| format!("read {path:?}"))
}
fn boundaries(b: &crate::Batch) -> Result<(h::Digest, h::Digest)> {
    let cores = b
        .imports
        .iter()
        .map(|p| digest(p.core))
        .collect::<Result<Vec<_>>>()?;
    let xs = b
        .export_payloads
        .iter()
        .map(|payload| {
            let [a, i, x] = *payload;
            Ok::<_, eyre::Report>(h::core(&digest(a)?, &digest(i)?, &digest(x)?))
        })
        .collect::<Result<Vec<_>>>()?;
    commitments(&cores, &xs)
}
fn commitments(imports: &[h::Digest], exports: &[h::Digest]) -> Result<(h::Digest, h::Digest)> {
    Ok((h::import_fold(imports)?, h::export_tree(exports)))
}

pub(crate) fn certificate_key(
    imports: impl IntoIterator<Item = crate::Words>,
    exports: impl IntoIterator<Item = crate::Words>,
) -> Result<String> {
    let imports: Vec<_> = imports.into_iter().map(h::from_u32s).collect();
    let exports: Vec<_> = exports.into_iter().map(h::from_u32s).collect();
    let (imports, exports) = commitments(&imports, &exports)?;
    Ok(certificates::key(&imports, &exports))
}

fn certificate_path(run: &Path, key: &str) -> PathBuf {
    run.join("certificates").join(format!("{key}.bin"))
}

pub(crate) fn publish(
    dest: &Path,
    f: impl FnOnce(&mut BufWriter<File>) -> Result<()>,
) -> Result<()> {
    publish_file(dest, |file| {
        let mut w = BufWriter::new(file);
        f(&mut w)?;
        w.flush()?;
        Ok(w.get_ref().sync_all()?)
    })
}

#[cfg(test)]
thread_local! {
    pub(crate) static CERTIFICATE_FILE_SAMPLES: std::cell::RefCell<Option<(PathBuf, Vec<usize>)>>
        = const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
fn sample_certificate_files(dest: &Path) -> Result<()> {
    fn count(dir: &Path) -> std::io::Result<usize> {
        let mut files = 0;
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            if entry.file_type()?.is_dir() {
                files += count(&entry.path())?;
            } else {
                let name = entry.file_name();
                let name = name.to_string_lossy();
                files += usize::from(name.ends_with(".bin") || name.contains(".partial-"));
            }
        }
        Ok(files)
    }
    if dest.extension().is_some_and(|ext| ext == "bin") {
        CERTIFICATE_FILE_SAMPLES.with_borrow_mut(|sample| -> std::io::Result<()> {
            if let Some((dir, counts)) = sample.as_mut().filter(|(dir, _)| dest.starts_with(dir)) {
                counts.push(count(dir)?);
            }
            Ok(())
        })?;
    }
    Ok(())
}

fn publish_file<T>(dest: &Path, write: impl FnOnce(File) -> Result<T>) -> Result<T> {
    publish_file_to(dest, |file| Ok((dest.to_path_buf(), write(file)?)))
}

fn publish_file_to<T>(hint: &Path, write: impl FnOnce(File) -> Result<(PathBuf, T)>) -> Result<T> {
    fs::create_dir_all(hint.parent().unwrap())
        .wrap_err_with(|| format!("create parent of {hint:?}"))?;
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let (tmp, file) = loop {
        let tmp = hint.with_extension(format!(
            "partial-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        match File::create_new(&tmp) {
            Ok(file) => break (tmp, file),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error).wrap_err_with(|| format!("stage {hint:?}")),
        }
    };
    let result = (|| {
        let (dest, result) = write(file).wrap_err_with(|| format!("write {hint:?}"))?;
        #[cfg(test)]
        sample_certificate_files(&dest)?;
        fs::rename(&tmp, &dest).wrap_err_with(|| format!("publish {dest:?}"))?;
        Ok(result)
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}
pub(crate) fn read_cert(path: &Path) -> Result<Certificate> {
    Ok(Certificate::read(
        BufReader::new(vlean_verify::wire::open_input(path)?),
        Format::Bincode,
        certificates::CERTIFICATE_LIMIT,
    )?)
}
fn check_cert(job: &BatchJob, c: &Certificate) -> Result<()> {
    let b = vlean_refcheck::check(c)?;
    if let Some(piece) = &job.piece {
        ensure!(
            piece.imports == crate::pieces::occurrences(&b.import_openings, &b.imports)
                && piece.exports == crate::pieces::occurrences(&b.export_openings, &b.exports),
            "piece occurrence sequence"
        );
    }
    ensure!(
        b.exports
            .iter()
            .map(|c| [c.address, c.info, c.axioms])
            .eq(job.export_payloads.iter().copied()),
        "certificate export sequence"
    );
    ensure!(
        b.import_chain == job.import_root && b.export_root == job.export_root,
        "certificate commitments"
    );
    ensure!(
        b.imports.iter().map(core).eq(job.imports.iter().copied()),
        "certificate import sequence"
    );
    ensure!(
        c.rules.len() as u64 <= job.budget.rows,
        "certificate exceeds row budget"
    );
    Ok(())
}
fn measured_certificate(job: &BatchJob, path: &Path, timings: &Job) -> Result<Certificate> {
    let cert = timings.measure("input_read", || read_cert(path))?;
    timings.measure("native_check", || check_cert(job, &cert))?;
    Ok(cert)
}

fn note_certificate_check(result: Result<()>) {
    if let Err(error) = result {
        eprintln!("cannot save certificate checksum: {error:#}");
    }
}

pub(crate) fn proof(vk: &Vk, p: &Path) -> Result<Proof<SC>> {
    Ok(Proof::decode_from_bytes_using_vk(
        &vk.inner,
        &fs::read(p).wrap_err_with(|| format!("read {p:?}"))?,
    )?)
}
fn ensure_proof(
    dest: &Path,
    vk: &Vk,
    check: impl Fn(&Proof<SC>) -> Result<()>,
    timings: &Job,
    make: impl FnOnce() -> Result<Proof<SC>>,
) -> Result<bool> {
    if dest.exists() {
        let old = timings
            .measure("input_read", || proof(vk, dest))
            .and_then(|p| timings.measure("self_verify", || check(&p)));
        if old.is_ok() {
            return Ok(false);
        }
        eprintln!("rebuilding {} after {}", dest.display(), old.unwrap_err());
    }
    let p = make()?;
    timings.measure("self_verify", || check(&p))?;
    timings.measure("output_write", || {
        publish(dest, |w| {
            w.write_all(&p.encode_to_vec()?)?;
            Ok(())
        })
    })?;
    Ok(true)
}
fn stark(vk: &Vk, p: &Proof<SC>) -> Result<()> {
    Engine::new(vk.inner.params.clone())
        .verify(vk, p)
        .map_err(|e| eyre!("STARK: {e:?}"))
}
pub(crate) fn levels(xs: &[crate::Step]) -> Result<Vec<vlean_link::Level>> {
    xs.iter()
        .map(|s| {
            Ok(vlean_link::Level {
                sibling: digest(s.sibling)?,
                current_on_right: s.current_on_right,
            })
        })
        .collect()
}
fn link(run: &Path, job: &BatchJob, timings: &Job) -> Result<bool> {
    let dest = run.join("links").join(format!("{}.proof", job.index));
    let (vk, l) = timings.measure("keygen", || -> Result<_> {
        let (_, vk) = vlean_circuit::KernelCircuit::new()
            .keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let vk = Arc::new(vk);
        let l = vlean_link::LinkProver::new(vk.clone())?;
        Ok((vk, l))
    })?;
    let l_vk = l.pk.get_vk();
    let pin = l.kernel_pin();
    let roots = [digest(job.before)?, digest(job.after)?].concat();
    ensure_proof(
        &dest,
        &l_vk,
        |p| {
            let mut meta = [F::ZERO; 66];
            meta[1..9].copy_from_slice(&pin.cached_commit);
            meta[9..17].copy_from_slice(&pin.vk_pre_hash);
            ensure!(
                p.public_values.first().is_some_and(|v| v == &meta)
                    && p.public_values.get(1) == Some(&roots),
                "link public statement"
            );
            ensure!(
                p.trace_vdata
                    .get(3)
                    .and_then(Option::as_ref)
                    .is_some_and(|t| t.cached_commitments.as_slice() == [pin.cached_commit]),
                "link kernel cache"
            );
            stark(&l_vk, p)
        },
        timings,
        || {
            let b: LinkData<Vec<ImportPath>, Vec<Step>> =
                timings.measure("descriptor_read", || job.link.openings(run))?;
            let child = timings.measure("input_read", || proof(&vk, &job.kernel_path(run)))?;
            let ctx = timings.measure("trace", || {
                let imports = b
                    .imports
                    .iter()
                    .map(|o| {
                        Ok(vlean_link::Opening {
                            core: digest(o.core)?,
                            path: levels(&o.path)?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                l.proving_ctx(
                    &child,
                    &vlean_link::Boundary {
                        before: digest(job.before)?,
                        anchor: digest(b.anchor)?,
                        anchor_path: &levels(&b.anchor_path)?,
                        append: b.append,
                        imports: &imports,
                        export_payloads: &job
                            .export_payloads
                            .iter()
                            .copied()
                            .map(|[address, info, axioms]| {
                                Ok([digest(address)?, digest(info)?, digest(axioms)?])
                            })
                            .collect::<Result<Vec<_>>>()?,
                    },
                )
            })?;
            timings.measure("prove", || l.prove_ctx(ctx))
        },
    )
}

fn kernel_traces(
    k: &vlean_circuit::KernelCircuit,
    vk: &Vk,
    cert: Certificate,
    budget: crate::Budget,
    batch: usize,
) -> Result<vlean_spike::interactions::Traces> {
    let start = Instant::now();
    let traces = k.traces_owned(cert, vk).wrap_err(KernelFailure(batch))?;
    if std::env::var_os("VLEAN_TRACE_TIMINGS").is_some() {
        println!(
            "{}",
            serde_json::json!({"stage":"kernel_trace","index":batch,"trace_seconds":start.elapsed().as_secs_f64()})
        );
    }
    let cells = traces
        .iter()
        .flatten()
        .map(|t| t.matrix.values.len() as u64)
        .sum();
    budget.check_padded(cells).wrap_err(
        "K memory preflight failed: run plan with a larger --memory-mib or a smaller --rows",
    )?;
    Ok(traces)
}

impl BatchJob {
    fn certificate_path(&self, run: &Path) -> PathBuf {
        certificate_path(run, self.piece.as_ref().map_or(&self.key, |p| &p.source.0))
    }
    fn kernel_path(&self, run: &Path) -> PathBuf {
        run.join("kernel").join(format!("{}.proof", self.key))
    }
}

fn make_certificate(src: &mut Source, job: &BatchJob, run: &Path, timings: &Job) -> Result<bool> {
    let dest = job.certificate_path(run);
    certificates::cache_directory_exists(&run.join("certificates"))?;
    let binding = certificates::binding(run)?;
    timings.measure("native_check", || {
        src.check_exports(&job.indices, job.source_exports.iter().copied())
    })?;
    let cached = timings.measure("input_read", || {
        if let Some(piece) = &job.piece {
            piece.source.check_file(&dest).is_ok()
        } else {
            certificates::matches_check(&dest, job.budget.rows, binding)
        }
    });
    if cached {
        return Ok(false);
    }
    let cert = if let Some(piece) = &job.piece {
        timings.measure("input_read", || piece.source.certificate(run))?
    } else {
        timings.measure("native_check", || {
            src.emit(
                &job.indices,
                job.budget.batch_recording_limit(job.indices.len()),
            )
        })?
    };
    timings.measure("native_check", || check_cert(job, &cert))?;
    timings.measure("output_write", || {
        if let Some(piece) = &job.piece {
            piece.source.install_certificate(run)
        } else {
            certificates::write(&dest, &cert, binding)
        }
    })?;
    Ok(true)
}

fn kernel(run: &Path, job: BatchJob, timings: &Job) -> Result<bool> {
    let i = job.index;
    let (dest, certificate_path) = (job.kernel_path(run), job.certificate_path(run));
    let k = vlean_circuit::KernelCircuit::new();
    let e = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = timings.measure("keygen", || k.keygen(&e));
    let (a, b) = (digest(job.import_root)?, digest(job.export_root)?);
    // The padded-cell check is part of the plan's admission policy. The
    // execution scope independently caps the worker's actual memory use.
    let budget = job.budget;
    ensure_proof(
        &dest,
        &vk,
        |x| {
            ensure!(
                x.public_values
                    .get(vlean_circuit::IMPORTS_AIR)
                    .is_some_and(|v| v == &a)
                    && x.public_values
                        .get(vlean_circuit::EXPORTS_AIR)
                        .is_some_and(|v| v == &b),
                "K public commitments"
            );
            stark(&vk, x).wrap_err(KernelFailure(i))
        },
        timings,
        || {
            let cert =
                measured_certificate(&job, &certificate_path, timings).inspect_err(|_| {
                    if job.piece.is_none() {
                        let _ = fs::remove_file(&certificate_path);
                        let _ = fs::remove_file(certificate_path.with_extension("check"));
                    }
                })?;
            drop(job);
            let ts = timings.measure("trace", || kernel_traces(&k, &vk, cert, budget, i))?;
            timings.measure("prove", || {
                vlean_spike::kernel::circuit::prove_owned(&e, &pk, ts).wrap_err(KernelFailure(i))
            })
        },
    )
}

fn join(run: &Path, n: &JoinJob, stage: &str, timings: &Job) -> Result<bool> {
    let join_path = run.join("joins").join(format!("{}.proof", n.index));
    let dest = if stage == "final" {
        run.join("final.proof")
    } else {
        join_path.clone()
    };
    let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
    let key = if n.layer == 1 { &first } else { &recursive };
    let vk = key.proving_key().get_vk();
    let before = digest(n.before)?;
    let after = digest(n.after)?;
    let check =
        |x: &Proof<SC>| vlean_join::verify_claimed_roots(&first, &recursive, x, before, after);
    ensure_proof(&dest, &vk, check, timings, || {
        if stage == "final" {
            return timings.measure("input_read", || proof(&vk, &join_path));
        }
        let children = timings.measure("input_read", || {
            n.children
                .iter()
                .map(|child| {
                    let directory = if child.layer == 0 { "links" } else { "joins" };
                    let vk = match child.layer {
                        0 => first.child_vk(0)?,
                        1 => recursive.child_vk(1)?,
                        _ => recursive.child_vk(2)?,
                    };
                    proof(
                        vk,
                        &run.join(directory).join(format!("{}.proof", child.index)),
                    )
                })
                .collect::<Result<Vec<_>>>()
        })?;
        let ctx = if let Some(prune) = &n.prune {
            let prune: crate::pieces::Prune =
                timings.measure("descriptor_read", || prune.read(run))?;
            timings.measure("trace", || {
                use crate::pieces::Item;
                let opened = prune
                    .items.iter().filter_map(|x| match x {
                        Item::Open { digest: d, path } => Some(digest(*d).and_then(|d| Ok((d, levels(path)?)))),
                        _ => None,
                    }).collect::<Result<Vec<_>>>()?;
                let mut cursor = opened.iter();
                let items = prune.items.iter().map(|x| match x {
                    Item::Branch => vlean_join::Item::Branch,
                    Item::Open { .. } => {
                        let (d, path) = cursor.next().unwrap();
                        vlean_join::Item::Open(*d, path)
                    }
                }).collect::<Vec<_>>();
                let ctx = key.proving_ctx(&children, Mode::Rearrange(&items))?;
                let pk = key.proving_key();
                let cells = ctx.per_trace.iter().map(|(i, t)| {
                    let w = &pk.per_air[*i].vk.params.width;
                    t.height() * (w.common_main + w.cached_mains.iter().sum::<usize>())
                }).sum::<usize>();
                let actual_optional = ctx.per_trace.iter().filter(|(air, _)| matches!(air, 43 | 44))
                    .map(|(air, t)| t.height() * pk.per_air[*air].vk.params.width.total_width())
                    .sum::<usize>();
                ensure!(
                    actual_optional == prune.padded_item_and_path_cells,
                    "planned prune table cost differs from Join context"
                );
                println!("{}", serde_json::json!({"stage":"prune_fit","index":n.index,"retained_items":opened.len(),
                    "path_rows":prune.path_rows,"item_and_path_cells":actual_optional,"padded_main_cells":cells,
                    "before":n.children[0].after,"after":n.after}));
                Ok(ctx)
            })?
        } else {
            timings.measure("trace", || key.proving_ctx(&children, Mode::Replace(&[])))?
        };
        timings.measure("prove", || key.prove_ctx(ctx))
    })
}

fn uses_plan_memory(stage: &str) -> bool {
    matches!(stage, "kernel" | "certificate" | "certificates")
}

fn worker(
    input: &Path,
    run: &Path,
    stage: &str,
    i: usize,
    mib: u64,
    ids: &[String],
    timings: &Job,
) -> Result<bool> {
    if stage == "aggregate" {
        return crate::publication::aggregate_worker(run, timings);
    }
    let load_batch = |id: &String| -> Result<BatchJob> {
        let job: BatchJob = timings.measure("descriptor_read", || Id(id.clone()).read(run))?;
        ensure!(
            !uses_plan_memory(stage) || (1..=job.budget.memory_mib).contains(&mib),
            "scope memory limit exceeds the plan budget or is zero"
        );
        ensure!(
            job.key == certificates::key(&digest(job.import_root)?, &digest(job.export_root)?),
            "job certificate key"
        );
        Ok(job)
    };
    if stage == "certificates" || stage == "certificate" {
        let mut source = timings.measure("input_read", || Source::new(input))?;
        ensure!(!ids.is_empty(), "missing certificate job descriptor");
        let mut created = false;
        let mut initial = None;
        for id in ids {
            let job = load_batch(id)?;
            if initial.as_ref() != Some(&job.initial) {
                let cores: Vec<crate::Words> =
                    timings.measure("descriptor_read", || job.initial.read(run))?;
                source.set_initial(cores);
                initial = Some(job.initial.clone());
            }
            ensure!(
                stage == "certificates" || job.index == i,
                "certificate job index"
            );
            created |= make_certificate(&mut source, &job, run, timings)
                .wrap_err_with(|| format!("certificate batch {}", job.index))?;
        }
        return Ok(created);
    }
    ensure!(ids.len() == 1, "expected one job descriptor");
    match stage {
        "kernel" | "link" => {
            let job = load_batch(&ids[0])?;
            ensure!(job.index == i, "batch job index");
            if stage == "kernel" {
                kernel(run, job, timings)
            } else {
                link(run, &job, timings)
            }
        }
        "join" | "final" => {
            let job: JoinJob =
                timings.measure("descriptor_read", || Id(ids[0].clone()).read(run))?;
            ensure!(job.index == i, "join job index");
            join(run, &job, stage, timings)
        }
        _ => eyre::bail!("unknown stage"),
    }
}

pub(crate) fn lock_run(run: &Path) -> Result<File> {
    fs::create_dir_all(run)?;
    let lock = File::options()
        .read(true)
        .create(true)
        .truncate(false)
        .write(true)
        .open(run.join("run.lock"))?;
    ensure!(
        lock.metadata()?.is_file(),
        "expected regular lock file {:?}",
        run.join("run.lock")
    );
    lock.try_lock().wrap_err_with(|| {
        format!("run already active in {run:?}; check for a surviving process")
    })?;
    Ok(lock)
}
impl StoredPlan {
    pub(crate) fn check_job_files(&self, run: &Path) -> Result<()> {
        self.jobs.check(run)
    }
}

pub fn save_plan(run: &Path, plan: &Plan) -> Result<()> {
    let _lock = lock_run(run)?;
    save_locked(run, plan).map(|_| ())
}
pub(crate) fn storage_exhausted(error: &eyre::Report) -> bool {
    use std::io::{Error, ErrorKind};

    error.chain().any(|cause| {
        let kind = cause
            .downcast_ref::<Error>()
            .map(Error::kind)
            .or_else(|| cause.downcast_ref::<serde_json::Error>()?.io_error_kind())
            .or_else(|| match cause.downcast_ref::<bincode::Error>()?.as_ref() {
                bincode::ErrorKind::Io(error) => Some(error.kind()),
                _ => None,
            });
        matches!(
            kind,
            Some(ErrorKind::StorageFull | ErrorKind::QuotaExceeded)
        )
    })
}

pub(crate) fn save_locked(run: &Path, plan: &Plan) -> Result<StoredPlan> {
    save_with_batches(run, plan, None)
}

pub(crate) fn save_with_batches(
    run: &Path,
    plan: &Plan,
    batches: Option<BatchWriter>,
) -> Result<StoredPlan> {
    let (index, keys) = jobs::save_all(run, plan, batches)?;
    let stored = StoredPlan::from_plan(plan, index, keys);
    File::open(run)?.sync_all()?;
    publish(&run.join("plan.json"), |w| {
        Ok(serde_json::to_writer(w, &stored)?)
    })?;
    publish(&run.join("manifest.json"), |w| {
        Ok(serde_json::to_writer(w, &plan.manifest)?)
    })?;
    File::open(run)?.sync_all()?;
    if let Err(error) = stored.jobs.prune(run) {
        eprintln!("cannot prune obsolete job files: {error:#}");
    }
    Ok(stored)
}
#[cfg(test)]
fn validate_plan(plan: &Plan) -> Result<()> {
    plan.budget.validate()?;
    let final_node = plan
        .nodes
        .last()
        .ok_or_eyre("zero batches: no proof to execute")?;
    ensure!(
        final_node.layer != 0
            && final_node.before == plan.manifest.before_root
            && final_node.after == plan.manifest.after_root,
        "planned proof and published roots disagree"
    );
    ensure!(
        plan.logical_index(plan.batches.len()) == plan.manifest.batches.len(),
        "manifest batch count"
    );
    crate::tree::Arena::default().read(&plan.manifest)?;
    for b in &plan.batches {
        b.check_paths()?;
    }
    for (i, node) in plan.nodes.iter().enumerate() {
        ensure!(
            node.children.iter().all(|&child| child < i),
            "invalid join order"
        );
        if let Some(prune) = plan.prunes.get(&i) {
            ensure!(node.children.len() == 1, "prune needs one child");
            prune.check(plan.nodes[node.children[0]].after, node.after)?;
        }
    }
    Ok(())
}
// systemd enforces this aggregate limit on every child scope, even across
// concurrent runs or a launcher restart. Individuals still have their own caps.
fn worker_slice() -> Result<Option<(String, u64)>> {
    let Some(name) = std::env::var_os("VLEAN_WORKER_SLICE") else {
        return Ok(None);
    };
    let name = name
        .into_string()
        .map_err(|_| eyre!("invalid worker slice name"))?;
    ensure!(
        name.ends_with(".slice") && !name.starts_with('-') && !name.contains('/'),
        "expected a systemd slice unit name"
    );
    let info = Command::new("systemctl")
        .args(["show", "--property=MemoryMax", "--value", "--", &name])
        .output()?;
    ensure!(info.status.success(), "cannot inspect worker slice {name}");
    let bytes: u64 = std::str::from_utf8(&info.stdout)?
        .trim()
        .parse()
        .wrap_err("worker slice requires a finite MemoryMax")?;
    Ok(Some((name, bytes >> 20)))
}

/// First-layer joins with only link children can all start after the link barrier.
fn ready_first_layer(plan: &StoredPlan, index: usize) -> bool {
    let node = &plan.nodes[index];
    node.layer == 1
        && node
            .children
            .iter()
            .all(|&child| plan.nodes[child].layer == 0)
}

/// Drain both scopes before releasing the run lock, including on either error.
fn paired_jobs(
    items: &[usize],
    pair_threads: Option<usize>,
    job: impl Fn(usize, Option<usize>) -> Result<()> + Sync,
) -> Result<()> {
    if let Some(threads) = pair_threads {
        let (pairs, remainder) = items.as_chunks::<2>();
        for pair in pairs {
            std::thread::scope(|scope| {
                let left = scope.spawn(|| job(pair[0], Some(threads / 2)));
                let right = job(pair[1], Some(threads - threads / 2));
                let left = left
                    .join()
                    .unwrap_or_else(|_| Err(eyre!("proof worker launcher panicked")));
                match (left, right) {
                    (Err(left), Err(right)) => {
                        let message = eyre!("both workers failed: {left:#}; {right:#}");
                        match (
                            left.downcast_ref::<KernelFailure>(),
                            right.downcast_ref::<KernelFailure>(),
                        ) {
                            (Some(failure), Some(_)) => {
                                Err(message.wrap_err(KernelFailure(failure.0)))
                            }
                            _ => Err(message),
                        }
                    }
                    (left, right) => left.and(right),
                }
            })?;
        }
        for &i in remainder {
            job(i, None)?;
        }
    } else {
        for &i in items {
            job(i, None)?;
        }
    }
    Ok(())
}

// Stay below the last measured kernel gain at 67.6M padded cells; the hint slows proofs at 88.1M.
const HUGE_PAGE_KERNEL_LIMIT_MIB: u64 = 8704;

fn request_huge_pages(
    kind: &str,
    batch_mib: Option<u64>,
    caller_tunables: Option<&std::ffi::OsStr>,
) -> bool {
    caller_tunables.is_none()
        && match kind {
            "kernel" => matches!(batch_mib, Some(1..=HUGE_PAGE_KERNEL_LIMIT_MIB)),
            "link" | "join" | "final" => true,
            _ => false,
        }
}

/// Only trace construction, proving and native K proof verification can raise this.
#[derive(Debug)]
pub struct KernelFailure(pub usize);
impl std::fmt::Display for KernelFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "K rejected the witness for batch {}", self.0)
    }
}
impl std::error::Error for KernelFailure {}
pub const KERNEL_FAILURE_EXIT: u8 = 71;
const SCOPE_OOM_EXIT: u8 = 72;

#[derive(Debug)]
pub struct WorkerStartup;
impl std::fmt::Display for WorkerStartup {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("could not start systemd-run")
    }
}
impl std::error::Error for WorkerStartup {}

/// Scope mode execs the worker in the parent process's direct child.
pub fn attach_worker() -> Result<()> {
    let parent: libc::pid_t = std::env::var("VLEAN_WORKER_PARENT")
        .wrap_err("internal worker must be started by vlean")?
        .parse()?;
    if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } == -1 {
        return Err(std::io::Error::last_os_error().into());
    }
    ensure!(unsafe { libc::getppid() } == parent, "worker parent exited");
    use std::os::unix::fs::MetadataExt;
    let exe = fs::metadata("/proc/self/exe")?;
    let caller = fs::metadata(format!("/proc/{parent}/exe"))?;
    ensure!(
        (exe.dev(), exe.ino()) == (caller.dev(), caller.ino()),
        "internal worker must be started by vlean"
    );
    Ok(())
}

fn die_with_parent(parent: libc::pid_t) -> std::io::Result<()> {
    if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } == -1 {
        return Err(std::io::Error::last_os_error());
    }
    if unsafe { libc::getppid() } != parent {
        return Err(std::io::Error::from_raw_os_error(libc::ESRCH));
    }
    Ok(())
}

/// Keep the scope populated until the worker is reaped and its OOM counters
/// are read. Only a failed command with an observed kill gets the retry code.
pub fn supervise_worker() -> Result<Option<u8>> {
    use std::os::unix::process::CommandExt;
    if std::env::var_os("VLEAN_SUPERVISE_WORKER").is_none() {
        return Ok(None);
    }
    let cgroup = scope_directory()?;
    let oom_kills = || -> Result<u64> {
        fs::read_to_string(cgroup.join("memory.events.local"))?
            .lines()
            .find_map(|line| line.strip_prefix("oom_kill "))
            .ok_or_eyre("missing scope OOM counter")?
            .parse()
            .wrap_err("parse scope OOM counter")
    };
    let before = oom_kills()?;
    let parent = std::process::id();
    let mut command = Command::new("/proc/self/exe");
    command
        .args(std::env::args_os().skip(1))
        .env_remove("VLEAN_SUPERVISE_WORKER")
        .env("VLEAN_WORKER_PARENT", parent.to_string());
    // SAFETY: the hook invokes only async-signal-safe syscalls before exec.
    unsafe { command.pre_exec(move || die_with_parent(parent as libc::pid_t)) };
    let status = command.status()?;
    if !status.success() && oom_kills()? > before {
        eprintln!("worker scope {} recorded an OOM kill", cgroup.display());
        return Ok(Some(SCOPE_OOM_EXIT));
    }
    if status.code().is_none() {
        eprintln!("worker process terminated ({status})");
    }
    Ok(Some(
        status
            .code()
            .and_then(|code| code.try_into().ok())
            .unwrap_or(1),
    ))
}

// Relay live diagnostics and retain only their tail for a durable unit refusal.
fn relay_diagnostics(reader: impl std::io::Read, mut output: impl Write) -> Result<String> {
    use std::io::BufRead;
    let mut reader = BufReader::new(reader);
    const LIMIT: usize = 4096;
    let mut tail = std::collections::VecDeque::with_capacity(LIMIT);
    loop {
        let chunk = reader.fill_buf()?;
        if chunk.is_empty() {
            break;
        }
        output.write_all(chunk)?;
        let suffix = &chunk[chunk.len().saturating_sub(LIMIT)..];
        tail.drain(..(tail.len() + suffix.len()).saturating_sub(LIMIT));
        tail.extend(suffix);
        let count = chunk.len();
        reader.consume(count);
    }
    Ok(String::from_utf8_lossy(tail.make_contiguous())
        .trim_end()
        .to_string())
}

pub(crate) struct Scopes<'a> {
    bin: &'a Path,
    input: &'a Path,
    run: &'a Path,
    lock: &'a File,
    slice: Option<(String, u64)>,
}

impl<'a> Scopes<'a> {
    pub(crate) fn new(
        bin: &'a Path,
        input: &'a Path,
        run: &'a Path,
        lock: &'a File,
    ) -> Result<Self> {
        Ok(Self {
            bin,
            input,
            run,
            lock,
            slice: worker_slice()?,
        })
    }

    pub(crate) fn launch(
        &self,
        kind: &str,
        i: usize,
        mib: u64,
        batch_mib: Option<u64>,
        threads: Option<usize>,
    ) -> Result<()> {
        self.launch_jobs(kind, i, mib, batch_mib, threads, &[])
    }

    fn launch_jobs(
        &self,
        kind: &str,
        i: usize,
        mib: u64,
        batch_mib: Option<u64>,
        threads: Option<usize>,
        jobs: &[Id],
    ) -> Result<()> {
        let mut cmd = self.command(kind, i, mib, batch_mib, threads, jobs)?;
        cmd.stdout(std::process::Stdio::from(std::io::stderr()));
        let (status, diagnostic) = if kind == "kernel" {
            let mut child = cmd
                .stderr(std::process::Stdio::piped())
                .spawn()
                .wrap_err(WorkerStartup)?;
            let stderr = child.stderr.take().unwrap();
            let log = relay_diagnostics(stderr, std::io::stderr());
            (child.wait()?, log?)
        } else {
            (cmd.status().wrap_err(WorkerStartup)?, String::new())
        };
        check_worker_status(kind, i, status, &diagnostic)
    }

    fn command(
        &self,
        kind: &str,
        i: usize,
        mib: u64,
        batch_mib: Option<u64>,
        threads: Option<usize>,
        jobs: &[Id],
    ) -> Result<Command> {
        let mut cmd = Command::new("systemd-run");
        if scope_oom_policy_available() {
            // A child killed by the cgroup must leave its supervisor alive to retry.
            cmd.args(["-p", "OOMPolicy=continue"]);
        }
        if request_huge_pages(
            kind,
            batch_mib,
            std::env::var_os("GLIBC_TUNABLES").as_deref(),
        ) {
            cmd.env("GLIBC_TUNABLES", "glibc.malloc.hugetlb=1");
        }
        if let Some((name, limit)) = &self.slice {
            ensure!(
                mib <= *limit,
                "{kind} worker needs a {mib} MiB scope, exceeding the configured machine budget"
            );
            cmd.arg(format!("--slice={name}"));
        }
        // Keep a resumed run out until an interrupted launcher's last worker exits.
        cmd.stdin(std::process::Stdio::from(self.lock.try_clone()?));
        if let Some(threads) = threads {
            cmd.env("RAYON_NUM_THREADS", threads.to_string());
        }
        cmd.env("VLEAN_WORKER_PARENT", std::process::id().to_string())
            .args([
                "--scope",
                "-q",
                "-p",
                &format!("MemoryMax={mib}M"),
                "-p",
                "MemorySwapMax=0",
            ])
            .arg(self.bin)
            .arg("worker")
            .arg("--memory-mib")
            .arg(mib.to_string());
        for id in jobs {
            cmd.arg("--job").arg(&id.0);
        }
        cmd.arg(self.input)
            .arg(self.run)
            .arg(kind)
            .arg(i.to_string());
        Ok(cmd)
    }

    pub(crate) fn retry_kernel(&self, plan: &StoredPlan, i: usize) -> Result<()> {
        let batch = &plan.batches[i];
        if batch.piece.is_none() {
            certificates::cache_directory_exists(&self.run.join("certificates"))?;
            let dest = certificate_path(self.run, &batch.key);
            certificates::remove_file(&dest)?;
            certificates::remove_file(&dest.with_extension("check"))?;
            self.launch_jobs(
                "certificate",
                i,
                plan.budget.memory_mib,
                None,
                None,
                plan.batch_job(i),
            )?;
        }
        self.launch_jobs(
            "kernel",
            i,
            plan.budget.memory_mib,
            Some(plan.batches[i].estimate_mib),
            None,
            plan.batch_job(i),
        )
    }

    pub(crate) fn execute(&self, plan: &StoredPlan, timings: &mut RunTimings) -> Result<()> {
        let start = Instant::now();
        plan.validate()?;
        if let Err(error) = prune_certificates(plan, self.run) {
            eprintln!("cannot prune unreferenced certificates: {error:#}");
        }
        timings.add("execution_setup", start);
        let machine = self.slice.as_ref().map(|(_, mib)| *mib);
        let scope_mib = |kind: &str| {
            if uses_plan_memory(kind) {
                plan.budget.memory_mib
            } else {
                10240
            }
        };
        let threads = std::env::var("RAYON_NUM_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| std::thread::available_parallelism().map_or(1, usize::from));
        let pair_threads = |kind: &str| {
            machine
                .filter(|&m| scope_mib(kind) <= m / 2 && threads >= 2)
                .map(|_| threads)
        };
        let launch = |kind: &str, i: usize, threads: Option<usize>| -> Result<()> {
            let ids = match kind {
                "join" | "final" => std::slice::from_ref(&plan.jobs.joins[&i]),
                _ => plan.batch_job(i),
            };
            self.launch_jobs(
                kind,
                i,
                scope_mib(kind),
                plan.batches.get(i).map(|b| b.estimate_mib),
                threads,
                ids,
            )
        };
        let job = |kind: &str, i| launch(kind, i, None);
        timings.measure("certificate", || -> Result<()> {
            let binding = certificates::binding(self.run)?;
            let current = |i: usize| {
                let batch = &plan.batches[i];
                let path = certificate_path(self.run, batch.certificate_key());
                if let Some(piece) = &batch.piece {
                    piece.source.check_file(&path).is_ok()
                } else {
                    certificates::matches_check(&path, plan.budget.rows, binding)
                }
            };
            let mut missing: Vec<_> = (0..plan.batches.len()).filter(|&i| !current(i)).collect();
            if missing.len() > 1 && missing.iter().all(|&i| plan.batches[i].piece.is_none()) {
                let ids: Vec<_> = missing
                    .iter()
                    .map(|&i| plan.jobs.batches[i].clone())
                    .collect();
                match self.launch_jobs(
                    "certificates",
                    0,
                    scope_mib("certificates"),
                    None,
                    None,
                    &ids,
                ) {
                    Ok(()) => missing.clear(),
                    Err(error) => {
                        eprintln!("retrying certificates in per-batch scopes after {error:#}");
                        missing.retain(|&i| !current(i));
                    }
                }
            }
            for i in missing {
                job("certificate", i)?;
            }
            Ok(())
        })?;
        let batches: Vec<_> = (0..plan.batches.len()).collect();
        for stage in ["kernel", "link"] {
            let start = Instant::now();
            let result = paired_jobs(&batches, pair_threads(stage), |i, threads| {
                let result = launch(stage, i, threads);
                if stage == "kernel"
                    && result.is_err()
                    && plan.batches[i].piece.is_none()
                    && !certificate_path(self.run, &plan.batches[i].key).exists()
                {
                    eprintln!("re-recording rejected certificate for batch {i}");
                    launch("certificate", i, threads)?;
                    launch(stage, i, threads)
                } else {
                    result
                }
            });
            timings.add(stage, start);
            result?;
        }
        timings.measure("join", || -> Result<()> {
            let first: Vec<_> = (0..plan.nodes.len())
                .filter(|&i| ready_first_layer(plan, i))
                .collect();
            if let Some(threads) = pair_threads("join") {
                paired_jobs(&first, Some(threads), |i, threads| {
                    launch("join", i, threads)
                })?;
            }
            for (i, node) in plan.nodes.iter().enumerate() {
                if node.layer != 0
                    && (pair_threads("join").is_none() || !ready_first_layer(plan, i))
                {
                    job("join", i)?;
                }
            }
            Ok(())
        })?;
        let start = Instant::now();
        let result = job("final", plan.nodes.len() - 1);
        timings.add("final", start);
        result
    }
}

fn check_worker_status(
    kind: &str,
    i: usize,
    status: std::process::ExitStatus,
    diagnostic: &str,
) -> Result<()> {
    if kind == "kernel" && status.code() == Some(i32::from(KERNEL_FAILURE_EXIT)) {
        return Err(eyre!("{kind} worker {i}: {status} {diagnostic}")).wrap_err(KernelFailure(i));
    }
    ensure!(
        status.success(),
        "{kind} worker {i} failed ({status}) {diagnostic}"
    );
    Ok(())
}
pub(crate) fn scope_directory() -> Result<PathBuf> {
    let cg = fs::read_to_string("/proc/self/cgroup")?;
    let group = cg
        .lines()
        .find_map(|l| l.strip_prefix("0::"))
        .ok_or_eyre("missing cgroup")?;
    Ok(Path::new("/sys/fs/cgroup").join(group.trim_start_matches('/')))
}
pub(crate) fn check_scope(dir: &Path, mib: u64) -> Result<()> {
    let read = |name: &str| {
        fs::read_to_string(dir.join(name)).wrap_err_with(|| format!("read {:?}", dir.join(name)))
    };
    let max = read("memory.max")?;
    let swap = read("memory.swap.max")?;
    ensure!(max.trim().parse::<u64>().is_ok_and(|n|n<=mib.saturating_mul(1<<20)) && swap.trim()=="0",
            "worker {dir:?} requires memory <= {mib} MiB and no swap; found memory.max={} and memory.swap.max={}",max.trim(),swap.trim());
    Ok(())
}
pub fn timed_worker(
    input: &Path,
    run: &Path,
    stage: &str,
    i: usize,
    mib: u64,
    ids: &[String],
) -> Result<()> {
    let timings = Job::start();
    let dir = scope_directory()?;
    let result =
        check_scope(&dir, mib).and_then(|()| worker(input, run, stage, i, mib, ids, &timings));
    timings.report(stage, i, result.as_ref().ok().copied(), &dir);
    result.map(|_| ())
}

fn scope_oom_policy_available() -> bool {
    static AVAILABLE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *AVAILABLE.get_or_init(|| {
        // Earlier systemd versions did not apply an OOM policy to scopes.
        Command::new("systemd-run")
            .arg("--version")
            .output()
            .ok()
            .filter(|output| output.status.success())
            .and_then(|output| {
                std::str::from_utf8(&output.stdout)
                    .ok()?
                    .split_ascii_whitespace()
                    .nth(1)?
                    .parse::<u32>()
                    .ok()
            })
            .is_some_and(|version| version >= 253)
    })
}

#[cfg(test)]
mod cut_plan {
    use super::*;
    use crate::{plan_selected, records, Budget, Selection};

    #[test]
    fn opening_encoder_errors_retain_storage_failure_classification() {
        struct DiskFull;
        impl Write for DiskFull {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Err(std::io::ErrorKind::StorageFull.into())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let error = bincode::serialize_into(DiskFull, &0u32).unwrap_err();
        assert!(storage_exhausted(&eyre::Report::from(error)));
    }

    #[test]
    fn kernel_log_is_relayed_but_only_the_tail_is_saved() -> Result<()> {
        let log = "first line\n".repeat(2000) + "trace rejection";
        let mut out = vec![];
        let tail = relay_diagnostics(log.as_bytes(), &mut out)?;
        assert_eq!(out, log.as_bytes());
        assert!(tail.ends_with("trace rejection") && tail.len() <= 4096);
        Ok(())
    }
    #[test]
    fn kernel_trace_rejection_and_memory_preflight_are_distinct() -> Result<()> {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let cert = Source::new(&input)?.emit(&[0], 256)?;
        let k = vlean_circuit::KernelCircuit::new();
        let (_, vk) = k.keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let budget = Budget {
            rows: 256,
            memory_mib: 256,
        };
        let mut broken = cert.clone();
        broken.stores.expressions.rows[0].node.ax = u64::MAX;
        let err = kernel_traces(&k, &vk, broken, budget, 7).expect_err("trace rejection");
        assert_eq!(err.downcast_ref::<KernelFailure>().unwrap().0, 7);
        let err = kernel_traces(&k, &vk, cert, budget, 7).expect_err("memory preflight");
        assert!(!err.is::<KernelFailure>() && err.to_string().contains("--memory-mib"));
        Ok(())
    }
    #[test]
    fn huge_page_hint_follows_worker_size_and_respects_the_caller() {
        let limit = HUGE_PAGE_KERNEL_LIMIT_MIB;
        for (kind, mib, hint) in [
            ("kernel", Some(limit - 1), true),
            ("kernel", Some(limit), true),
            ("kernel", Some(limit + 1), false),
            ("kernel", Some(0), false),
            ("kernel", None, false),
            ("link", Some(limit + 1), true),
            ("join", None, true),
            ("final", None, true),
            ("certificate", Some(1), false),
            ("certificates", Some(1), false),
            ("piece-certificates", Some(1), false),
        ] {
            assert_eq!(request_huge_pages(kind, mib, None), hint);
            for setting in ["", "glibc.malloc.hugetlb=0"] {
                assert!(!request_huge_pages(kind, mib, Some(setting.as_ref())));
            }
        }
    }

    #[test]
    fn paired_jobs_split_threads_and_drain_the_failed_pair() {
        let attempts = std::sync::Mutex::new(Vec::new());
        let error = paired_jobs(&[0, 1, 2], Some(7), |i, threads| {
            attempts.lock().unwrap().push((i, threads));
            ensure!(i != 0, "worker failed");
            Ok(())
        })
        .unwrap_err();
        let mut attempts = attempts.into_inner().unwrap();
        attempts.sort();
        assert_eq!(attempts, [(0, Some(3)), (1, Some(4))]);
        assert_eq!(error.to_string(), "worker failed");
    }

    #[test]
    fn partial_recovery_requires_both_failed_workers_to_reject_the_witness() {
        let rejected =
            paired_jobs(&[3, 4], Some(2), |i, _| Err(KernelFailure(i).into())).unwrap_err();
        assert_eq!(rejected.downcast_ref::<KernelFailure>().unwrap().0, 3);
        for operational in [3, 4] {
            let mixed = paired_jobs(&[3, 4], Some(2), |i, _| {
                ensure!(i != operational, "worker killed");
                Err(KernelFailure(i).into())
            })
            .unwrap_err();
            assert!(!mixed.is::<KernelFailure>());
            assert!(mixed.to_string().contains("worker killed"));
        }
    }

    #[test]
    fn both_worker_errors_reach_the_launcher() {
        let error =
            paired_jobs(&[2, 3], Some(2), |i, _| eyre::bail!("kernel batch {i}")).unwrap_err();
        let message = error.to_string();
        assert!(message.contains("kernel batch 2"));
        assert!(message.contains("kernel batch 3"));
    }

    #[test]
    fn check_piece_prefixes_and_prunes_among_neighbouring_batches() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let coverage = records(&[dir.join("tests/data/phase-a.ndjson")])?;
        let input = dir.join("../../tests/lean/PhaseA.ndjson");
        let p = plan_selected(
            &input,
            &coverage,
            Budget {
                rows: 12,
                memory_mib: 10240,
            },
            crate::Mode::Strict,
            None,
            &Selection {
                first: Some(4),
                ..Default::default()
            },
        )?;
        validate_plan(&p)?;
        let stats = p.statistics()?;
        let jobs: u64 = ["links", "joins", "lifts", "prunes"]
            .iter()
            .map(|k| stats[*k].as_u64().unwrap())
            .sum();
        assert_eq!(jobs, p.nodes.len() as u64);
        ensure!(
            p.prunes.len() >= 2 && p.pieces.len() < p.batches.len(),
            "expected plain batch followed by split admissions"
        );
        ensure!(
            p.prunes.values().all(|j| j.items.len() > 1),
            "expected retained prefix"
        );
        let exe = std::env::current_exe()?;
        let target = exe
            .ancestors()
            .find(|p| p.join(".rustc_info.json").is_file())
            .ok_or_eyre("cannot locate Cargo's target directory")?;
        let run = target
            .join("tmp")
            .join(format!("piece-prefixes-{}", std::process::id()));
        let _lock = lock_run(&run)?;
        let saved = save_locked(&run, &p)?;
        assert_eq!(
            serde_json::to_vec(&p)?,
            serde_json::to_vec(&read_plan(&run)?)?
        );
        let descriptors = saved.jobs;
        let source = Source::new(&input)?;
        for (i, n) in p.nodes.iter().enumerate() {
            if let Some(b) = n.batch {
                if let Some(piece) = p.pieces.get(&b) {
                    check_cert(
                        &descriptors.batches[b].read(&run)?,
                        piece.certificate.as_ref().unwrap(),
                    )?;
                } else {
                    source.check_planned_exports(&p, b)?;
                }
            } else if !p.prunes.contains_key(&i) {
                let first = &p.nodes[n.children[0]];
                let last = &p.nodes[*n.children.last().unwrap()];
                ensure!(
                    first.before == n.before && last.after == n.after,
                    "joined endpoints"
                );
                if n.children.len() == 2 {
                    ensure!(
                        first.after == last.before && first.layer == last.layer,
                        "middle or layer mismatch"
                    );
                }
            }
        }
        Ok(())
    }
}
