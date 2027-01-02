//! Proof jobs. Only a result that passes native validation reaches its artifact path.
use crate::{
    select::{core, Source},
    timing::Job,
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
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc,
    },
    time::Instant,
};
use vlean_cert::{Certificate, Format};
use vlean_circuit::{Engine, SC};
use vlean_hash as h;
use vlean_hash::F;
use vlean_join::Vk;
use vlean_prove::{JoinProver, KernelTraces, Mode};

mod certificates;
mod jobs;
mod prove;
mod stored;
pub use certificates::CertificateTimings;
pub(crate) use certificates::{prune as prune_certificates, Candidates};
pub(crate) use jobs::{archive_cut, check_cut_archive, BatchWriter};
use jobs::{BatchJob, Id, JoinJob, LinkData};
pub(crate) use prove::Prover;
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
fn measured_certificate(job: &BatchJob, run: &Path, path: &Path) -> Result<Certificate> {
    certificates::cache_directory_exists(&run.join("certificates"))?;
    let cert = if let Some(piece) = &job.piece {
        piece.source.cached_certificate(path)
    } else {
        certificates::read_ordinary(path, job.budget.rows, certificates::binding(run)?).inspect_err(
            |_| {
                // Force re-recording even if the damaged data has a matching
                // byte checksum but cannot decode as the expected certificate.
                let _ = certificates::remove_file(&path.with_extension("check"));
            },
        )
    }
    .wrap_err(CertificateFailure)?;
    ensure!(
        cert.rules.len() as u64 <= job.budget.rows,
        "certificate exceeds row budget"
    );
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
/// Read a batch descriptor and check that it is the one the plan names.
fn read_batch(run: &Path, id: &Id, i: usize, timings: &Job) -> Result<BatchJob> {
    let job: BatchJob = timings.measure("descriptor_read", || id.read(run))?;
    ensure!(
        job.key == certificates::key(&digest(job.import_root)?, &digest(job.export_root)?),
        "job certificate key"
    );
    ensure!(job.index == i, "batch job index");
    Ok(job)
}

fn link(run: &Path, id: &Id, i: usize, timings: &Job) -> Result<bool> {
    let job = read_batch(run, id, i, timings)?;
    let dest = run.join("links").join(format!("{}.proof", job.index));
    let (vk, l) = timings.measure("keygen", || -> Result<_> {
        let (_, vk) = vlean_circuit::KernelCircuit::new()
            .keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let vk = Arc::new(vk);
        let l = vlean_prove::LinkProver::new(vk.clone())?;
        Ok((vk, l))
    })?;
    let l_vk = l.proving_key().get_vk();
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
                        Ok(vlean_prove::Opening {
                            core: digest(o.core)?,
                            path: levels(&o.path)?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                l.proving_ctx(
                    &child,
                    &vlean_prove::Boundary {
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
    planned: Option<crate::cut::KernelShape>,
    batch: usize,
) -> Result<vlean_prove::kernel::interactions::Traces> {
    let start = Instant::now();
    let traces = k.traces_owned(cert, vk).wrap_err(KernelFailure(batch))?;
    let shape = crate::cut::kernel_shape(vk, &traces);
    if std::env::var_os("VLEAN_TRACE_TIMINGS").is_some() {
        eprintln!(
            "{}",
            serde_json::json!({"stage":"kernel_trace","index":batch,"trace_seconds":start.elapsed().as_secs_f64(), "kernel_shape": shape})
        );
    }
    if let Err(error) = budget.check_shape(shape) {
        return Err(if error.is::<crate::select::ProofLimit>() {
            error.wrap_err(format!(
                "K preflight failed for batch {batch}: run plan with a smaller --rows (a single \
                 unit over the interaction bound cannot be proved)"
            ))
        } else {
            error.wrap_err(format!(
                "K memory preflight failed for batch {batch}: run plan with a larger --memory-mib \
                 or a smaller --rows"
            ))
        });
    }
    ensure!(
        planned.is_none_or(|cost| cost.matches(&shape)),
        "K trace shape differs from the planned measurement"
    );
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

fn certificate(input: &Path, run: &Path, id: &Id, i: usize, timings: &Job) -> Result<bool> {
    let job = read_batch(run, id, i, timings)?;
    let mut source = timings.measure("input_read", || Source::new(input))?;
    let cores: Vec<crate::Words> = timings.measure("descriptor_read", || job.initial.read(run))?;
    source.set_initial(cores);
    make_certificate(&mut source, &job, run, timings)
        .wrap_err_with(|| format!("certificate batch {i}"))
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
        timings.measure("input_read", || src.restore_registry(run))?;
        timings.measure("native_check", || {
            src.emit_recording(
                &job.indices,
                (job.indices.len() != 1)
                    .then(|| job.budget.batch_recording_limit(job.indices.len())),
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

fn kernel(run: &Path, id: &Id, i: usize, timings: &Job) -> Result<bool> {
    let job = read_batch(run, id, i, timings)?;
    let (dest, certificate_path) = (job.kernel_path(run), job.certificate_path(run));
    let k = vlean_circuit::KernelCircuit::new();
    let e = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = timings.measure("keygen", || k.keygen(&e));
    let (a, b) = (digest(job.import_root)?, digest(job.export_root)?);
    // The budget bounds an estimate of K's memory and not its actual use.
    let budget = job.budget;
    let shape = job.kernel_shape;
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
            let cert = timings.measure("input_read", || {
                measured_certificate(&job, run, &certificate_path)
            })?;
            drop(job);
            let ts = timings.measure("trace", || kernel_traces(&k, &vk, cert, budget, shape, i))?;
            timings.measure("prove", || {
                vlean_prove::prove_owned(&e, &pk, ts).wrap_err(KernelFailure(i))
            })
        },
    )
}

fn join(run: &Path, id: &Id, i: usize, timings: &Job) -> Result<bool> {
    let n: JoinJob = timings.measure("descriptor_read", || id.read(run))?;
    ensure!(n.index == i, "join job index");
    let dest = run.join("joins").join(format!("{}.proof", n.index));
    let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
    let key = if n.layer == 1 { &first } else { &recursive };
    let vk = key.proving_key().get_vk();
    let before = digest(n.before)?;
    let after = digest(n.after)?;
    let keys = vlean_join::VerifyingKeys::derive(&first, &recursive)?;
    let check = |x: &Proof<SC>| vlean_join::verify_claimed_roots(&keys, x, before, after);
    ensure_proof(&dest, &vk, check, timings, || {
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
                    Item::Branch => vlean_prove::Item::Branch,
                    Item::Open { .. } => {
                        let (d, path) = cursor.next().unwrap();
                        vlean_prove::Item::Open(*d, path)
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
                eprintln!("{}", serde_json::json!({"stage":"prune_fit","index":n.index,"retained_items":opened.len(),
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

/// Make sure that the certificate of one batch of a saved plan is intact. Returns whether it had to
/// be recorded again.
pub fn record_certificate(input: &Path, run: &Path, i: usize) -> Result<bool> {
    let _lock = lock_run(run)?;
    let plan = load(run)?;
    let id = plan.jobs.batches.get(i).ok_or_eyre("no such batch")?;
    Job::run("certificate", i, |timings| {
        certificate(input, run, id, i, timings)
    })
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
        self.jobs.check(run)?;
        ensure!(
            self.jobs.batches.len() == self.batches.len(),
            "batch descriptor count"
        );
        for (index, (id, info)) in self.jobs.batches.iter().zip(&self.batches).enumerate() {
            let descriptor: BatchJob = id.read(run)?;
            ensure!(
                descriptor.index == index
                    && descriptor.rows == info.rows
                    && descriptor.estimate_mib == info.estimate_mib,
                "batch descriptor cost differs at {index}"
            );
        }
        Ok(())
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
/// Only trace construction, proving and native K proof verification can raise this.
#[derive(Debug)]
pub struct KernelFailure(pub usize);
impl std::fmt::Display for KernelFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "K rejected the witness for batch {}", self.0)
    }
}
impl std::error::Error for KernelFailure {}

#[derive(Debug)]
pub struct CertificateFailure;
impl std::fmt::Display for CertificateFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("cached certificate failed its integrity check")
    }
}
impl std::error::Error for CertificateFailure {}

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
        let err = kernel_traces(&k, &vk, broken, budget, None, 7).expect_err("trace rejection");
        assert_eq!(err.downcast_ref::<KernelFailure>().unwrap().0, 7);
        let err = kernel_traces(&k, &vk, cert, budget, None, 7).expect_err("memory preflight");
        assert!(!err.is::<KernelFailure>() && err.to_string().contains("--memory-mib"));
        Ok(())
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
