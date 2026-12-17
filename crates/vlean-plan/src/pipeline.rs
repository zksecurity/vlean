//! Bounded proof workers. Only a job that passes native validation reaches its artifact path.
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
    process::{Child, Command, ExitStatus},
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc,
    },
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
use vlean_cert::Certificate;
use vlean_circuit::{Engine, SC};
use vlean_hash as h;
use vlean_hash::F;
use vlean_join::Vk;
use vlean_prove::{JoinProver, KernelTraces, Mode};

mod certificates;
mod conditional;
mod jobs;
mod planning_memory;
mod replay;
mod scheduler;
mod speculation;
mod stored;
pub use certificates::CertificateTimings;
pub(crate) use certificates::{prune as prune_certificates, Candidates};
pub(crate) use conditional::CONDITIONAL_DIRECTORY;
pub(crate) use jobs::{archive_cut, check_cut_archive, BatchWriter, JoinFrontier};
use jobs::{BatchJob, Id, JoinJob, LinkData};
pub(crate) use planning_memory::{LeaseState, RecorderMemory, COORDINATOR_MIB};
pub use replay::ReplayMismatch;
pub(crate) use replay::{replay_prefix, StreamReplay, REPLAY_DIRECTORY};
pub(crate) use scheduler::{kernel_mib, link_mib, KERNEL_MACHINE_MIB_ENV};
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
        c.rules.len() as u64 <= job.effective_budget()?.rows,
        "certificate exceeds row budget"
    );
    ensure!(
        job.layout.is_none() || c.rules.len() as u64 == job.rows,
        "certificate rows differ from the planned measurement"
    );
    Ok(())
}
fn measured_certificate(job: &BatchJob, run: &Path, path: &Path) -> Result<Certificate> {
    certificates::cache_directory_exists(&run.join("certificates"))?;
    let budget = job.effective_budget()?;
    let cert = if let Some(piece) = &job.piece {
        piece.source.cached_certificate(path)
    } else {
        certificates::read_ordinary(
            path,
            budget.rows,
            certificates::binding(run)?,
            job.expected_rows(),
        )
        .inspect_err(|_| {
            // Force re-recording even if the damaged data has a matching
            // byte checksum but cannot decode as the expected certificate.
            let _ = certificates::remove_file(&path.with_extension("check"));
        })
    }
    .wrap_err(CertificateFailure)?;
    ensure!(
        cert.rules.len() as u64 <= budget.rows,
        "certificate exceeds row budget"
    );
    ensure!(
        job.layout.is_none() || cert.rules.len() as u64 == job.rows,
        "certificate rows differ from the planned measurement"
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
    ensure_proof_bounded(dest, vk, check, timings, make, u64::MAX)
}

fn ensure_proof_bounded(
    dest: &Path,
    vk: &Vk,
    check: impl Fn(&Proof<SC>) -> Result<()>,
    timings: &Job,
    make: impl FnOnce() -> Result<Proof<SC>>,
    max_bytes: u64,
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
        let bytes = p.encode_to_vec()?;
        ensure!(
            bytes.len() as u64 <= max_bytes,
            "proof exceeds staging allowance"
        );
        publish(dest, |w| {
            w.write_all(&bytes)?;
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
        println!(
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
    fn expected_rows(&self) -> Option<u64> {
        self.layout.map(|_| self.rows)
    }

    fn needs_extended_repair(&self) -> bool {
        self.extended_recording && self.indices.len() == 1 && self.piece.is_none()
    }

    fn allows_scope(
        &self,
        stage: &str,
        descriptor_count: usize,
        mib: u64,
        budget: crate::Budget,
    ) -> bool {
        !uses_plan_memory(stage)
            || mib > 0
                && (mib <= budget.memory_mib
                    || stage == "certificate"
                        && descriptor_count == 1
                        && self.needs_extended_repair())
    }

    fn certificate_path(&self, run: &Path) -> PathBuf {
        certificate_path(run, self.piece.as_ref().map_or(&self.key, |p| &p.source.0))
    }
    fn kernel_path(&self, run: &Path) -> PathBuf {
        run.join("kernel").join(format!("{}.proof", self.key))
    }
}

fn make_certificate(
    src: &mut Source,
    job: &BatchJob,
    run: &Path,
    record_rows: Option<u64>,
    timings: &Job,
) -> Result<bool> {
    let dest = job.certificate_path(run);
    certificates::cache_directory_exists(&run.join("certificates"))?;
    let binding = certificates::binding(run)?;
    let budget = job.effective_budget()?;
    timings.measure("native_check", || {
        src.check_exports(&job.indices, job.source_exports.iter().copied())
    })?;
    let cached = timings.measure("input_read", || {
        if let Some(piece) = &job.piece {
            piece.source.check_file(&dest).is_ok()
        } else {
            certificates::matches_check(&dest, budget.rows, binding, job.expected_rows())
        }
    });
    if cached {
        return Ok(false);
    }
    let cert = if let Some(piece) = &job.piece {
        timings.measure("input_read", || piece.source.certificate(run))?
    } else {
        timings.measure("native_check", || {
            let ordinary = crate::LayoutPolicy::ordinary(job.layout, job.budget);
            let limit = ordinary.batch_recording_limit(job.indices.len());
            let limit = if job.indices.len() > 1 {
                Some(record_rows.map_or(limit, |rows| rows.min(limit)))
            } else {
                record_rows
            };
            src.emit_recording(&job.indices, limit, None)
        })?
    };
    timings.measure("native_check", || check_cert(job, &cert))?;
    timings.measure("output_write", || {
        if let Some(piece) = &job.piece {
            piece.source.install_certificate(run)
        } else if job.layout.is_some() {
            certificates::write_checked(&dest, &cert, binding).map(drop)
        } else {
            certificates::write(&dest, &cert, binding)
        }
    })?;
    Ok(true)
}

fn kernel(run: &Path, job: BatchJob, timings: &Job) -> Result<bool> {
    let (dest, certificate_path) = (job.kernel_path(run), job.certificate_path(run));
    let proof = KernelProof {
        roots: [job.import_root, job.export_root],
        budget: job.effective_budget()?,
        shape: job.kernel_shape,
        verifier: None,
        max_bytes: u64::MAX,
    };
    proof.prove(&dest, job.index, timings, move || {
        measured_certificate(&job, run, &certificate_path)
    })
}

struct KernelProof {
    roots: [crate::Words; 2],
    budget: crate::Budget,
    shape: Option<crate::cut::KernelShape>,
    verifier: Option<crate::Words>,
    max_bytes: u64,
}

impl KernelProof {
    fn prove(
        self,
        dest: &Path,
        i: usize,
        timings: &Job,
        certificate: impl FnOnce() -> Result<Certificate>,
    ) -> Result<bool> {
        let k = vlean_circuit::KernelCircuit::new();
        let e = Engine::new(app_params_with_100_bits_security(24));
        let (pk, vk) = timings.measure("keygen", || k.keygen(&e));
        ensure!(
            self.verifier
                .is_none_or(|pin| pin == h::to_u32s(&vk.pre_hash)),
            "different kernel verifying key"
        );
        let [a, b] = [digest(self.roots[0])?, digest(self.roots[1])?];
        // The padded-cell check is part of the plan's admission policy. The
        // execution scope independently caps the worker's actual memory use.
        let budget = self.budget;
        let shape = self.shape;
        ensure_proof_bounded(
            dest,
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
                let cert = timings.measure("input_read", certificate)?;
                let ts =
                    timings.measure("trace", || kernel_traces(&k, &vk, cert, budget, shape, i))?;
                let directory = scope_directory().ok();
                let memory = |file| {
                    directory
                        .as_ref()
                        .and_then(|path| fs::read_to_string(path.join(file)).ok())
                        .and_then(|value| value.trim().parse::<u64>().ok())
                };
                println!(
                    "{}",
                    serde_json::json!({"event": "kernel_proving", "index": i,
                        "trace_peak_bytes": memory("memory.peak"),
                        "trace_current_bytes": memory("memory.current"),
                    })
                );
                if let Some(target) = std::env::var_os("VLEAN_KERNEL_PROVE_MIB") {
                    let target = target
                        .to_str()
                        .and_then(|n| n.parse::<u64>().ok())
                        .filter(|&n| n > 0 && n <= budget.memory_mib)
                        .ok_or_eyre("invalid kernel proving reservation")?;
                    // The verified hard limit is the grant. The existing
                    // parent-death signal also covers this waiting phase.
                    let directory = directory.as_ref().ok_or_eyre("missing kernel scope")?;
                    let max = directory.join("memory.max");
                    loop {
                        let bytes: u64 = fs::read_to_string(&max)?.trim().parse()?;
                        ensure!(
                            bytes <= target << 20,
                            "kernel scope exceeds proving reservation"
                        );
                        if bytes == target << 20 {
                            break;
                        }
                        std::thread::sleep(Duration::from_millis(25));
                    }
                }
                timings.measure("prove", || {
                    vlean_prove::prove_owned(&e, &pk, ts).wrap_err(KernelFailure(i))
                })
            },
            self.max_bytes,
        )
    }
}

fn preview_path(run: &Path, layer: u8, before: crate::Words, after: crate::Words) -> PathBuf {
    let hex = |words| vlean_verify::wire::Hex::from(h::from_u32s(words));
    run.join("joins")
        .join(format!("{layer}-{}-{}.proof", hex(before), hex(after)))
}

fn adopt_preview(
    run: &Path,
    index: usize,
    layer: u8,
    before: crate::Words,
    after: crate::Words,
) -> Result<()> {
    // The queue reaches this only after the preview worker checked this exact
    // statement, including when it reused a proof from a previous run.
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let dest = run.join("joins").join(format!("{index}.proof"));
    let source = preview_path(run, layer, before, after);
    if dest.exists() {
        use std::os::unix::fs::MetadataExt;
        let left = fs::metadata(&source)?;
        let right = fs::symlink_metadata(&dest)?;
        if (left.dev(), left.ino()) == (right.dev(), right.ino()) {
            return Ok(());
        }
    }
    let temp = dest.with_extension(format!(
        "link-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::hard_link(&source, &temp)
        .wrap_err_with(|| format!("retain validated preview {source:?}"))?;
    let result = fs::rename(&temp, &dest);
    if result.is_err() {
        let _ = fs::remove_file(temp);
    }
    result?;
    Ok(())
}

fn join(run: &Path, n: &JoinJob, stage: &str, timings: &Job) -> Result<bool> {
    let join_path = run.join("joins").join(format!("{}.proof", n.index));
    let preview_path_for_job = preview_path(run, n.layer, n.before, n.after);
    let dest = match stage {
        "early-join" => preview_path_for_job.clone(),
        _ => join_path,
    };
    let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
    let key = if n.layer == 1 { &first } else { &recursive };
    let vk = key.proving_key().get_vk();
    let before = digest(n.before)?;
    let after = digest(n.after)?;
    let check =
        |x: &Proof<SC>| vlean_join::verify_claimed_roots(&first, &recursive, x, before, after);
    ensure_proof(&dest, &vk, check, timings, || {
        if stage == "join" && preview_path_for_job.exists() {
            if let Ok(p) = timings.measure("input_read", || proof(&vk, &preview_path_for_job)) {
                if timings.measure("self_verify", || check(&p)).is_ok() {
                    return Ok(p);
                }
            }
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
                    let path = match (child.layer, child.preview_before) {
                        (0, _) | (_, None) => {
                            run.join(directory).join(format!("{}.proof", child.index))
                        }
                        (layer, Some(before)) => preview_path(run, layer, before, child.after),
                    };
                    proof(vk, &path)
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
    if stage == "rearrange" {
        return crate::rearrange::worker(run, timings);
    }
    let binding = if uses_plan_memory(stage) || stage == "link" {
        crate::workflow::read_binding(run)?
    } else {
        None
    };
    let load_batch = |id: &String| -> Result<BatchJob> {
        let job: BatchJob = timings.measure("descriptor_read", || Id(id.clone()).read(run))?;
        let (ceiling, layout) = binding.as_ref().map_or((job.budget, job.layout), |config| {
            (config.ceiling(), config.layout)
        });
        let budget = job.check_layout(ceiling, layout)?;
        ensure!(
            job.allows_scope(stage, ids.len(), mib, budget),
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
            created |= make_certificate(
                &mut source,
                &job,
                run,
                binding.as_ref().and_then(|config| config.record_rows),
                timings,
            )
            .wrap_err_with(|| format!("certificate batch {}", job.index))?;
        }
        return Ok(created);
    }
    ensure!(ids.len() == 1, "expected one job descriptor");
    match stage {
        conditional::STAGE => conditional::worker(run, i, mib, &Id(ids[0].clone()), timings),
        "kernel" | "link" => {
            let job = load_batch(&ids[0])?;
            ensure!(job.index == i, "batch job index");
            if stage == "kernel" {
                kernel(run, job, timings)
            } else {
                link(run, &job, timings)
            }
        }
        "early-join" | "join" => {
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
    // Workers inherit the lock. Once we acquire it no surviving planner
    // can still be reading control files left by a killed supervisor.
    for entry in fs::read_dir(run)? {
        let entry = entry?;
        if entry
            .file_name()
            .to_str()
            .is_some_and(is_worker_control_file)
            && !entry.file_type()?.is_dir()
        {
            fs::remove_file(entry.path())?;
        }
    }
    if let Err(error) = conditional::clear(run) {
        eprintln!("cannot clear conditional kernel scratch: {error:#}");
    }
    Ok(lock)
}

fn is_worker_control_file(name: &str) -> bool {
    let Some((unit, extension)) = name
        .strip_prefix("vlean-worker-")
        .and_then(|name| name.split_once(".scope."))
    else {
        return false;
    };
    let mut parts = unit.split('-');
    let decimal = |part: Option<&str>| part.is_some_and(|part| part.parse::<u64>().is_ok());
    decimal(parts.next())
        && parts
            .next()
            .is_some_and(|time| u128::from_str_radix(time, 16).is_ok())
        && decimal(parts.next())
        && parts.next().is_none()
        && (matches!(extension, "lease" | "replay")
            || extension
                .strip_prefix("partial-")
                .and_then(|name| name.split_once('-'))
                .is_some_and(|(pid, serial)| decimal(Some(pid)) && decimal(Some(serial))))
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
            descriptor.check_layout(self.budget, self.layout)?;
            ensure!(
                descriptor.index == index
                    && descriptor.rows == info.rows
                    && descriptor.estimate_mib == info.estimate_mib
                    && descriptor.indices == info.indices
                    && descriptor.kernel_shape == info.kernel_shape
                    && descriptor.piece.is_some() == info.piece.is_some(),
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
    if std::env::var_os("VLEAN_STREAM_PLAN").is_none() {
        if let Err(error) = stored.jobs.prune(run) {
            eprintln!("cannot prune obsolete job files: {error:#}");
        }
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

// Stay below the last measured kernel gain at 67.6M padded cells; the hint slows proofs at 88.1M.
const HUGE_PAGE_KERNEL_LIMIT_MIB: u64 = 8704;

// Each column after the zone name counts free blocks of 2^order base pages.
// Count blocks that can supply a PMD-sized page without synchronous compaction.
fn contiguous_mib(buddyinfo: &str, page: u64, huge: u64) -> Option<u64> {
    if !page.is_power_of_two() || !huge.is_power_of_two() || huge < page {
        return None;
    }
    let mut bytes = 0u64;
    for zone in buddyinfo.lines() {
        let (_, columns) = zone.split_once("zone")?;
        let mut size = page;
        for count in columns.split_whitespace().skip(1) {
            let blocks = count.parse::<u64>().ok()?;
            if size >= huge {
                bytes = bytes.checked_add(blocks.checked_mul(size)?)?;
            }
            size = size.checked_mul(2)?;
        }
    }
    Some(bytes >> 20)
}

fn free_huge_page_mib() -> Option<u64> {
    // SAFETY: sysconf takes a constant selector and no pointers.
    let page = u64::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).ok()?;
    let huge = fs::read_to_string("/sys/kernel/mm/transparent_hugepage/hpage_pmd_size").ok()?;
    contiguous_mib(
        &fs::read_to_string("/proc/buddyinfo").ok()?,
        page,
        huge.trim().parse().ok()?,
    )
}

fn request_huge_pages(
    kind: &str,
    batch_mib: Option<u64>,
    caller_tunables: Option<&std::ffi::OsStr>,
) -> bool {
    caller_tunables.is_none()
        && match kind {
            "kernel" => matches!(batch_mib, Some(1..=HUGE_PAGE_KERNEL_LIMIT_MIB)),
            "link" | "early-join" | "join" => true,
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
pub const CERTIFICATE_FAILURE_EXIT: u8 = 73;
pub const REPLAY_MISMATCH_EXIT: u8 = 74;

#[derive(Debug)]
pub struct CertificateFailure;
impl std::fmt::Display for CertificateFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("cached certificate failed its integrity check")
    }
}
impl std::error::Error for CertificateFailure {}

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

fn scope_memory_event(cgroup: &Path, event: &str) -> Result<u64> {
    fs::read_to_string(cgroup.join("memory.events.local"))?
        .lines()
        .filter_map(|line| line.split_once(' '))
        .find_map(|(name, count)| (name == event).then_some(count))
        .ok_or_else(|| eyre!("missing scope {event} counter"))?
        .parse()
        .wrap_err_with(|| format!("parse scope {event} counter"))
}

pub(crate) fn scope_oom_kills(cgroup: &Path) -> Result<u64> {
    scope_memory_event(cgroup, "oom_kill")
}

pub(crate) fn scope_oom_events(cgroup: &Path) -> Result<u64> {
    scope_memory_event(cgroup, "oom")
}

fn process_oom(status: ExitStatus, before: u64, after: u64) -> bool {
    use std::os::unix::process::ExitStatusExt;
    status.signal() == Some(libc::SIGKILL) && after > before
}

/// Keep the scope populated until the worker is reaped and its OOM counters
/// are read. A recorder kill followed by a planner error is not a planner OOM.
pub fn supervise_worker() -> Result<Option<u8>> {
    use std::os::unix::process::CommandExt;
    if std::env::var_os("VLEAN_SUPERVISE_WORKER").is_none() {
        return Ok(None);
    }
    let cgroup = scope_directory()?;
    let start = Instant::now();
    let before = scope_oom_kills(&cgroup)?;
    println!(
        "{}",
        serde_json::json!({"event": "worker_scope", "directory": cgroup})
    );
    let parent = std::process::id();
    let mut command = Command::new("/proc/self/exe");
    command
        .args(std::env::args_os().skip(1))
        .env_remove("VLEAN_SUPERVISE_WORKER")
        .env("VLEAN_WORKER_PARENT", parent.to_string());
    // SAFETY: the hook invokes only async-signal-safe syscalls before exec.
    unsafe { command.pre_exec(move || die_with_parent(parent as libc::pid_t)) };
    let status = command.status()?;
    if let Some(core_seconds) = fs::read_to_string(cgroup.join("cpu.stat"))
        .ok()
        .and_then(|stats| {
            stats
                .lines()
                .find_map(|line| line.strip_prefix("usage_usec "))?
                .parse::<u64>()
                .ok()
        })
    {
        println!(
            "{}",
            serde_json::json!({"event": "scope_usage",
                "seconds": start.elapsed().as_secs_f64(), "core_seconds": core_seconds as f64 / 1e6,
            })
        );
    }
    if status.code().is_none() && process_oom(status, before, scope_oom_kills(&cgroup)?) {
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
        let chunk = match reader.fill_buf() {
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            result => result?,
        };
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
    _signals: scheduler::Signals,
}

struct ScopedChild {
    process: Child,
    unit: Option<String>,
    stopping: bool,
}

impl ScopedChild {
    fn spawn(command: &mut Command, unit: String) -> Result<Self> {
        use std::os::unix::process::CommandExt;
        let parent = std::process::id() as libc::pid_t;
        command.process_group(0);
        // SAFETY: this hook only performs async-signal-safe syscalls.
        unsafe {
            command.pre_exec(move || {
                die_with_parent(parent)?;
                // Blocking workers can relay directly to a terminal with tostop set.
                if libc::signal(libc::SIGTTOU, libc::SIG_IGN) == libc::SIG_ERR {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        Ok(Self {
            process: command.spawn().wrap_err(WorkerStartup)?,
            unit: Some(unit),
            stopping: false,
        })
    }

    fn cancel(&mut self) {
        self.stopping = true;
        let _ = self.process.kill();
    }

    fn try_wait(&mut self) -> std::io::Result<Option<ExitStatus>> {
        self.process.try_wait()
    }

    fn reap_if_cancelled(&mut self) -> Option<String> {
        use std::os::unix::process::ExitStatusExt;
        if !self.stopping
            && self
                .try_wait()
                .ok()
                .flatten()
                .is_some_and(|s| s.signal().is_none())
        {
            return None;
        }
        let unit = self.unit.take()?;
        self.cancel();
        let _ = self.process.wait();
        Some(unit)
    }

    fn stop_if_cancelled(&mut self) {
        if let Some(unit) = self.reap_if_cancelled() {
            stop_worker_units(&[unit]);
        }
    }
}

impl Drop for ScopedChild {
    fn drop(&mut self) {
        self.stop_if_cancelled();
    }
}

fn stop_worker_units(units: &[String]) {
    use std::os::unix::process::CommandExt;
    if units.is_empty() {
        return;
    }
    // A killed systemd-run can leave a registered scope that its task
    // never entered. Reaping the process is not enough in this window.
    match Command::new("systemctl")
        .process_group(0)
        .args(["stop", "--no-ask-password", "--"])
        .args(units)
        .output()
    {
        Ok(result) if !result.status.success() && result.status.code() != Some(5) => {
            eprintln!(
                "could not stop {}: {}",
                units.join(", "),
                String::from_utf8_lossy(&result.stderr).trim()
            );
        }
        Err(error) => eprintln!("could not stop {}: {error}", units.join(", ")),
        _ => {}
    }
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
            _signals: scheduler::Signals::install()?,
        })
    }

    pub(crate) fn check_interrupted(&self) -> Result<()> {
        scheduler::check_interrupted()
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
        let (mut cmd, unit) = self.command(kind, i, mib, batch_mib, threads, jobs)?;
        if matches!(kind, "plan" | "recover-plan") {
            cmd.env(
                KERNEL_MACHINE_MIB_ENV,
                self.layout_capacity_mib()?.to_string(),
            );
        }
        cmd.stdout(std::process::Stdio::from(std::io::stderr()));
        if kind == "kernel" {
            cmd.stderr(std::process::Stdio::piped());
        }
        scheduler::check_interrupted()?;
        let mut child = ScopedChild::spawn(&mut cmd, unit)?;
        let diagnostic = child
            .process
            .stderr
            .take()
            .map(|stderr| {
                std::thread::Builder::new()
                    .spawn(move || relay_diagnostics(stderr, std::io::stderr()))
            })
            .transpose()?;
        let status = loop {
            if let Err(error) = scheduler::check_interrupted() {
                child.cancel();
                child.stop_if_cancelled();
                if let Some(diagnostic) = diagnostic {
                    let _ = diagnostic.join();
                }
                return Err(error);
            }
            if let Some(status) = child.try_wait()? {
                break status;
            }
            std::thread::sleep(Duration::from_millis(50));
        };
        child.stop_if_cancelled();
        let diagnostic = if let Some(diagnostic) = diagnostic {
            diagnostic
                .join()
                .map_err(|_| eyre!("worker diagnostics relay panicked"))??
        } else {
            String::new()
        };
        scheduler::check_interrupted()?;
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
    ) -> Result<(Command, String)> {
        static NEXT_SCOPE: AtomicU64 = AtomicU64::new(0);
        let parent = std::process::id();
        let serial = NEXT_SCOPE.fetch_add(1, Ordering::Relaxed);
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
            .as_nanos();
        let unit = format!("vlean-worker-{parent}-{now:x}-{serial}.scope");
        let mut cmd = Command::new("systemd-run");
        if scope_oom_policy_available() {
            // A child killed by the cgroup must leave its supervisor alive to retry.
            cmd.args(["-p", "OOMPolicy=continue"]);
        }
        if request_huge_pages(
            kind,
            batch_mib,
            std::env::var_os("GLIBC_TUNABLES").as_deref(),
        ) && free_huge_page_mib().is_some_and(|free| free >= mib)
        {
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
        cmd.env_remove("VLEAN_KERNEL_PROVE_MIB")
            .env_remove(KERNEL_MACHINE_MIB_ENV)
            .env_remove(replay::REPLAY_ENV)
            .env("VLEAN_WORKER_PARENT", parent.to_string())
            .args([
                "--scope",
                "--collect",
                "--unit",
                &unit,
                "-q",
                "-p",
                &format!("MemoryMax={mib}M"),
                "-p",
                "MemorySwapMax=0",
                "-p",
                "TimeoutStopSec=5s",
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
        Ok((cmd, unit))
    }

    pub(crate) fn retry_kernel(&self, plan: &StoredPlan, i: usize) -> Result<()> {
        self.check_interrupted()?;
        let batch = &plan.batches[i];
        let descriptor: BatchJob = plan.jobs.batches[i].read(self.run)?;
        let budget = descriptor.check_layout(plan.budget, plan.layout)?;
        if batch.piece.is_none() {
            certificates::cache_directory_exists(&self.run.join("certificates"))?;
            let dest = certificate_path(self.run, &batch.key);
            certificates::remove_file(&dest)?;
            certificates::remove_file(&dest.with_extension("check"))?;
            self.launch_jobs(
                "certificate",
                i,
                self.certificate_repair_mib(&descriptor)?,
                None,
                None,
                plan.batch_job(i),
            )?;
        }
        self.launch_jobs(
            "kernel",
            i,
            budget.memory_mib.min(self.kernel_capacity_mib()?),
            Some(plan.batches[i].estimate_mib),
            None,
            plan.batch_job(i),
        )
    }
}

fn check_worker_status(
    kind: &str,
    i: usize,
    status: std::process::ExitStatus,
    diagnostic: &str,
) -> Result<()> {
    if kind == "plan" && status.code() == Some(i32::from(REPLAY_MISMATCH_EXIT)) {
        return Err(eyre!("{kind} worker {i}: {status} {diagnostic}")).wrap_err(ReplayMismatch);
    }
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
    fn control_file_cleanup_recognizes_only_worker_names() {
        assert!(is_worker_control_file("vlean-worker-12-a8dd-3.scope.lease"));
        assert!(is_worker_control_file(
            "vlean-worker-12-a8dd-3.scope.replay"
        ));
        assert!(is_worker_control_file(
            "vlean-worker-12-a8dd-3.scope.partial-12-9"
        ));
        assert!(!is_worker_control_file(
            "vlean-worker-foo-a8dd-3.scope.lease"
        ));
        assert!(!is_worker_control_file(
            "vlean-worker-12-a8dd-3.scope.proof"
        ));
        assert!(!is_worker_control_file(
            "vlean-worker-12-a8dd-3.scope.partial-plan"
        ));
    }

    #[test]
    fn a_recorder_kill_does_not_turn_a_planner_error_into_oom() {
        use std::os::unix::process::ExitStatusExt;
        assert!(!process_oom(ExitStatus::from_raw(1 << 8), 0, 1));
        assert!(!process_oom(ExitStatus::from_raw(libc::SIGTERM), 0, 1));
        assert!(!process_oom(ExitStatus::from_raw(libc::SIGKILL), 1, 1));
        assert!(process_oom(ExitStatus::from_raw(libc::SIGKILL), 0, 1));
    }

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
        let err = kernel_traces(&k, &vk, broken, budget, None, 7).expect_err("trace rejection");
        assert_eq!(err.downcast_ref::<KernelFailure>().unwrap().0, 7);
        let err = kernel_traces(&k, &vk, cert, budget, None, 7).expect_err("memory preflight");
        assert!(!err.is::<KernelFailure>() && err.to_string().contains("--memory-mib"));
        Ok(())
    }

    #[test]
    fn promoted_certificate_repairs_with_the_bound_recording_limit() -> Result<()> {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/IdProof.ndjson");
        let run = std::env::temp_dir().join(format!("vlean-whole-repair-{}", std::process::id()));
        fs::create_dir(&run)?;
        let ceiling = Budget {
            rows: 250,
            memory_mib: 4096,
        };
        let layout = crate::LayoutPolicy::new(ceiling, Some(12), Some(2048))?;
        let binding = |record_rows| {
            publish(&run.join("binding.json"), |w| {
                Ok(serde_json::to_writer(
                    w,
                    &serde_json::json!({
                        "software": "fixture",
                        "export": "fixture",
                        "initial": vlean_verify::wire::Hex::empty(),
                        "rows": ceiling.rows,
                        "memory_mib": ceiling.memory_mib,
                        "record_rows": record_rows,
                        "layout": layout,
                    }),
                )?)
            })
        };
        binding(250)?;
        let selection = Selection {
            layout,
            record_rows: Some(250),
            ..Selection::default()
        };
        unsafe {
            crate::plan_selected_in(
                &input,
                &run,
                &crate::Coverage::default(),
                ceiling,
                crate::Mode::Strict,
                None,
                &selection,
                None,
            )?;
        }
        let plan = load(&run)?;
        let id = plan.jobs.batches[0].clone();
        let job: BatchJob = id.read(&run)?;
        assert_eq!(job.tier, Some(crate::select::LayoutTier::Ceiling));
        let path = job.certificate_path(&run);
        fs::write(&path, b"damaged")?;
        assert!(measured_certificate(&job, &run, &path)
            .err()
            .unwrap()
            .is::<CertificateFailure>());
        let repair = || {
            worker(
                &input,
                &run,
                "certificate",
                0,
                ceiling.memory_mib,
                std::slice::from_ref(&id.0),
                &Job::start(),
            )
        };
        binding(1)?;
        assert!(repair().unwrap_err().is::<crate::select::BudgetLimit>());
        binding(250)?;
        assert!(repair()?);
        assert!(!repair()?);
        let cert = measured_certificate(&job, &run, &path)?;
        assert_eq!(cert.rules.len() as u64, job.rows);
        check_cert(&job, &cert)?;
        fs::remove_dir_all(run)?;
        Ok(())
    }
    #[test]
    fn huge_page_headroom_counts_only_already_contiguous_blocks() {
        let zones = "Node 0, zone   Normal 999 3 2 1 4 2\nNode 1, zone   Normal 111 2 0 0 1 0";
        // 64 KiB base pages with 1 MiB and 2 MiB blocks in the last two columns.
        assert_eq!(contiguous_mib(zones, 65536, 1 << 20), Some(9));
        assert_eq!(contiguous_mib(zones, 65536, 2 << 20), Some(4));
        assert_eq!(contiguous_mib(zones, 4096, 2 << 20), Some(0));
        assert_eq!(contiguous_mib("bad", 4096, 2 << 20), None);
        assert_eq!(contiguous_mib(zones, 4096, 0), None);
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
