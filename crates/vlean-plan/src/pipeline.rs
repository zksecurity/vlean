//! Bounded proof workers. Only a job that passes native validation reaches its artifact path.
use crate::{
    select::{core, Source},
    timing::{Job, RunTimings},
    tree::{digest, Arena},
    Batch, Plan, Token,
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
use vlean_join::{prehashed::Assumption, Before, Mode, Vk};
use vlean_spike::{Engine, F, SC};

mod certificates;
pub use certificates::CertificateTimings;
pub(crate) use certificates::{prune as prune_certificates, Candidates};

pub(crate) fn load(run: &Path) -> Result<Plan> {
    let path = run.join("plan.json");
    serde_json::from_reader(BufReader::new(vlean_verify::wire::open_input(&path)?))
        .wrap_err_with(|| format!("read {path:?}"))
}
fn boundaries(plan: &Plan, i: usize) -> Result<(h::Digest, h::Digest)> {
    let b = &plan.batches[i];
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

fn path(p: &Plan, run: &Path, stage: &str, i: usize) -> Result<PathBuf> {
    Ok(match stage {
        "certificate"
            if p.pieces
                .get(&i)
                .is_some_and(|piece| piece.certificate.is_none()) =>
        {
            run.join("pieces").join(format!("{i}.bin"))
        }
        "certificate" | "kernel" => {
            let (a, b) = boundaries(p, i)?;
            let key = certificates::key(&a, &b);
            if stage == "kernel" {
                run.join("kernel").join(format!("{key}.proof"))
            } else {
                run.join("certificates").join(format!("{key}.bin"))
            }
        }
        "link" => run.join("links").join(format!("{i}.proof")),
        "join" => run.join("joins").join(format!("{i}.proof")),
        "final" => run.join("final.proof"),
        _ => eyre::bail!("unknown stage {stage}"),
    })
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
    fs::create_dir_all(dest.parent().unwrap())
        .wrap_err_with(|| format!("create parent of {dest:?}"))?;
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let (tmp, file) = loop {
        let tmp = dest.with_extension(format!(
            "partial-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        match File::create_new(&tmp) {
            Ok(file) => break (tmp, file),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error).wrap_err_with(|| format!("stage {dest:?}")),
        }
    };
    let result = (|| {
        let result = write(file).wrap_err_with(|| format!("write {dest:?}"))?;
        #[cfg(test)]
        sample_certificate_files(dest)?;
        fs::rename(&tmp, dest).wrap_err_with(|| format!("publish {dest:?}"))?;
        Ok(result)
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}
fn read_cert(path: &Path) -> Result<Certificate> {
    Ok(Certificate::read(
        BufReader::new(vlean_verify::wire::open_input(path)?),
        Format::Bincode,
        certificates::CERTIFICATE_LIMIT,
    )?)
}
fn check_cert(plan: &Plan, i: usize, c: &Certificate) -> Result<()> {
    let b = vlean_refcheck::check(c)?;
    let (a, e) = boundaries(plan, i)?;
    if let Some(piece) = plan.pieces.get(&i) {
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
            .eq(plan.batches[i].export_payloads.iter().copied()),
        "certificate export sequence"
    );
    ensure!(
        b.import_chain == h::to_u32s(&a) && b.export_root == h::to_u32s(&e),
        "certificate commitments"
    );
    ensure!(
        b.imports
            .iter()
            .map(core)
            .eq(plan.batches[i].imports.iter().map(|x| x.core)),
        "certificate import sequence"
    );
    ensure!(
        c.rules.len() as u64 <= plan.budget.rows,
        "certificate exceeds row budget"
    );
    Ok(())
}
fn measured_certificate(plan: &Plan, i: usize, path: &Path, timings: &Job) -> Result<Certificate> {
    let cert = timings.measure("input_read", || read_cert(path))?;
    timings.measure("native_check", || check_cert(plan, i, &cert))?;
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
fn prefix(plan: &Plan, mut i: usize) -> Result<Vec<Assumption>> {
    while let Some(&l) = plan.nodes[i].children.first() {
        i = l
    }
    let count = plan.nodes[i].batch.ok_or_eyre("missing link")?;
    let mut a = Arena::default();
    let mut r = a.before(&plan.manifest)?;
    let logical = plan.logical_index(count);
    if logical != 0 {
        let ids = plan.manifest.batches[..logical]
            .iter()
            .map(|b| a.batch(b))
            .collect::<Result<Vec<_>>>()?;
        let lib = a.canonical(&ids);
        r = if a.words(r) == h::to_u32s(&h::empty()) {
            lib
        } else {
            a.node(r, lib)
        }
    }
    if let Some(piece) = plan.pieces.get(&count) {
        let mut xs = vec![];
        for (j, _) in plan
            .pieces
            .range(..count)
            .rev()
            .take_while(|(_, p)| p.logical_batch == piece.logical_batch)
        {
            let mut leaves = vec![];
            for &[address, info, axioms] in &plan.batches[*j].export_payloads {
                ensure!(
                    axioms == h::to_u32s(&h::axiom_set(&[])?),
                    "judgment axiom convention"
                );
                leaves.push(a.leaf(&crate::Entry {
                    name: String::new(),
                    address,
                    info,
                    axioms: vec![],
                })?);
            }
            xs.push(a.canonical(&leaves));
        }
        xs.reverse();
        if !xs.is_empty() {
            let lib = a.canonical(&xs);
            r = if a.nodes[r].digest == h::empty() {
                lib
            } else {
                a.node(r, lib)
            };
        }
    }
    ensure!(
        a.words(r) == plan.batches[count].before,
        "reconstructed job before root"
    );
    a.tokens(r)
        .into_iter()
        .map(|x| {
            Ok(match x {
                Token::Empty => Assumption::Empty,
                Token::Branch => Assumption::Branch,
                Token::Entry(e) => Assumption::Entry {
                    address: digest(e.address)?,
                    info: digest(e.info)?,
                    axiom_set: h::axiom_set(
                        &e.axioms
                            .into_iter()
                            .map(digest)
                            .collect::<Result<Vec<_>>>()?,
                    )?,
                },
                Token::Subtree(_) => unreachable!(),
            })
        })
        .collect()
}
fn link(p: &Plan, run: &Path, i: usize, b: &Batch, dest: &Path, timings: &Job) -> Result<bool> {
    let (vk, l) = timings.measure("keygen", || -> Result<_> {
        let (_, vk) = vlean_circuit::KernelCircuit::new()
            .keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let vk = Arc::new(vk);
        let l = vlean_link::LinkProver::new(vk.clone())?;
        Ok((vk, l))
    })?;
    let l_vk = l.pk.get_vk();
    let pin = l.kernel_pin();
    let roots = [digest(b.before)?, digest(b.after)?].concat();
    ensure_proof(
        dest,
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
            let child =
                timings.measure("input_read", || proof(&vk, &path(p, run, "kernel", i)?))?;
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
                        before: digest(b.before)?,
                        anchor: digest(b.anchor)?,
                        anchor_path: &levels(&b.anchor_path)?,
                        append: b.append,
                        imports: &imports,
                        export_payloads: &b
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

fn check_source(src: &Source, p: &Plan, i: usize) -> Result<()> {
    if let Some(piece) = p.pieces.get(&i) {
        src.check_exports(
            &p.batches[i].indices,
            p.manifest.batches[piece.logical_batch]
                .iter()
                .map(|e| Ok(h::to_u32s(&e.core()?)))
                .collect::<Result<Vec<_>>>()?,
        )
    } else {
        src.check_planned_exports(p, i)
    }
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

fn make_certificate(
    src: &mut Source,
    p: &Plan,
    run: &Path,
    i: usize,
    dest: &Path,
    timings: &Job,
) -> Result<bool> {
    let batch = &p.batches[i];
    timings.measure("native_check", || check_source(src, p, i))?;
    let ordinary = !p.pieces.contains_key(&i);
    let cached = timings.measure("input_read", || {
        ordinary
            .then(|| certificates::matches_check(dest, p.budget.rows))
            .flatten()
    });
    match cached {
        Some(true) => return Ok(false),
        None => {
            if let Ok(cert) = measured_certificate(p, i, dest, timings) {
                if ordinary {
                    timings.measure("output_write", || {
                        note_certificate_check(certificates::remember(dest, &cert))
                    });
                }
                return Ok(false);
            }
        }
        Some(false) => {}
    }
    let cert = if let Some(piece) = p.pieces.get(&i) {
        match &piece.certificate {
            Some(c) => c.clone(),
            None => timings.measure("input_read", || {
                read_cert(&run.join("pieces").join(format!("{i}.bin")))
            })?,
        }
    } else {
        timings.measure("native_check", || {
            src.emit(&batch.indices, p.budget.recording_limit())
        })?
    };
    timings.measure("native_check", || check_cert(p, i, &cert))?;
    timings.measure("output_write", || {
        if ordinary {
            certificates::write(dest, &cert)?;
        } else {
            publish(dest, |w| Ok(cert.write(w, Format::Bincode)?))?;
        }
        Ok::<_, eyre::Report>(())
    })?;
    Ok(true)
}

fn uses_plan_memory(stage: &str) -> bool {
    matches!(
        stage,
        "kernel" | "certificate" | "certificates" | "piece-certificates"
    )
}

fn worker(input: &Path, run: &Path, stage: &str, i: usize, timings: &Job) -> Result<bool> {
    if stage == "aggregate" {
        return crate::publication::aggregate_worker(run, timings);
    }
    let plan = timings.measure("descriptor_read", || load(run))?;
    let p = &plan;
    if stage == "piece-certificates" {
        // The importer metadata and the plan are identical across spooled
        // pieces. Validate every occurrence sequence and statement in one
        // bounded process, dropping each witness before reading the next.
        let mut src = timings.measure("input_read", || Source::new(input))?;
        timings.measure("native_check", || src.use_initial(&p.manifest))?;
        for (&j, piece) in &p.pieces {
            if piece.certificate.is_none() {
                timings.measure("native_check", || check_source(&src, p, j))?;
                measured_certificate(p, j, &path(p, run, "certificate", j)?, timings)
                    .wrap_err_with(|| format!("checking spooled certificate {j}"))?;
            }
        }
        return Ok(false);
    }
    let dest = path(p, run, stage, i)?;
    match stage {
        "certificate" => {
            let mut src = timings.measure("input_read", || Source::new(input))?;
            timings.measure("native_check", || src.use_initial(&p.manifest))?;
            make_certificate(&mut src, p, run, i, &dest, timings)
        }
        "kernel" => {
            let certificate_path = path(p, run, "certificate", i)?;
            let ordinary = !p.pieces.contains_key(&i);
            let k = vlean_circuit::KernelCircuit::new();
            let e = Engine::new(app_params_with_100_bits_security(24));
            let (pk, vk) = timings.measure("keygen", || k.keygen(&e));
            let (a, b) = boundaries(p, i)?;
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
                    let cert = measured_certificate(&plan, i, &certificate_path, timings)
                        .inspect_err(|_| {
                            if ordinary {
                                // Removing a rejected file requests a separate recording scope.
                                let _ = fs::remove_file(&certificate_path);
                                let _ = fs::remove_file(certificate_path.with_extension("check"));
                            }
                        })?;
                    let budget = plan.budget;

                    // A large split plan embeds all other piece stores. Once
                    // this statement is checked, K only needs its own traces.
                    drop(plan);
                    let ts =
                        timings.measure("trace", || kernel_traces(&k, &vk, cert, budget, i))?;
                    timings.measure("prove", || {
                        vlean_spike::kernel::circuit::prove_owned(&e, &pk, ts)
                            .wrap_err(KernelFailure(i))
                    })
                },
            )
        }
        "link" => link(p, run, i, &p.batches[i], &dest, timings),
        "join" | "final" => {
            let (first, recursive) = timings.measure("keygen", vlean_join::generate_keys)?;
            let n = &p.nodes[i];
            let key = if n.layer == 1 { &first } else { &recursive };
            let vk = key.proving_key().get_vk();
            let accepted = timings.measure("native_check", || prefix(p, i))?;
            let check = |x: &Proof<SC>| {
                vlean_join::verify_root(
                    &first,
                    &recursive,
                    x,
                    Before::Assumptions(&accepted),
                    digest(n.after)?,
                )?;
                Ok(())
            };
            ensure_proof(&dest, &vk, check, timings, || {
                if stage == "final" {
                    return timings.measure("input_read", || proof(&vk, &path(p, run, "join", i)?));
                }
                let children = timings.measure("input_read", || {
                    n.children
                        .iter()
                        .map(|&j| {
                            let node = &p.nodes[j];
                            let stage = if node.layer == 0 { "link" } else { "join" };
                            let k = match node.layer {
                                0 => first.child_vk(0)?,
                                1 => recursive.child_vk(1)?,
                                _ => recursive.child_vk(2)?,
                            };
                            proof(k, &path(p, run, stage, node.batch.unwrap_or(j))?)
                        })
                        .collect::<Result<Vec<_>>>()
                })?;
                if let Some(prune) = p.prunes.get(&i) {
                    let ctx = timings.measure("trace", || -> Result<_> {
                    use crate::pieces::Item;
                    let opened = prune
                        .items
                        .iter()
                        .filter_map(|x| match x {
                            Item::Open { digest: d, path } => {
                                Some(digest(*d).and_then(|d| Ok((d, levels(path)?))))
                            }
                            _ => None,
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let mut cursor = opened.iter();
                    let items = prune
                        .items
                        .iter()
                        .map(|x| match x {
                            Item::Branch => vlean_join::Item::Branch,
                            Item::Open { .. } => {
                                let (d, path) = cursor.next().unwrap();
                                vlean_join::Item::Open(*d, path)
                            }
                        })
                        .collect::<Vec<_>>();
                    let ctx = key.proving_ctx(&children, Mode::Rearrange(&items))?;
                    let pk = key.proving_key();
                    let cells = ctx
                        .per_trace
                        .iter()
                        .map(|(i, t)| {
                            let w = &pk.per_air[*i].vk.params.width;
                            t.height() * (w.common_main + w.cached_mains.iter().sum::<usize>())
                        })
                        .sum::<usize>();
                    let actual_optional = ctx
                        .per_trace
                        .iter()
                        .filter(|(air, _)| matches!(air, 43 | 44))
                        .map(|(air, t)| t.height() * pk.per_air[*air].vk.params.width.total_width())
                        .sum::<usize>();
                    ensure!(
                        actual_optional == prune.padded_item_and_path_cells,
                        "planned prune table cost differs from Join context"
                    );
                    println!(
                        "{}",
                        serde_json::json!({"stage":"prune_fit","index":i,"retained_items":opened.len(),
                        "path_rows":prune.path_rows,"item_and_path_cells":actual_optional,"padded_main_cells":cells,
                        "before":p.nodes[n.children[0]].after,"after":n.after})
                    );
                    Ok(ctx)
                    })?;
                    timings
                        .measure("prove", || key.prove_ctx(ctx))
                        .wrap_err("Rearrange proof")
                } else {
                    let ctx = timings
                        .measure("trace", || key.proving_ctx(&children, Mode::Replace(&[])))?;
                    timings.measure("prove", || key.prove_ctx(ctx))
                }
            })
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
pub fn save_plan(run: &Path, plan: &Plan) -> Result<()> {
    let _lock = lock_run(run)?;
    save_locked(run, plan)
}
pub(crate) fn storage_exhausted(error: &eyre::Report) -> bool {
    use std::io::{Error, ErrorKind};

    error.chain().any(|cause| {
        let kind = cause
            .downcast_ref::<Error>()
            .map(Error::kind)
            .or_else(|| cause.downcast_ref::<serde_json::Error>()?.io_error_kind());
        matches!(
            kind,
            Some(ErrorKind::StorageFull | ErrorKind::QuotaExceeded)
        )
    })
}

pub(crate) fn save_locked(run: &Path, plan: &Plan) -> Result<()> {
    publish(&run.join("plan.json"), |w| {
        Ok(serde_json::to_writer(w, plan)?)
    })?;
    publish(&run.join("manifest.json"), |w| {
        Ok(serde_json::to_writer(w, &plan.manifest)?)
    })
}
fn validate_plan(plan: &Plan) -> Result<()> {
    plan.budget.validate()?;
    ensure!(
        plan.chunk_rows != Some(0),
        "invalid packing chunk row limit"
    );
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
    Arena::default().read(&plan.manifest)?;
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
// A shared worker can publish a prefix before failing. Per-batch scopes
// can reuse that prefix and record any missing or rejected certificates.
fn ordinary_certificates(
    count: usize,
    mut job: impl FnMut(&str, usize) -> Result<()>,
) -> Result<()> {
    if count > 1 {
        match job("certificates", 0) {
            Ok(()) => return Ok(()),
            Err(error) => eprintln!("retrying certificates in per-batch scopes after {error:#}"),
        }
    }
    for i in 0..count {
        job("certificate", i)?;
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
fn ready_first_layer(plan: &Plan, index: usize) -> bool {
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
        let mut cmd = Command::new("systemd-run");
        if matches!(kind, "plan" | "recover-plan") && scope_oom_policy_available() {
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
            .arg(self.input)
            .arg(self.run)
            .arg(kind)
            .arg(i.to_string())
            .stdout(std::process::Stdio::from(std::io::stderr()));
        let (status, diagnostic) = if matches!(kind, "kernel" | "record") {
            let mut child = cmd
                .stderr(std::process::Stdio::piped())
                .spawn()
                .wrap_err(WorkerStartup)?;
            let stderr = child.stderr.take().unwrap();
            let log = if kind == "record" {
                // The caller adds the original export path to the worker's error.
                relay_diagnostics(stderr, std::io::sink())
            } else {
                relay_diagnostics(stderr, std::io::stderr())
            };
            (child.wait()?, log?)
        } else {
            (cmd.status().wrap_err(WorkerStartup)?, String::new())
        };

        if kind == "record" && !diagnostic.is_empty() {
            if !status.success() {
                return Err(eyre!(diagnostic));
            }
            eprintln!("{diagnostic}");
        }
        if kind == "kernel" && status.code() == Some(i32::from(KERNEL_FAILURE_EXIT)) {
            return Err(eyre!("{kind} worker {i}: {status} {diagnostic}"))
                .wrap_err(KernelFailure(i));
        }
        ensure!(status.success(), "{kind} worker {i} failed ({status})");
        Ok(())
    }

    pub(crate) fn execute(&self, timings: &mut RunTimings) -> Result<()> {
        let start = Instant::now();
        let plan = load(self.run)?;
        validate_plan(&plan)?;
        if let Err(error) = prune_certificates(&plan, self.run) {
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
            self.launch(
                kind,
                i,
                scope_mib(kind),
                plan.batches.get(i).map(|b| b.estimate_mib),
                threads,
            )
        };
        let job = |kind: &str, i| launch(kind, i, None);
        let start = Instant::now();
        let spooled = |i| plan.pieces.get(&i).is_some_and(|p| p.certificate.is_none());
        if let Some(first) = (0..plan.batches.len()).find(|&i| spooled(i)) {
            job("piece-certificates", first)?;
        }
        if plan.pieces.is_empty() {
            ordinary_certificates(plan.batches.len(), job)?;
        } else {
            for i in (0..plan.batches.len()).filter(|&i| !spooled(i)) {
                job("certificate", i)?;
            }
        }
        timings.add("certificate", start);
        let batches: Vec<_> = (0..plan.batches.len()).collect();
        for stage in ["kernel", "link"] {
            let start = Instant::now();
            let result = paired_jobs(&batches, pair_threads(stage), |i, threads| {
                let result = launch(stage, i, threads);
                if stage == "kernel"
                    && result.is_err()
                    && !plan.pieces.contains_key(&i)
                    && !path(&plan, self.run, "certificate", i)?.exists()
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
        let start = Instant::now();
        let first: Vec<_> = (0..plan.nodes.len())
            .filter(|&i| ready_first_layer(&plan, i))
            .collect();
        if let Some(threads) = pair_threads("join") {
            paired_jobs(&first, Some(threads), |i, threads| {
                launch("join", i, threads)
            })?;
        }
        for (i, node) in plan.nodes.iter().enumerate() {
            if node.layer != 0 && (pair_threads("join").is_none() || !ready_first_layer(&plan, i)) {
                job("join", i)?;
            }
        }
        timings.add("join", start);
        let start = Instant::now();
        let result = job("final", plan.nodes.len() - 1);
        timings.add("final", start);
        result
    }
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
pub fn timed_worker(input: &Path, run: &Path, stage: &str, i: usize) -> Result<()> {
    let timings = Job::start();
    let dir = scope_directory()?;
    let result = (|| {
        let budget = if uses_plan_memory(stage) {
            timings
                .measure("descriptor_read", || load(run))?
                .budget
                .memory_mib
        } else {
            10240
        };
        check_scope(&dir, budget)?;
        if stage == "certificates" {
            let plan = timings.measure("descriptor_read", || load(run))?;
            ensure!(
                plan.pieces.is_empty(),
                "expected ordinary certificate batches"
            );
            let mut source = timings.measure("input_read", || Source::new(input))?;
            timings.measure("native_check", || source.use_initial(&plan.manifest))?;
            let mut created = false;
            for j in 0..plan.batches.len() {
                let dest = path(&plan, run, "certificate", j)?;
                created |= make_certificate(&mut source, &plan, run, j, &dest, &timings)
                    .wrap_err_with(|| {
                        format!("certificate batch {j}, units {:?}", plan.batches[j].units)
                    })?;
            }
            Ok(created)
        } else {
            worker(input, run, stage, i, &timings)
        }
    })();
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
    fn shared_worker_failure_retries_batches_in_order_and_propagates_the_batch_error() {
        let mut attempts = Vec::new();
        let error = ordinary_certificates(3, |kind, i| {
            attempts.push((kind.to_owned(), i));
            ensure!(kind != "certificates", "scope exhausted");
            ensure!(i != 2, "certificate batch 2 recovery hint");
            Ok(())
        })
        .unwrap_err();
        assert_eq!(
            attempts,
            [
                ("certificates", 0),
                ("certificate", 0),
                ("certificate", 1),
                ("certificate", 2)
            ]
            .map(|(s, i)| (s.to_owned(), i))
        );
        assert_eq!(error.to_string(), "certificate batch 2 recovery hint");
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
        let source = Source::new(&input)?;
        for (i, n) in p.nodes.iter().enumerate() {
            let _ = prefix(&p, i)?;
            if let Some(b) = n.batch {
                if let Some(piece) = p.pieces.get(&b) {
                    check_cert(&p, b, piece.certificate.as_ref().unwrap())?;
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
