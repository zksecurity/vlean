//! Sequential proof jobs and their reusable artifacts.
use crate::{
    select::{core, Source},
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

fn load(run: &Path) -> Result<Plan> {
    Ok(serde_json::from_reader(BufReader::new(File::open(
        run.join("plan.json"),
    )?))?)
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
        Ok(w.flush()?)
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
    fs::create_dir_all(dest.parent().unwrap())?;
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
            Err(error) => return Err(error.into()),
        }
    };
    let result = (|| {
        let result = write(file)?;
        #[cfg(test)]
        sample_certificate_files(dest)?;
        fs::rename(&tmp, dest)?;
        Ok(result)
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}
fn read_cert(path: &Path) -> Result<Certificate> {
    Ok(Certificate::read(
        BufReader::new(File::open(path)?),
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
fn checked_certificate(plan: &Plan, i: usize, path: &Path) -> Result<Certificate> {
    let cert = read_cert(path)?;
    check_cert(plan, i, &cert)?;
    Ok(cert)
}

pub(crate) fn note_candidate_result(result: Result<()>) {
    if let Err(error) = result {
        eprintln!("cannot save planned certificate: {error:#}");
    }
}

fn note_certificate_check(result: Result<()>) {
    if let Err(error) = result {
        eprintln!("cannot save certificate checksum: {error:#}");
    }
}

pub(crate) fn proof(vk: &Vk, p: &Path) -> Result<Proof<SC>> {
    Ok(Proof::decode_from_bytes_using_vk(&vk.inner, &fs::read(p)?)?)
}
fn ensure_proof(
    dest: &Path,
    vk: &Vk,
    check: impl Fn(&Proof<SC>) -> Result<()>,
    make: impl FnOnce() -> Result<Proof<SC>>,
) -> Result<bool> {
    if dest.exists() {
        let old = proof(vk, dest).and_then(|p| check(&p));
        if old.is_ok() {
            return Ok(false);
        }
        eprintln!("rebuilding {} after {}", dest.display(), old.unwrap_err());
    }
    let p = make()?;
    check(&p)?;
    publish(dest, |w| {
        w.write_all(&p.encode_to_vec()?)?;
        Ok(())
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
fn link(p: &Plan, run: &Path, i: usize, b: &Batch, dest: &Path) -> Result<bool> {
    let (_, vk) = vlean_circuit::KernelCircuit::new()
        .keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let vk = Arc::new(vk);
    let l = vlean_link::LinkProver::new(vk.clone())?;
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
        || {
            let child = proof(&vk, &path(p, run, "kernel", i)?)?;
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
            l.prove(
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
        },
    )
}
fn memory_recovery(b: &Batch) -> String {
    match b.units.as_slice() {
        [unit] => {
            format!("repeat plan with --failed-unit {unit:?} to exclude every unit with this display name and, in strict mode, their dependents")
        }
        _ => "repeat plan with the same selection and a smaller --rows".into(),
    }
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

fn make_certificate(src: &mut Source, p: &Plan, run: &Path, i: usize, dest: &Path) -> Result<bool> {
    let batch = &p.batches[i];
    check_source(src, p, i)?;
    let ordinary = !p.pieces.contains_key(&i);
    let cached = ordinary
        .then(|| certificates::matches_check(dest, p.budget.rows))
        .flatten();
    match cached {
        Some(true) => return Ok(false),
        None => {
            if let Ok(cert) = checked_certificate(p, i, dest) {
                if ordinary {
                    note_certificate_check(certificates::remember(dest, &cert));
                }
                return Ok(false);
            }
        }
        Some(false) => {}
    }
    let cert = if let Some(piece) = p.pieces.get(&i) {
        match &piece.certificate {
            Some(c) => c.clone(),
            None => read_cert(&run.join("pieces").join(format!("{i}.bin")))?,
        }
    } else {
        src.emit(&batch.indices, p.budget.recording_limit())?
    };
    check_cert(p, i, &cert)?;
    if ordinary {
        certificates::write(dest, &cert)?;
    } else {
        publish(dest, |w| Ok(cert.write(w, Format::Bincode)?))?;
    }
    Ok(true)
}

fn uses_plan_memory(stage: &str) -> bool {
    matches!(
        stage,
        "kernel" | "certificate" | "certificates" | "piece-certificates"
    )
}

fn worker(input: &Path, run: &Path, stage: &str, i: usize) -> Result<bool> {
    let plan = load(run)?;
    let p = &plan;
    if stage == "piece-certificates" {
        // The importer metadata and the plan are identical across spooled
        // pieces. Validate every occurrence sequence and statement in one
        // bounded process, dropping each witness before reading the next.
        let src = Source::new(input)?;
        for (&j, piece) in &p.pieces {
            if piece.certificate.is_none() {
                check_source(&src, p, j)?;
                check_cert(p, j, &read_cert(&path(p, run, "certificate", j)?)?)
                    .wrap_err_with(|| format!("checking spooled certificate {j}"))?;
            }
        }
        return Ok(false);
    }
    let dest = path(p, run, stage, i)?;
    match stage {
        "certificate" => {
            let mut src = Source::new(input)?;
            make_certificate(&mut src, p, run, i, &dest)
        }
        "kernel" => {
            let certificate_path = path(p, run, "certificate", i)?;
            let ordinary = !p.pieces.contains_key(&i);
            let k = vlean_circuit::KernelCircuit::new();
            let e = Engine::new(app_params_with_100_bits_security(24));
            let (pk, vk) = k.keygen(&e);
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
                    stark(&vk, x)
                },
                || {
                    let cert =
                        checked_certificate(&plan, i, &certificate_path).inspect_err(|_| {
                            if ordinary {
                                // Removing a rejected file requests a separate recording scope.
                                let _ = fs::remove_file(&certificate_path);
                                let _ = fs::remove_file(certificate_path.with_extension("check"));
                            }
                        })?;
                    let budget = plan.budget;
                    let recovery = memory_recovery(&plan.batches[i]);
                    // A large split plan embeds all other piece stores. Once
                    // this statement is checked, K only needs its own traces.
                    drop(plan);
                    let ts = k.traces(&cert, &vk)?;
                    drop(cert);
                    let cells = ts
                        .iter()
                        .flatten()
                        .map(|t| t.matrix.values.len() as u64)
                        .sum();
                    budget.check_padded(cells).wrap_err_with(|| {
                        format!(
                            "K memory preflight failed: {recovery} in this run directory, then run again"
                        )
                    })?;
                    vlean_spike::kernel::circuit::prove(&e, &pk, &ts)
                },
            )
        }
        "link" => link(p, run, i, &p.batches[i], &dest),
        "join" | "final" => {
            let (first, recursive) = vlean_join::generate_keys()?;
            let n = &p.nodes[i];
            let key = if n.layer == 1 { &first } else { &recursive };
            let vk = key.proving_key().get_vk();
            let accepted = prefix(p, i)?;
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
            ensure_proof(&dest, &vk, check, || {
                if stage == "final" {
                    return proof(&vk, &path(p, run, "join", i)?);
                }
                let children = n
                    .children
                    .iter()
                    .map(|&j| {
                        let node = &p.nodes[j];
                        let stage = if node.layer == 0 { "link" } else { "join" };
                        let k = match node.layer {
                            0 => {
                                let (_, vk) = vlean_circuit::KernelCircuit::new()
                                    .keygen(&Engine::new(app_params_with_100_bits_security(24)));
                                vlean_link::LinkProver::new(Arc::new(vk))?.pk.get_vk()
                            }
                            1 => first.proving_key().get_vk(),
                            _ => recursive.proving_key().get_vk(),
                        };
                        proof(&k, &path(p, run, stage, node.batch.unwrap_or(j))?)
                    })
                    .collect::<Result<Vec<_>>>()?;
                if let Some(prune) = p.prunes.get(&i) {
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
                    use openvm_stark_backend::prover::DeviceDataTransporter;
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
                    let engine = Engine::new(pk.params.clone());
                    engine
                        .prove(&engine.device().transport_pk_to_device(pk), ctx)
                        .map_err(|e| eyre!("Rearrange proof: {e:?}"))
                } else {
                    key.prove(&children, Mode::Replace(&[]))
                }
            })
        }
        _ => eyre::bail!("unknown stage"),
    }
}
pub(crate) fn lock_run(run: &Path) -> Result<File> {
    fs::create_dir_all(run)?;
    let lock = File::create(run.join("run.lock"))?;
    lock.try_lock().wrap_err("run already active")?;
    Ok(lock)
}
pub fn save_plan(run: &Path, plan: &Plan) -> Result<()> {
    let _lock = lock_run(run)?;
    save_locked_plan(run, plan)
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

pub(crate) fn save_locked_plan(run: &Path, plan: &Plan) -> Result<()> {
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

pub fn execute(bin: &Path, input: &Path, run: &Path) -> Result<()> {
    let _lock = lock_run(run)?;
    let plan = load(run)?;
    validate_plan(&plan)?;
    if let Err(error) = prune_certificates(&plan, run) {
        eprintln!("cannot prune unreferenced certificates: {error:#}");
    }
    // A plan is the durable source from which publication can resume after a partial write.
    publish(&run.join("manifest.json"), |w| {
        Ok(serde_json::to_writer(w, &plan.manifest)?)
    })?;
    let job = |kind: &str, i: usize| -> Result<()> {
        let status = Command::new("systemd-run")
            .args([
                "--scope",
                "-q",
                "-p",
                &format!(
                    "MemoryMax={}M",
                    if uses_plan_memory(kind) {
                        plan.budget.memory_mib
                    } else {
                        10240
                    }
                ),
                "-p",
                "MemorySwapMax=0",
            ])
            .arg(bin)
            .arg("worker")
            .arg(input)
            .arg(run)
            .arg(kind)
            .arg(i.to_string())
            .status()?;
        if !status.success() && kind == "certificates" {
            eyre::bail!("shared certificate worker failed ({status})");
        }
        if !status.success() && uses_plan_memory(kind) {
            eyre::bail!("{kind} batch {i} failed ({status}). For a memory limit, {} in this run directory, then run again. Verified artifacts with matching statements can be reused", memory_recovery(&plan.batches[i]));
        }
        ensure!(
            status.success(),
            "{kind} {i} failed ({status}), units {:?}",
            plan.batches.get(i).map(|b| &b.units)
        );
        Ok(())
    };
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
    for stage in ["kernel", "link"] {
        for i in 0..plan.batches.len() {
            let result = job(stage, i);
            if result.is_err()
                && stage == "kernel"
                && !plan.pieces.contains_key(&i)
                && !path(&plan, run, "certificate", i)?.exists()
            {
                eprintln!("re-recording rejected certificate for batch {i}");
                job("certificate", i)?;
                job(stage, i)?;
            } else {
                result?;
            }
        }
    }
    for (i, node) in plan.nodes.iter().enumerate() {
        if node.layer != 0 {
            job("join", i)?
        }
    }
    job("final", plan.nodes.len() - 1)
}
pub fn timed_worker(input: &Path, run: &Path, stage: &str, i: usize) -> Result<()> {
    let cg = fs::read_to_string("/proc/self/cgroup")?;
    let group = cg
        .lines()
        .find_map(|l| l.strip_prefix("0::"))
        .ok_or_eyre("missing cgroup")?;
    let dir = Path::new("/sys/fs/cgroup").join(group.trim_start_matches('/'));
    let limit = fs::read_to_string(dir.join("memory.max"))?;
    ensure!(
        limit.trim().parse::<u64>().is_ok_and(|n| n
            <= if uses_plan_memory(stage) {
                load(run).map_or(0, |p| p.budget.memory_mib.saturating_mul(1 << 20))
            } else {
                10 << 30
            })
            && fs::read_to_string(dir.join("memory.swap.max"))?.trim() == "0",
        "proof worker requires a swap-free scope within the stage budget"
    );
    let mut start = Instant::now();
    let mut report = |stage: &str, i: usize, created: bool| -> Result<()> {
        let peak = fs::read_to_string(dir.join("memory.peak"))?
            .trim()
            .parse::<u64>()?;
        println!(
            "{}",
            serde_json::json!({"stage":stage,"index":i,"created":created,"seconds":start.elapsed().as_secs_f64(),"scope_peak_bytes":peak})
        );
        start = Instant::now();
        Ok(())
    };
    if stage == "certificates" {
        let plan = load(run)?;
        ensure!(
            plan.pieces.is_empty(),
            "expected ordinary certificate batches"
        );
        let mut source = Source::new(input)?;
        report("certificate_source", 0, false)?;
        for j in 0..plan.batches.len() {
            let dest = path(&plan, run, "certificate", j)?;
            let created =
                make_certificate(&mut source, &plan, run, j, &dest).wrap_err_with(|| {
                    format!("certificate batch {j}, units {:?}", plan.batches[j].units)
                })?;
            report("certificate", j, created)?;
        }
    } else {
        report(stage, i, worker(input, run, stage, i)?)?;
    }
    Ok(())
}

#[cfg(test)]
mod cut_plan {
    use super::*;
    use crate::{plan_selected, records, Budget, Selection};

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
