//! Sequential proof jobs. Only a job that passes native validation reaches its artifact path.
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
    sync::Arc,
    time::Instant,
};
use vlean_cert::{Certificate, Format};
use vlean_hash as h;
use vlean_join::{prehashed::Assumption, Before, Mode, Vk};
use vlean_spike::{Engine, F, SC};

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
    let chain = h::import_fold(&cores)?;
    let xs = b
        .export_payloads
        .iter()
        .map(|payload| {
            let [a, i, x] = *payload;
            Ok::<_, eyre::Report>(h::core(&digest(a)?, &digest(i)?, &digest(x)?))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok((chain, h::export_tree(&xs)))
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
            let key = h::to_u32s(&h::compress(&a, &b))
                .map(|x| format!("{x:08x}"))
                .concat();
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
    fs::create_dir_all(dest.parent().unwrap())
        .wrap_err_with(|| format!("create parent of {dest:?}"))?;
    // Keep retries independent of abandoned temporary files.
    let mut seq = 0;
    let (tmp, file) = loop {
        let tmp = dest.with_extension(format!("partial-{}-{seq}", std::process::id()));
        match File::create_new(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => seq += 1,
            Err(e) => return Err(e).wrap_err_with(|| format!("stage {dest:?}")),
        }
    };
    let mut w = BufWriter::new(file);
    f(&mut w).wrap_err_with(|| format!("write {dest:?}"))?;
    w.flush().wrap_err_with(|| format!("flush {tmp:?}"))?;
    w.get_ref()
        .sync_all()
        .wrap_err_with(|| format!("sync {tmp:?}"))?;
    drop(w);
    fs::rename(&tmp, dest).wrap_err_with(|| format!("publish {dest:?}"))
}
fn read_cert(path: &Path) -> Result<Certificate> {
    Ok(Certificate::read(
        BufReader::new(vlean_verify::wire::open_input(path)?),
        Format::Bincode,
        1 << 30,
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
    let traces = k.traces(&cert, vk).wrap_err(KernelFailure(batch))?;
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

fn worker(input: &Path, run: &Path, stage: &str, i: usize) -> Result<bool> {
    if stage == "aggregate" {
        return crate::publication::aggregate_worker(run);
    }
    let plan = load(run)?;
    let p = &plan;
    if stage == "piece-certificates" {
        // The importer metadata and the plan are identical across spooled
        // pieces. Validate every occurrence sequence and statement in one
        // bounded process, dropping each witness before reading the next.
        let mut src = Source::new(input)?;
        src.use_initial(&p.manifest)?;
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
            src.use_initial(&p.manifest)?;
            let batch = &p.batches[i];
            check_source(&src, p, i)?;
            if dest.exists() && read_cert(&dest).and_then(|c| check_cert(p, i, &c)).is_ok() {
                return Ok(false);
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
            publish(&dest, |w| Ok(cert.write(w, Format::Bincode)?))?;
            Ok(true)
        }
        "kernel" => {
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
                    stark(&vk, x).wrap_err(KernelFailure(i))
                },
                || {
                    let cert = read_cert(&path(&plan, run, "certificate", i)?)?;
                    check_cert(&plan, i, &cert)?;
                    let budget = plan.budget;

                    // A large split plan embeds all other piece stores. Once
                    // this statement is checked, K only needs its own traces.
                    drop(plan);
                    let ts = kernel_traces(&k, &vk, cert, budget, i)?;
                    vlean_spike::kernel::circuit::prove(&e, &pk, &ts).wrap_err(KernelFailure(i))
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
pub fn execute(bin: &Path, input: &Path, run: &Path) -> Result<()> {
    let _lock = lock_run(run)?;
    execute_locked(bin, input, run, false)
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

pub(crate) fn scoped(
    bin: &Path,
    input: &Path,
    run: &Path,
    kind: &str,
    i: usize,
    mib: u64,
    diagnostics: bool,
) -> Result<()> {
    let mut cmd = Command::new("systemd-run");
    cmd.env("VLEAN_WORKER_PARENT", std::process::id().to_string())
        .args([
            "--scope",
            "-q",
            "-p",
            &format!("MemoryMax={mib}M"),
            "-p",
            "MemorySwapMax=0",
        ])
        .arg(bin)
        .arg("worker")
        .arg(input)
        .arg(run)
        .arg(kind)
        .arg(i.to_string())
        .stdout(if diagnostics {
            std::process::Stdio::from(std::io::stderr())
        } else {
            std::process::Stdio::inherit()
        });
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
            relay_diagnostics(stderr, std::io::stderr().lock())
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
        return Err(eyre!("{kind} worker {i}: {status} {diagnostic}")).wrap_err(KernelFailure(i));
    }
    ensure!(status.success(), "{kind} worker {i} failed ({status})");
    Ok(())
}

pub(crate) fn execute_locked(
    bin: &Path,
    input: &Path,
    run: &Path,
    diagnostics: bool,
) -> Result<()> {
    let plan = load(run)?;
    validate_plan(&plan)?;
    let job = |kind: &str, i: usize| {
        scoped(
            bin,
            input,
            run,
            kind,
            i,
            if matches!(kind, "kernel" | "certificate" | "piece-certificates") {
                plan.budget.memory_mib
            } else {
                10240
            },
            diagnostics,
        )
    };
    let spooled = |i| plan.pieces.get(&i).is_some_and(|p| p.certificate.is_none());
    if let Some(first) = (0..plan.batches.len()).find(|&i| spooled(i)) {
        job("piece-certificates", first)?;
    }
    for i in (0..plan.batches.len()).filter(|&i| !spooled(i)) {
        job("certificate", i)?;
    }
    for stage in ["kernel", "link"] {
        for i in 0..plan.batches.len() {
            job(stage, i)?
        }
    }
    for (i, node) in plan.nodes.iter().enumerate() {
        if node.layer != 0 {
            job("join", i)?
        }
    }
    job("final", plan.nodes.len() - 1)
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
    let dir = scope_directory()?;
    let budget = if matches!(stage, "kernel" | "certificate" | "piece-certificates") {
        load(run)?.budget.memory_mib
    } else {
        10240
    };
    check_scope(&dir, budget)?;
    let start = Instant::now();
    let created = worker(input, run, stage, i)?;
    let peak = fs::read_to_string(dir.join("memory.peak"))?
        .trim()
        .parse::<u64>()?;
    println!(
        "{}",
        serde_json::json!({"stage":stage,"index":i,"created":created,"seconds":start.elapsed().as_secs_f64(),"scope_peak_bytes":peak})
    );
    Ok(())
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
