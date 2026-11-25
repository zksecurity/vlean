//! Bounded proof workers. Only a job that passes native validation reaches its artifact path.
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
    fs::create_dir_all(dest.parent().unwrap())?;
    let tmp = dest.with_extension(format!("partial-{}", std::process::id()));
    let mut w = BufWriter::new(File::create(&tmp)?);
    f(&mut w)?;
    w.flush()?;
    drop(w);
    fs::rename(tmp, dest)?;
    Ok(())
}
fn read_cert(path: &Path) -> Result<Certificate> {
    Ok(Certificate::read(
        BufReader::new(File::open(path)?),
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
    if dest.exists() && read_cert(dest).and_then(|c| check_cert(p, i, &c)).is_ok() {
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
    publish(dest, |w| Ok(cert.write(w, Format::Bincode)?))?;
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
        "certificate" => make_certificate(&mut Source::new(input)?, p, run, i, &dest),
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
                    stark(&vk, x)
                },
                || {
                    let cert = read_cert(&path(&plan, run, "certificate", i)?)?;
                    check_cert(&plan, i, &cert)?;
                    let budget = plan.budget;
                    let recovery = memory_recovery(&plan.batches[i]);
                    // A large split plan embeds all other piece stores. Once
                    // this statement is checked, K only needs its own traces.
                    drop(plan);
                    let start = Instant::now();
                    let ts = k.traces_owned(cert, &vk)?;
                    if std::env::var_os("VLEAN_TRACE_TIMINGS").is_some() {
                        println!(
                            "{}",
                            serde_json::json!({"stage":"kernel_trace","index":i,
                            "trace_seconds":start.elapsed().as_secs_f64()})
                        );
                    }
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
                    vlean_spike::kernel::circuit::prove_owned(&e, &pk, ts)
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
                            0 => first.child_vk(0)?,
                            1 => recursive.child_vk(1)?,
                            _ => recursive.child_vk(2)?,
                        };
                        proof(k, &path(p, run, stage, node.batch.unwrap_or(j))?)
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
fn lock_run(run: &Path) -> Result<File> {
    fs::create_dir_all(run)?;
    let lock = File::create(run.join("run.lock"))?;
    lock.try_lock().wrap_err("run already active")?;
    Ok(lock)
}
pub fn save_plan(run: &Path, plan: &Plan) -> Result<()> {
    let _lock = lock_run(run)?;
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
// A failed shared worker may already have published a prefix. The ordinary
// worker validates those files and only records missing or invalid batches.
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
        let mut pairs = items.chunks_exact(2);
        for pair in &mut pairs {
            std::thread::scope(|scope| {
                let left = scope.spawn(|| job(pair[0], Some(threads / 2)));
                let right = job(pair[1], Some(threads - threads / 2));
                let left = left
                    .join()
                    .unwrap_or_else(|_| Err(eyre!("proof worker launcher panicked")));
                match (left, right) {
                    (Err(left), Err(right)) => {
                        Err(eyre!("both workers failed: {left:#}; {right:#}"))
                    }
                    (left, right) => left.and(right),
                }
            })?;
        }
        for &i in pairs.remainder() {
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

pub fn execute(bin: &Path, input: &Path, run: &Path) -> Result<()> {
    let _lock = lock_run(run)?;
    let plan = load(run)?;
    validate_plan(&plan)?;
    // A plan is the durable source from which publication can resume after a partial write.
    publish(&run.join("manifest.json"), |w| {
        Ok(serde_json::to_writer(w, &plan.manifest)?)
    })?;
    let slice = worker_slice()?;
    let machine = slice.as_ref().map(|(_, mib)| *mib);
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
        let mut scope = Command::new("systemd-run");
        if request_huge_pages(
            kind,
            plan.batches.get(i).map(|b| b.estimate_mib),
            std::env::var_os("GLIBC_TUNABLES").as_deref(),
        ) {
            scope.env("GLIBC_TUNABLES", "glibc.malloc.hugetlb=1");
        }
        if let Some((name, _)) = &slice {
            scope.arg(format!("--slice={name}"));
            // The worker inherits the locked file description on stdin. An
            // interrupted launcher cannot leave workers racing a resumed run.
            scope.stdin(std::process::Stdio::from(_lock.try_clone()?));
        }
        if let Some(threads) = threads {
            scope.env("RAYON_NUM_THREADS", threads.to_string());
        }
        let limit = scope_mib(kind);
        ensure!(
            machine.is_none_or(|m| limit <= m),
            "{kind} worker needs a {limit} MiB scope, exceeding the configured machine budget"
        );
        let status = scope
            .args([
                "--scope",
                "-q",
                "-p",
                &format!("MemoryMax={limit}M"),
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
        if status.success() {
            return Ok(());
        }
        if kind == "certificates" {
            eyre::bail!("shared certificate job failed ({status})");
        }
        if uses_plan_memory(kind) {
            eyre::bail!("{kind} batch {i} failed ({status}). For a memory limit, {} in this run directory, then run again. Verified artifacts with matching statements can be reused", memory_recovery(&plan.batches[i]));
        }
        eyre::bail!(
            "{kind} {i} failed ({status}), units {:?}",
            plan.batches.get(i).map(|b| &b.units)
        )
    };
    let job = |kind: &str, i| launch(kind, i, None);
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
    let batches: Vec<_> = (0..plan.batches.len()).collect();
    for stage in ["kernel", "link"] {
        paired_jobs(&batches, pair_threads(stage), |i, threads| {
            launch(stage, i, threads)
        })?;
    }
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
