//! GPU plan execution. Keep one device context for the run, but keep the
//! plan, proof checks and atomic cache writes on the host.
mod idle;
#[cfg(feature = "cuda-recursion")]
pub(crate) mod team;

use eyre::{ensure, eyre, Result, WrapErr};
use openvm_stark_backend::{
    codec::Encode, keygen::types::MultiStarkProvingKey, proof::Proof, StarkEngine,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde_json::json;
use std::{
    cell::{Cell, RefCell},
    cmp::Reverse,
    collections::{BTreeMap, BinaryHeap, VecDeque},
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    os::unix::fs::OpenOptionsExt,
    path::{Path, PathBuf},
    time::Instant,
};
use vlean_circuit::{Engine, KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, SC};
use vlean_gpu_plan::{AcceptedBatch, Batch, Plan, Shape};
use vlean_gpu_witness::{
    kernel::{
        poseidon::CompactTraces,
        witness::compact::{self, KernelInputs, Programs},
        RangeTables,
    },
    KernelTraces,
};
use vlean_join::Vk;

#[derive(Default)]
pub struct JobTimings {
    phases: RefCell<BTreeMap<&'static str, f64>>,
    // Service time before job() began. Queue wait is excluded.
    prepared_seconds: Cell<f64>,
}
impl JobTimings {
    pub fn measure<T>(&self, name: &'static str, f: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let value = f();
        *self.phases.borrow_mut().entry(name).or_default() += start.elapsed().as_secs_f64();
        value
    }
}

pub struct KernelKeys<'a> {
    pub programs: Option<&'a Programs>,
    circuit: KernelCircuit,
    pk: MultiStarkProvingKey<SC>,
    pub vk: Vk,
}
impl KernelKeys<'_> {
    pub fn new() -> Result<Self> {
        let circuit = KernelCircuit::new();
        let (pk, vk) = circuit.keygen(&Engine::new(app_params_with_100_bits_security(24)));
        let pins: serde_json::Value = serde_json::from_str(include_str!(
            "../../vlean-join/tests/join/tests/production_key_pins.json"
        ))?;
        ensure!(
            pins["K"]["pre_hash"] == json!(vlean_hash::to_u32s(&vk.pre_hash)),
            "K key differs from production pin"
        );
        Ok(Self {
            circuit,
            pk,
            vk,
            programs: None,
        })
    }
    pub fn proving_key(&self) -> &MultiStarkProvingKey<SC> {
        &self.pk
    }
}

pub struct KernelRun {
    pub(crate) root: PathBuf,
    plan: Plan,
    assigned: Vec<usize>,
    pub check_device_trace: bool,
    _lock: File,
}

pub enum Witness {
    Host(CompactTraces),
    Device {
        inputs: Box<KernelInputs>,
        reference: Option<CompactTraces>,
        shape: Shape,
    },
}

pub struct Prepared {
    traces: Witness,
    timings: JobTimings,
}

pub struct Summary {
    pub created: bool,
    pub phase_seconds: BTreeMap<&'static str, f64>,
}

fn read(vk: &Vk, path: &Path) -> Result<Proof<SC>> {
    let file = vlean_verify::wire::open_input(path)?;
    let mut bytes = vec![];
    const MAX: u64 = 64 << 20;
    file.take(MAX + 1).read_to_end(&mut bytes)?;
    ensure!(bytes.len() as u64 <= MAX, "oversized proof {path:?}");
    // Decode errors also use std::io::Error, but describe the cached bytes,
    // unlike the filesystem errors above.
    Proof::decode_from_bytes_using_vk(&vk.inner, &bytes)
        .map_err(|error| eyre!("decode proof {path:?}: {error}"))
}
fn verify(vk: &Vk, p: &Proof<SC>) -> Result<()> {
    Engine::new(vk.inner.params.clone())
        .verify(vk, p)
        .map_err(|e| eyre!("STARK: {e:?}"))
}
fn publish(path: &Path, proof: &Proof<SC>) -> Result<()> {
    let tmp = path.with_extension("partial");
    // The run lock excludes other writers. An interrupted writer may leave a temporary file.
    if tmp.try_exists()? {
        fs::remove_file(&tmp)?;
    }
    let mut f = File::create_new(&tmp)?;
    f.write_all(&proof.encode_to_vec()?)?;
    f.sync_all()?;
    fs::rename(tmp, path)?;
    File::open(path.parent().unwrap())?.sync_all()?;
    Ok(())
}

/// Preserve the rejected bytes without replacing an earlier diagnostic. The original
/// path remains in place until the replacement proof has passed verification.
fn preserve_invalid(dest: &Path) -> Result<PathBuf> {
    for n in 0.. {
        let path = dest.with_extension(format!("invalid.{n}"));
        match fs::hard_link(dest, &path) {
            Ok(()) => return Ok(path),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.into()),
        }
    }
    unreachable!()
}

fn job(
    stage: &str,
    index: usize,
    dest: &Path,
    vk: &Vk,
    check: impl Fn(&Proof<SC>) -> Result<()>,
    build: impl FnOnce(&JobTimings) -> Result<Proof<SC>>,
) -> Result<Summary> {
    let start = Instant::now();
    let t = JobTimings::default();
    let created = match dest.symlink_metadata() {
        Ok(meta) => {
            ensure!(meta.is_file(), "expected regular file at {dest:?}");
            let cached = t
                .measure("input_read", || read(vk, dest))
                .and_then(|proof| t.measure("self_verify", || check(&proof)));
            match cached {
                Ok(()) => false,
                Err(err) if err.is::<std::io::Error>() => return Err(err),
                Err(err) => {
                    let rejected = preserve_invalid(dest)?;
                    println!(
                        "{}",
                        json!({"event":"invalid_proof","stage":stage,"index":index,
                        "preserved":rejected,"reason":format!("{err:#}")})
                    );
                    true
                }
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => true,
        Err(e) => return Err(e.into()),
    };
    if created {
        let proof = build(&t)?;
        t.measure("self_verify", || check(&proof))?;
        t.measure("output_write", || publish(dest, &proof))?;
    }
    let phase_seconds = t.phases.into_inner();
    let seconds = start.elapsed().as_secs_f64() + t.prepared_seconds.get();
    println!(
        "{}",
        json!({"event":if stage == "stream_link" { "stream_link" } else { "job" },"stage":stage,"index":index,"created":created,
        "success":true,"phase_seconds":phase_seconds,"seconds":seconds})
    );
    Ok(Summary {
        created,
        phase_seconds,
    })
}

/// The shard of each key, given the key and padded cells of every batch. Keys go in order of
/// decreasing cells, then increasing key, to the shard with the fewest cells so far, then the
/// smallest index. Batches with equal keys share a proof, so their cells count once.
/// `assign_shards` in scripts/prove-cuda-shards.py must agree.
fn assign_shards<'a>(
    batches: impl IntoIterator<Item = (&'a str, u64)>,
    count: usize,
) -> BTreeMap<&'a str, usize> {
    let mut cells = BTreeMap::<_, u64>::new();
    for (key, n) in batches {
        let largest = cells.entry(key).or_default();
        *largest = n.max(*largest);
    }
    let mut order: Vec<_> = cells.into_iter().collect();
    // Stable, so equal sizes stay in key order.
    order.sort_by_key(|&(_, n)| Reverse(n));
    // A key never goes past the first empty shard, so shards beyond the number of keys stay
    // empty. Leave them out, since `count` can be any number from the command line.
    let mut loads: BinaryHeap<_> = (0..count.min(order.len()))
        .map(|shard| Reverse((0u128, shard)))
        .collect();
    order
        .into_iter()
        .map(|(key, n)| {
            let Reverse((load, shard)) = loads.pop().expect("at least one shard");
            loads.push(Reverse((load + u128::from(n), shard)));
            (key, shard)
        })
        .collect()
}

impl KernelRun {
    pub fn parse_shard(s: &str) -> Result<(usize, usize)> {
        s.split_once('/')
            .and_then(|(i, n)| Some((i.parse().ok()?, n.parse().ok()?)))
            .filter(|(i, n)| i < n)
            .ok_or_else(|| eyre!("invalid shard {s:?}, expected I/N with 0 <= I < N"))
    }
    pub fn open(root: &Path, (i, n): (usize, usize)) -> Result<Self> {
        ensure!(i < n, "invalid shard");
        Self::load(root, Self::lock(root)?, (i, n))
    }

    fn lock(root: &Path) -> Result<File> {
        let lock = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .custom_flags(libc::O_NOFOLLOW)
            .open(root.join("run.lock"))?;
        lock.try_lock().wrap_err("GPU plan already in use")?;
        Ok(lock)
    }

    fn load(root: &Path, lock: File, (i, n): (usize, usize)) -> Result<Self> {
        let plan = Plan::load(root)?;
        for dir in ["kernel", "links", "joins"] {
            let path = root.join(dir);
            match fs::create_dir(&path) {
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => ensure!(
                    path.symlink_metadata()?.is_dir(),
                    "invalid proof directory {path:?}"
                ),
                other => other?,
            }
        }
        let shards = assign_shards(
            plan.batches
                .iter()
                .map(|b| (b.key.as_str(), b.shape.padded_cells)),
            n,
        );
        let assigned = plan
            .batches
            .iter()
            .enumerate()
            .filter_map(|(j, b)| (shards[b.key.as_str()] == i).then_some(j))
            .collect();
        Ok(Self {
            root: root.to_owned(),
            plan,
            assigned,
            check_device_trace: std::env::var_os("VLEAN_CHECK_DEVICE_TRACE").is_some(),
            _lock: lock,
        })
    }
    /// Hand off each measured certificate directly to the proving thread. A
    /// rendezvous bounds the pipeline to one active witness plus the planner's
    /// current batch. CUDA never moves to the planning thread.
    pub fn stream(
        root: &Path,
        inputs: &crate::Stream,
        keys: &KernelKeys,
        check: bool,
        #[cfg(feature = "cuda-recursion")] peak: std::sync::Arc<crate::PhasePeaks>,
        mut prove: impl FnMut(
            usize,
            Witness,
            &JobTimings,
            &mut dyn FnMut() -> Result<()>,
        ) -> Result<Proof<SC>>,
    ) -> Result<Self> {
        use std::sync::atomic::{AtomicBool, Ordering};
        use vlean_gpu_plan::plan_stream_interruptible;

        // Also interrupt file waits during unwinding. The scope joins the
        // planner after dropping the consumer and this guard.
        struct Stop<'a>(&'a AtomicBool);
        impl Drop for Stop<'_> {
            fn drop(&mut self) {
                self.0.store(true, Ordering::Relaxed);
            }
        }
        let cancel = &AtomicBool::new(false);
        std::thread::scope(|scope| {
            let (send, recv) = std::sync::mpsc::sync_channel(0);
            let planning = std::thread::Builder::new()
                .stack_size(vlean_gpu_plan::STACK)
                .spawn_scoped(scope, move || {
                    plan_stream_interruptible(
                        &inputs.registry,
                        &inputs.export,
                        root,
                        inputs.budget,
                        inputs.certificates,
                        |batch| {
                            // Acquire before the first send. Even a single-batch
                            // plan must never become sealed without our lock.
                            let guard = (batch.index == 0).then(|| Self::lock(root)).transpose()?;
                            // If both reservations do not fit, keep the same cut
                            // and wait until the worker has released its witness.
                            let worker_mib = batch.batch.shape.host_mib();
                            let overlap = worker_mib.saturating_add(batch.planning_mib)
                                <= inputs.budget.host_mib;
                            let (release, wait) = std::sync::mpsc::channel::<()>();
                            println!("{}",json!({"event":"stream_admission","index":batch.index,"overlap":overlap,
                                "worker_mib":batch.batch.shape.host_mib(),"planner_mib":batch.planning_mib}));
                            send.send((batch, guard, (!overlap).then_some(release)))
                                .map_err(|_| eyre!("CUDA consumer stopped"))?;
                            if !overlap {
                                wait.recv().map_err(|_| eyre!("CUDA consumer failed"))?;
                            }
                            Ok(())
                        },
                        cancel,
                    )
                })?;
            let stop = Stop(cancel);
            let mut lock = None;
            let mut done = Vec::new();
            let mut reused = 0usize;
            // Time the consumer directly. Planner phases overlap each other and
            // proving, so summing them cannot tell us how often the device waits.
            let mut first_batch = 0.0;
            let mut between_batches = 0.0;
            let mut longest_gap = 0.0_f64;
            let mut waiting = Instant::now();
            let mut idle = idle::Idle::default();
            #[cfg(feature = "cuda-recursion")]
            let mut early = None;
            let result = (|| -> Result<()> {
                // Drop the receiver on every error before joining a blocked sender.
                let recv = recv;
                loop {
                    let busy = idle.busy;
                    let available = if inputs.stream_links { done.len() } else { 0 };
                    let next = idle.receive(&recv, available, |index| -> Result<()> {
                        #[cfg(feature = "cuda-recursion")]
                        {
                            if early.is_none() {
                                fs::create_dir(root.join("links"))?;
                                let key = vlean_link::LinkKey::new(std::sync::Arc::new(
                                    keys.pk.get_vk(),
                                ))?;
                                let vk = key.proving_key().get_vk();
                                early =
                                    Some((key, vk, crate::recursion::Recursion::new(peak.clone())));
                            }
                            let (link, vk, prover) = early.as_mut().unwrap();
                            prove_link(root, index, &done[index], link, vk, prover, "stream_link")
                        }
                        #[cfg(not(feature = "cuda-recursion"))]
                        unreachable!("streaming needs cuda-recursion (link {index})")
                    })?;
                    waiting += idle.busy - busy;
                    let Some((accepted, guard, mut release)) = next else {
                        break;
                    };
                    let gap = waiting.elapsed().as_secs_f64();
                    if done.is_empty() {
                        first_batch = gap;
                    } else {
                        between_batches += gap;
                        longest_gap = longest_gap.max(gap);
                    }
                    if lock.is_none() {
                        lock = Some(guard.ok_or_else(|| eyre!("missing GPU run lock"))?);
                        fs::create_dir(root.join("kernel"))?;
                    }
                    let index = accepted.index;
                    let batch = accepted.batch.clone();
                    ensure!(
                        index == done.len()
                            && accepted.kernel_key == vlean_hash::to_u32s(&keys.vk.pre_hash),
                        "streamed K index or key mismatch"
                    );
                    ensure!(
                        accepted.budget == inputs.budget
                            && batch.shape.host_mib() <= inputs.budget.host_mib,
                        "streamed K exceeds host budget"
                    );
                    if let Some(previous) = &inputs.previous {
                        crate::reuse::import(previous, &Plan::kernel_proof(root, &batch))?;
                    }
                    // Once the last host inputs are consumed the planner can use
                    // that memory while the device proves. A cache hit skips the
                    // upload, so release after dropping the unused inputs instead.
                    //
                    // An unused certificate is dropped on its own thread, since that
                    // can take longer than the upload. Its memory is part of this
                    // batch's reservation, so join before releasing the planner.
                    let disposal = Cell::new(None::<std::thread::ScopedJoinHandle<f64>>);
                    let settle = || -> Result<()> {
                        let Some(task) = disposal.take() else {
                            return Ok(());
                        };
                        let start = Instant::now();
                        let seconds = task
                            .join()
                            .map_err(|_| eyre!("certificate release {index} panicked"))?;
                        println!(
                            "{}",
                            json!({"event":"certificate_release","index":index,"seconds":seconds,
                                "wait_seconds":start.elapsed().as_secs_f64()})
                        );
                        Ok(())
                    };
                    let dispose = |certificate: Box<dyn Send>| -> Result<()> {
                        if check {
                            drop(certificate);
                            return Ok(());
                        }
                        let task = std::thread::Builder::new()
                            .stack_size(vlean_gpu_plan::STACK)
                            .spawn_scoped(scope, move || {
                                let start = Instant::now();
                                drop(certificate);
                                start.elapsed().as_secs_f64()
                            })?;
                        disposal.set(Some(task));
                        Ok(())
                    };
                    let mut uploaded = || -> Result<()> {
                        if let Some(send) = release.take() {
                            settle()?;
                            send.send(()).map_err(|_| eyre!("GPU planner stopped"))?;
                        }
                        Ok(())
                    };
                    let proved = Self::prove_batch(
                        root,
                        index,
                        &batch,
                        keys,
                        None,
                        || {
                            let streamed = Some(accepted);
                            Self::prepare_batch(root, index, &batch, keys, check, streamed, dispose)
                        },
                        |traces, t| prove(index, traces, t, &mut uploaded),
                    );
                    // Join even if proving failed, and report the proving error first.
                    let settled = settle();
                    let summary = proved?;
                    settled?;
                    reused += usize::from(!summary.created);
                    done.push(batch);
                    uploaded()?;
                    waiting = Instant::now();
                }
                Ok(())
            })();
            // Closing the receiver unblocks a pending send. The planner
            // could instead be waiting for an unfinished DAG partition.
            if let Err(error) = &result {
                eprintln!(
                    "{}",
                    json!({"event":"stream_consumer_failed", "error":format!("{error:#}")})
                );
                drop(stop);
            }
            let plan = planning
                .join()
                .map_err(|_| eyre!("planning thread panicked"))?;
            result?;
            let plan = plan?;
            println!(
                "{}",
                json!({"event":"stream_proofs","proved":done.len()-reused,"reused":reused,
                    "early_links":idle.completed,"early_link_seconds":idle.busy.as_secs_f64(),
                    "first_batch_seconds":first_batch, "between_batches_seconds":between_batches,
                    "longest_gap_seconds":longest_gap, "seal_wait_seconds":waiting.elapsed().as_secs_f64()})
            );
            ensure!(done == plan.batches, "incomplete streamed plan");
            let run = Self::load(root, lock.ok_or_else(|| eyre!("empty stream"))?, (0, 1))?;
            ensure!(
                run.plan.batches == done
                    && run.plan.budget == inputs.budget
                    && run.plan.kernel_key == plan.kernel_key,
                "sealed GPU batches changed"
            );
            Ok(run)
        })
    }

    pub fn batches(&self) -> usize {
        self.plan.batches.len()
    }
    pub fn assigned(&self) -> &[usize] {
        &self.assigned
    }

    fn prepare(&self, index: usize, keys: &KernelKeys) -> Result<Prepared> {
        Self::prepare_batch(
            &self.root,
            index,
            &self.plan.batches[index],
            keys,
            self.check_device_trace,
            None,
            |certificate| {
                drop(certificate);
                Ok(())
            },
        )
    }

    /// `dispose` receives the certificate of a streamed batch once its measured
    /// rows make it redundant.
    fn prepare_batch(
        root: &Path,
        index: usize,
        b: &Batch,
        keys: &KernelKeys,
        check: bool,
        streamed: Option<AcceptedBatch>,
        dispose: impl FnOnce(Box<dyn Send>) -> Result<()>,
    ) -> Result<Prepared> {
        let vk = &keys.vk;
        let t = JobTimings::default();
        let (cert, measured) = match streamed {
            Some(batch) => (batch.certificate, Some(batch.measured)),
            None => (Some(t.measure("input_read", || b.certificate(root))?), None),
        };
        let reference = (check && keys.programs.is_some())
            .then(|| {
                t.measure("reference", || {
                    keys.circuit.compact_traces_owned(
                        cert.as_ref()
                            .ok_or_else(|| eyre!("missing differential certificate"))?
                            .clone(),
                        vk,
                    )
                })
            })
            .transpose()?;
        // Keep both disk reads and the optional differential witness out of
        // the first phase of the trace breakdown.
        let mut details = BTreeMap::new();
        let mut start = Instant::now();
        let mut mark = |phase| {
            let now = Instant::now();
            details.insert(phase, now.duration_since(start).as_secs_f64());
            start = now;
        };
        let traces = if let Some(programs) = keys.programs {
            let inputs = t.measure("trace", || match measured {
                Some(rows) => {
                    if let Some(cert) = cert {
                        dispose(Box::new(cert))?;
                        mark("release_certificate");
                    }
                    Ok(rows)
                }
                None => compact::build(
                    &keys.circuit,
                    programs,
                    cert.ok_or_else(|| eyre!("missing certificate"))?,
                    vk,
                    mark,
                ),
            })?;
            Witness::Device {
                inputs: Box::new(inputs),
                reference,
                shape: b.shape,
            }
        } else {
            let ranges = if check {
                RangeTables::Host
            } else {
                RangeTables::Device
            };
            let traces = t.measure("trace", || {
                if let Some(rows) = measured {
                    drop(rows);
                    mark("release_packed");
                }
                keys.circuit.compact_traces_profiled(
                    cert.ok_or_else(|| eyre!("missing certificate for host witness"))?,
                    vk,
                    ranges,
                    mark,
                )
            })?;
            ensure!(
                Shape::from_dimensions(vk, traces.dimensions()) == b.shape,
                "trace shape differs from GPU plan"
            );
            Witness::Host(traces)
        };
        println!(
            "{}",
            json!({"event":"kernel_witness","index":index,"phase_seconds":details})
        );
        Ok(Prepared { traces, timings: t })
    }

    /// The CUDA context stays on the calling thread. Only missing witnesses can
    /// be prepared ahead of it. Charge every queued job through the end of proof
    /// generation, including jobs that may need to repair a damaged cache.
    pub fn schedule(
        &self,
        keys: &KernelKeys,
        jobs: usize,
        mut consume: impl FnMut(usize, Option<Prepared>) -> Result<()>,
    ) -> Result<()> {
        ensure!(jobs > 0, "expected at least one preparation job");
        ensure!(
            self.plan.kernel_key == vlean_hash::to_u32s(&keys.vk.pre_hash),
            "K key differs from planned key"
        );
        let budget = self.plan.budget.host_mib;
        let mut next = self.assigned.iter().copied().peekable();
        std::thread::scope(|scope| {
            let mut queue = VecDeque::new();
            let mut free = budget;
            loop {
                while queue.len() < jobs {
                    let Some(&index) = next.peek() else { break };
                    let batch = &self.plan.batches[index];
                    let cost = batch.shape.host_mib();
                    ensure!(
                        cost <= budget,
                        "K batch {index} exceeds the plan's host budget"
                    );
                    if cost > free {
                        break;
                    }
                    next.next();
                    free -= cost;
                    let task = if jobs == 1 || Plan::kernel_proof(&self.root, batch).try_exists()? {
                        None
                    } else {
                        Some(
                            std::thread::Builder::new()
                                .stack_size(vlean_gpu_plan::STACK)
                                .spawn_scoped(scope, move || self.prepare(index, keys))?,
                        )
                    };
                    queue.push_back((index, cost, task));
                }
                let Some((index, cost, task)) = queue.pop_front() else {
                    return Ok(());
                };
                let prepared = task
                    .map(|task| {
                        task.join()
                            .map_err(|_| eyre!("K witness {index} panicked"))?
                    })
                    .transpose()
                    .wrap_err_with(|| format!("prepare K batch {index}"))?;
                consume(index, prepared)?;
                free += cost;
            }
        })
    }

    pub fn prove(
        &self,
        index: usize,
        keys: &KernelKeys,
        prepared: Option<Prepared>,
        prove: impl FnOnce(Witness, &JobTimings) -> Result<Proof<SC>>,
    ) -> Result<Summary> {
        ensure!(self.assigned.binary_search(&index).is_ok(), "wrong shard");
        Self::prove_batch(
            &self.root,
            index,
            &self.plan.batches[index],
            keys,
            prepared,
            || self.prepare(index, keys),
            prove,
        )
    }

    fn prove_batch(
        root: &Path,
        index: usize,
        b: &Batch,
        keys: &KernelKeys,
        prepared: Option<Prepared>,
        prepare: impl FnOnce() -> Result<Prepared>,
        prove: impl FnOnce(Witness, &JobTimings) -> Result<Proof<SC>>,
    ) -> Result<Summary> {
        let dest = Plan::kernel_proof(root, b);
        let vk = &keys.vk;
        job(
            "kernel",
            index,
            &dest,
            vk,
            |p| {
                for (air, root) in [(IMPORTS_AIR, b.import_root), (EXPORTS_AIR, b.export_root)] {
                    ensure!(
                        p.public_values
                            .get(air)
                            .is_some_and(|v| v.as_slice() == vlean_hash::from_u32s(root)),
                        "K public commitments"
                    );
                }
                verify(vk, p)
            },
            |t| {
                let ready = match prepared {
                    Some(ready) => {
                        t.prepared_seconds
                            .set(ready.timings.phases.borrow().values().sum());
                        ready
                    }
                    None => prepare()?,
                };
                for (phase, seconds) in ready.timings.phases.into_inner() {
                    *t.phases.borrow_mut().entry(phase).or_default() += seconds;
                }
                let traces = ready.traces;
                prove(traces, t)
            },
        )
        .wrap_err_with(|| {
            let hint = if root.join("no-replay.txt").is_file() {
                ". For certificate diagnostics retry in a fresh directory with VLEAN_GPU_FAST_PLAN=0 VLEAN_GPU_DIRECT=0 VLEAN_GPU_PLAN_JOBS=1"
            } else {
                ""
            };
            format!("K batch {index}, units {}..{}{hint}", b.units.start, b.units.end)
        })
    }
}

// Before sealing and after sealing use exactly the same proof checks.
// A speculative link is just a cache entry, verified again under the sealed plan.
#[cfg(feature = "cuda-recursion")]
fn prove_link(
    dir: &Path,
    index: usize,
    b: &Batch,
    link: &vlean_link::LinkKey,
    vk: &Vk,
    prover: &mut crate::recursion::Recursion,
    stage: &str,
) -> Result<()> {
    use p3_field::PrimeCharacteristicRing;
    let dest = Plan::link_proof(dir, index);
    let before = vlean_hash::from_u32s(b.before);
    let after = vlean_hash::from_u32s(b.after);
    let pin = link.kernel_pin();
    let mut meta = [vlean_hash::F::ZERO; 66];
    meta[1..9].copy_from_slice(&pin.cached_commit);
    meta[9..17].copy_from_slice(&pin.vk_pre_hash);
    let roots = [before, after].concat();
    job(
        stage,
        index,
        &dest,
        vk,
        |p| {
            ensure!(
                p.public_values.first().is_some_and(|v| v == &meta)
                    && p.public_values.get(1) == Some(&roots),
                "link statement"
            );
            ensure!(
                p.trace_vdata
                    .get(3)
                    .and_then(Option::as_ref)
                    .is_some_and(|t| t.cached_commitments.as_slice() == [pin.cached_commit]),
                "link cache"
            );
            verify(vk, p)
        },
        |t| {
            let child = t.measure("input_read", || {
                read(link.kernel(), &Plan::kernel_proof(dir, b))
            })?;
            t.measure("native_check", || verify(link.kernel(), &child))?;
            b.with_boundary(dir, |boundary| {
                prover.link(index, link, &child, boundary, t)
            })
        },
    )
    .wrap_err_with(|| format!("link {index}"))?;
    Ok(())
}

#[cfg(feature = "cuda-recursion")]
impl KernelRun {
    pub fn prove_recursion(&self, prover: &mut crate::recursion::Recursion) -> Result<()> {
        use std::sync::Arc;
        use vlean_gpu_witness::Mode;
        use vlean_link::LinkKey;

        ensure!(
            self.assigned.len() == self.batches(),
            "recursion requires the complete plan"
        );
        let start = Instant::now();
        let (link, joins) = rayon::join(
            || {
                let (_, vk) = KernelCircuit::new()
                    .keygen(&Engine::new(app_params_with_100_bits_security(24)));
                LinkKey::new(Arc::new(vk))
            },
            vlean_join::generate_keys,
        );
        let (link, (first, recursive)) = (link?, joins?);
        let verifying = vlean_join::VerifyingKeys::derive(&first, &recursive)?;
        println!(
            "{}",
            json!({"event":"recursive_keys","seconds":start.elapsed().as_secs_f64()})
        );
        let link_vk = link.proving_key().get_vk();
        let first_vk = first.proving_key().get_vk();
        let recursive_vk = recursive.proving_key().get_vk();
        let keys = [&link_vk, &first_vk, &recursive_vk];
        let plan = &self.plan;
        let dir = &self.root;
        for (i, node) in plan.nodes.iter().enumerate() {
            let vk = keys[node.layer as usize];
            if let Some(index) = node.batch {
                prove_link(dir, index, &plan.batches[index], &link, vk, prover, "link")?;
            } else {
                let dest = plan.node_proof(dir, i);
                let before = vlean_hash::from_u32s(node.before);
                let after = vlean_hash::from_u32s(node.after);
                let key = if node.layer == 1 { &first } else { &recursive };
                job(
                    "join",
                    i,
                    &dest,
                    vk,
                    |p| vlean_join::verify_claimed_roots(&verifying, p, before, after),
                    |t| {
                        let children = t.measure("input_read", || {
                            node.children
                                .iter()
                                .map(|&j| {
                                    let child_vk = keys[plan.nodes[j].layer as usize];
                                    read(child_vk, &plan.node_proof(dir, j))
                                })
                                .collect::<Result<Vec<_>>>()
                        })?;
                        prover.join(i, key, &children, Mode::Replace(&[]), t)
                    },
                )
                .wrap_err_with(|| format!("join {i}"))?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    // The same cases are in scripts/test-prove-cuda-shards.py.
    #[test]
    fn shard_assignment() {
        type Case = (&'static [(&'static str, u64)], usize, &'static [usize]);
        let cases: [Case; 7] = [
            (&[("a", 5), ("b", 9), ("c", 4), ("d", 3)], 2, &[1, 0, 1, 0]),
            (&[("d", 7), ("b", 7), ("c", 7), ("a", 7)], 2, &[1, 1, 0, 0]),
            (&[("a", 6), ("b", 5), ("a", 6), ("c", 4)], 2, &[0, 1, 0, 1]),
            (&[("a", 1), ("b", 5), ("a", 6)], 2, &[0, 1, 0]),
            (&[("b", 0), ("a", 0), ("c", 1)], 3, &[1, 1, 0]),
            (
                &[("a", u64::MAX), ("b", u64::MAX), ("c", u64::MAX), ("d", 1)],
                2,
                &[0, 1, 0, 1],
            ),
            (&[("a", 1), ("b", 2)], usize::MAX, &[1, 0]),
        ];
        for (batches, count, expected) in cases {
            let shards = assign_shards(batches.iter().copied(), count);
            let found: Vec<_> = batches.iter().map(|(key, _)| shards[key]).collect();
            assert_eq!(found, expected, "{batches:?} on {count}");
        }
    }

    #[test]
    fn shard_assignment_digest() {
        let batches: Vec<_> = (0..1000)
            .map(|i| {
                let hash = Sha256::digest(format!("batch {}", i % 900));
                let key: String = hash.iter().map(|byte| format!("{byte:02x}")).collect();
                (key, u64::from(hash[0]) << (hash[1] % 24))
            })
            .collect();
        let mut all = Sha256::new();
        for count in [1, 2, 3, 8, 64, 899, 900, 901, usize::MAX] {
            let shards = assign_shards(batches.iter().map(|(key, n)| (key.as_str(), *n)), count);
            for (key, _) in &batches {
                assert!(shards[key.as_str()] < count);
                all.update(format!("{}\n", shards[key.as_str()]));
            }
        }
        let digest: String = all.finalize().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            digest,
            "ed4cf6de08093cda081fe47811aec9a4d0bee2b189d2b2509a3606d66296eb02"
        );
    }
}
