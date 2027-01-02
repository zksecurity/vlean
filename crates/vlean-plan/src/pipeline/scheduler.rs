//! One owner for dependency state, worker lifetimes and machine reservations.
use super::{
    certificates, check_worker_status, prune_certificates, stop_worker_units, Id, KernelFailure,
    ScopedChild, Scopes, StoredPlan, CERTIFICATE_FAILURE_EXIT, SCOPE_OOM_EXIT,
};
use crate::{timing::RunTimings, Budget};
use eyre::{ensure, eyre, Result, WrapErr};
use serde::Deserialize;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader, Read, Write},
    path::PathBuf,
    process::{ExitStatus, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

type Key = (&'static str, usize);
const RECURSION_CAP: u64 = 10_240;
const CPU_SCALE: usize = 1000;

#[derive(Clone, Copy, Default)]
struct Resources {
    mib: u64,
    threads: usize,
    cpu: usize,
    jobs: usize,
}

impl Resources {
    fn add(self, other: Self) -> Self {
        Self {
            mib: self.mib + other.mib,
            threads: self.threads + other.threads,
            cpu: self.cpu + other.cpu,
            jobs: self.jobs + other.jobs,
        }
    }

    fn remaining(self, used: Self) -> Self {
        Self {
            mib: self.mib.saturating_sub(used.mib),
            threads: self.threads.saturating_sub(used.threads),
            cpu: self.cpu.saturating_sub(used.cpu),
            jobs: self.jobs.saturating_sub(used.jobs),
        }
    }

    fn blocked_by(self, need: Self) -> Option<&'static str> {
        if need.mib > self.mib {
            Some("memory")
        } else if need.jobs > self.jobs {
            Some("job_limit")
        } else if need.threads > self.threads {
            Some("threads")
        } else if need.cpu > self.cpu {
            Some("cpu")
        } else {
            None
        }
    }
}

#[derive(Deserialize)]
struct Usage {
    user_seconds: f64,
    system_seconds: f64,
}

type StreamReport = (String, Option<JobReport>);

#[derive(Deserialize)]
struct JobReport {
    seconds: f64,
    #[serde(flatten)]
    usage: Usage,
    child_usage: Usage,
}

#[derive(Deserialize)]
struct ScopeUsage {
    seconds: f64,
    core_seconds: f64,
}

enum Event {
    KernelProving(String),
    WorkerScope(String, PathBuf),
    Wake,
}

fn relay(
    reader: impl Read,
    send: &mpsc::Sender<Event>,
    stream: bool,
    kind: &'static str,
    unit: &str,
) -> Result<StreamReport> {
    let mut tail = Vec::new();
    let mut report: Option<JobReport> = None;
    for line in BufReader::new(reader).split(b'\n') {
        let line = line?;
        {
            let mut err = std::io::stderr().lock();
            err.write_all(&line)?;
            err.write_all(b"\n")?;
        }
        if stream && line.starts_with(b"{") {
            if let Ok(json) = serde_json::from_slice::<serde_json::Value>(&line) {
                match json["event"].as_str() {
                    Some("job") => report = Some(serde_json::from_value(json)?),
                    Some("scope_usage") => {
                        let scope: ScopeUsage = serde_json::from_value(json)?;
                        if let Some(report) = &mut report {
                            report.usage.user_seconds = scope.core_seconds;
                            report.usage.system_seconds = 0.0;
                            report.child_usage = Usage {
                                user_seconds: 0.0,
                                system_seconds: 0.0,
                            };
                            report.seconds = scope.seconds;
                        } else {
                            report = Some(JobReport {
                                seconds: scope.seconds,
                                usage: Usage {
                                    user_seconds: scope.core_seconds,
                                    system_seconds: 0.0,
                                },
                                child_usage: Usage {
                                    user_seconds: 0.0,
                                    system_seconds: 0.0,
                                },
                            });
                        }
                    }
                    Some("kernel_proving") if kind == "kernel" => {
                        let _ = send.send(Event::KernelProving(unit.to_owned()));
                    }
                    Some("worker_scope") => {
                        let directory = serde_json::from_value(json["directory"].clone())?;
                        let _ = send.send(Event::WorkerScope(unit.to_owned(), directory));
                    }
                    _ => {}
                }
            }
        }
        let suffix = &line[line.len().saturating_sub(4095)..];
        tail.drain(..(tail.len() + suffix.len() + 1).saturating_sub(4096));
        tail.extend_from_slice(suffix);
        tail.push(b'\n');
    }
    let _ = send.send(Event::Wake);
    Ok((
        String::from_utf8_lossy(&tail).trim_end().to_string(),
        report,
    ))
}

#[derive(Debug)]
struct Work {
    key: Key,
    ids: Vec<Id>,
    depends: Vec<Key>,
    mib: u64,
    full_mib: u64,
    batch_mib: Option<u64>,
    singleton_rows: u64,
    retry: bool,
    repair: Option<Id>,
    ready_since: Option<Instant>,
    no_staging: bool,
}

impl Work {
    fn new(key: Key, mib: u64, full_mib: u64, ids: Vec<Id>, depends: Vec<Key>) -> Self {
        Self {
            key,
            ids,
            depends,
            mib: mib.min(full_mib),
            full_mib,
            batch_mib: None,
            singleton_rows: 0,
            retry: false,
            repair: None,
            ready_since: None,
            no_staging: false,
        }
    }
}

struct Running {
    spec: Work,
    child: ScopedChild,
    threads: usize,
    proving: bool,
    cgroup: Option<PathBuf>,
    kernel_promotion: Option<u64>,
    cancel_promotion: bool,
    started: Instant,
    stdout: Option<JoinHandle<Result<StreamReport>>>,
    stderr: Option<JoinHandle<Result<StreamReport>>>,
}

fn trace_reservation(fit_mib: u64) -> u64 {
    // The Init probes keep the certificate read and trace peak below
    // 2.4 GiB for medium K and 4.3 GiB for the measured large shapes.
    (1536
        + fit_mib
            .saturating_sub(1700)
            .saturating_mul(14)
            .div_ceil(100))
    .next_multiple_of(256)
}

impl Running {
    fn reports(&mut self) -> Result<StreamReport> {
        let (_, report) = self
            .stdout
            .take()
            .unwrap()
            .join()
            .map_err(|_| eyre!("worker output relay panicked"))??;
        let (diagnostic, _) = self
            .stderr
            .take()
            .unwrap()
            .join()
            .map_err(|_| eyre!("worker diagnostics relay panicked"))??;
        Ok((diagnostic, report))
    }
}

impl Drop for Running {
    fn drop(&mut self) {
        self.child.stop_if_cancelled();
        for relay in [self.stdout.take(), self.stderr.take()]
            .into_iter()
            .flatten()
        {
            let _ = relay.join();
        }
    }
}

static INTERRUPTED: AtomicBool = AtomicBool::new(false);

extern "C" fn interrupt(_: libc::c_int) {
    INTERRUPTED.store(true, Ordering::Relaxed);
}

pub(super) fn check_interrupted() -> Result<()> {
    ensure!(
        !INTERRUPTED.load(Ordering::Relaxed),
        "proof run interrupted"
    );
    Ok(())
}

pub(super) struct Signals([libc::sigaction; 2], usize);

impl Signals {
    const SIGNALS: [libc::c_int; 2] = [libc::SIGINT, libc::SIGTERM];

    pub(super) fn install() -> Result<Self> {
        INTERRUPTED.store(false, Ordering::Relaxed);
        let mut previous = Self(unsafe { std::mem::zeroed() }, 0);
        for (i, signal) in Self::SIGNALS.into_iter().enumerate() {
            let mut action: libc::sigaction = unsafe { std::mem::zeroed() };
            action.sa_sigaction = interrupt as *const () as usize;
            if unsafe { libc::sigaction(signal, &action, &mut previous.0[i]) } != 0 {
                return Err(std::io::Error::last_os_error().into());
            }
            previous.1 += 1;
        }
        Ok(previous)
    }
}

impl Drop for Signals {
    fn drop(&mut self) {
        for (i, signal) in Self::SIGNALS.into_iter().take(self.1).enumerate() {
            unsafe { libc::sigaction(signal, &self.0[i], std::ptr::null_mut()) };
        }
    }
}

fn override_value<T: std::str::FromStr + Default + PartialEq>(name: &str) -> Result<Option<T>> {
    match std::env::var(name) {
        Ok(value) => Ok(Some(
            value
                .parse::<T>()
                .ok()
                .filter(|v| *v != T::default())
                .ok_or_else(|| eyre!("{name} must be a positive integer"))?,
        )),
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(error) => Err(error).wrap_err_with(|| format!("read {name}")),
    }
}

struct Machine {
    mib: u64,
    recording_mib: u64,
    threads: usize,
    cores: usize,
    jobs: usize,
    kernel_threads: usize,
    recursive_threads: usize,
    weighted: bool,
}

impl Machine {
    fn new(scopes: &Scopes<'_>) -> Result<Self> {
        let cores = thread::available_parallelism().map_or(1, usize::from);
        let cores = override_value::<usize>("RAYON_NUM_THREADS")?
            .unwrap_or(cores)
            .min(cores);
        let meminfo = fs::read_to_string("/proc/meminfo")?;
        let available: u64 = meminfo
            .lines()
            .find_map(|line| line.strip_prefix("MemAvailable:"))
            .and_then(|line| line.split_whitespace().next())
            .ok_or_else(|| eyre!("missing MemAvailable"))?
            .parse()?;
        let mib = (available / 1024)
            .saturating_sub(768)
            .min(
                scopes
                    .slice
                    .as_ref()
                    .map_or(u64::MAX, |(_, m)| m.saturating_sub(1536)),
            )
            .min(override_value::<u64>("VLEAN_MACHINE_MEMORY_MIB")?.unwrap_or(u64::MAX));
        ensure!(mib > 0, "no machine memory available for proof workers");
        let (default_slots, preferred) = default_threads(cores, mib);
        let slots = override_value::<usize>("VLEAN_CPU_SLOTS")?;
        let weighted = slots.is_none() && mib >= 16_384 && cores >= 4;
        let threads = slots
            .map(|slots| slots.min(cores.saturating_add(cores / 4)))
            .unwrap_or(default_slots);
        let jobs = override_value::<usize>("VLEAN_JOBS")?.unwrap_or(threads);
        Ok(Self {
            mib,
            recording_mib: mib
                .min(override_value::<u64>("VLEAN_RECORD_MEMORY_MIB")?.unwrap_or(u64::MAX)),
            threads,
            cores,
            jobs,
            kernel_threads: override_value::<usize>("VLEAN_KERNEL_THREADS")?.unwrap_or(preferred),
            recursive_threads: override_value::<usize>("VLEAN_RECURSION_THREADS")?
                .unwrap_or(preferred),
            weighted,
        })
    }

    fn repair_mib(&self, job: &super::BatchJob, budget: Budget) -> u64 {
        if job.needs_extended_repair() {
            self.recording_mib
        } else {
            budget.memory_mib.min(self.mib)
        }
    }

    fn want(&self, kind: &str) -> usize {
        match kind {
            "kernel" => self.kernel_threads,
            "link" | "join" => self.recursive_threads,
            _ => 1,
        }
        .min(self.cores)
        .min(self.threads)
    }

    fn minimum(&self, work: &Work) -> usize {
        let wanted = self.preferred(work);
        match work.key.0 {
            "kernel" | "link" | "join" => (wanted * 2).div_ceil(3),
            _ => 1,
        }
    }

    fn preferred(&self, work: &Work) -> usize {
        self.want(work.key.0)
    }

    fn preferred_with_headroom(&self, work: &Work) -> usize {
        let wanted = self.preferred(work);
        if self.weighted && work.key.0 == "kernel" && work.mib > self.mib / 2 {
            // These proofs cannot overlap each other. Shorten that memory
            // lane without making a wider grant a condition of admission.
            wanted.saturating_add(2).min(self.cores).min(self.threads)
        } else {
            wanted
        }
    }

    fn capacity(&self) -> Resources {
        Resources {
            mib: self.mib,
            threads: self.threads,
            cpu: if self.weighted {
                self.cores * 1050
            } else {
                self.threads * CPU_SCALE
            },
            jobs: self.jobs,
        }
    }

    fn cpu_charge(&self, kind: &str, threads: usize, proving: bool) -> usize {
        let nominal = threads * CPU_SCALE;
        if !self.weighted {
            return nominal;
        }
        match kind {
            "kernel" if !proving => nominal.min(1500),
            "kernel" => threads * 650,
            "link" => threads * 820,
            "join" => threads * 780,
            _ => nominal,
        }
    }

    fn need(&self, work: &Work, threads: usize, proving: bool) -> Resources {
        Resources {
            mib: work.mib,
            threads,
            cpu: self.cpu_charge(work.key.0, threads, proving),
            jobs: 1,
        }
    }

    fn minimum_need(&self, work: &Work) -> Resources {
        self.need(work, self.minimum(work), work.retry)
    }

    fn shared_width(&self, work: &Work, grant: Resources, ready: usize, more: bool) -> usize {
        // Rayon pools cannot grow after launch. Lend idle CPU to the last
        // wave, but bound the loan while more work can still arrive.
        let preferred = self.preferred(work);
        let spare = (grant.cpu / CPU_SCALE).min(self.cores);
        let fair = spare.div_ceil(ready + usize::from(more));
        let loan = if more {
            fair.min(preferred.saturating_add(2))
        } else {
            fair
        };
        self.preferred_with_headroom(work)
            .max(loan)
            .min(grant.threads.div_ceil(ready))
            .max(self.minimum(work))
    }

    fn fitting_threads(&self, work: &Work, free: Resources, wanted: usize) -> usize {
        (self.minimum(work)..=wanted.min(free.threads))
            .rev()
            .find(|&threads| {
                free.blocked_by(self.need(work, threads, work.retry))
                    .is_none()
            })
            .expect("minimum grant fits")
    }
}

fn default_threads(cores: usize, mib: u64) -> (usize, usize) {
    // Keep the existing small-machine defaults, but let larger hosts
    // run more than three independent proofs when memory allows.
    let lanes = ((mib / 8192) as usize).clamp(1, cores.div_ceil(4).max(3));
    if lanes > 1 && cores >= 4 {
        (cores + cores * 5 / 8, (cores / lanes).max(1))
    } else {
        (cores, cores.div_ceil(lanes))
    }
}

fn kernel_mib(rows: u64, fit_mib: u64, gkr_leaves: u64) -> u64 {
    if gkr_leaves == 1 << 24
        && (280_001..=350_000).contains(&rows)
        && (6500..=9500).contains(&fit_mib)
    {
        return 5376;
    }
    // At 2^25 GKR leaves the observed peaks up to 14,000 and 16,500
    // planned MiB are respectively 8,712 and 9,032 MiB. Keep over 5%
    // headroom in each matched band without pricing either as a large K.
    if gkr_leaves == 1 << 25 && rows <= 600_000 {
        match fit_mib {
            // The Init batch containing Lean.Syntax at 0d52f1c56 reached 7,065 MiB
            // with 12 threads. The ordinary 4,736 MiB band and GKR floor together
            // reserved only 6,656 MiB, forcing a full-budget retry.
            6500..=9500 if rows <= 280_000 => return with_scope_margin(7065),
            9501..=14_000 => return 9216,
            14_001..=16_500 => return 9728,
            _ => {}
        }
    }
    // At 2^26 leaves the wide Init kernels can approach a million rows
    // without entering the next GKR band. Their measured peaks are
    // 15,074, 15,562 and 15,901 MiB in these three padded-cell ranges.
    if gkr_leaves == 1 << 26 {
        match fit_mib {
            16_500..=20_000 => return 16_384,
            20_001..=22_000 => return 16_896,
            22_001..=24_000 => return 17_408,
            _ => {}
        }
    }
    const BANDS: [(u64, u64, u64, u64); 3] = [
        // Minimum and maximum fit MiB, maximum packed rows, working-set MiB.
        (4001, 5300, 140_000, 2560),
        (6500, 9500, 280_000, 4736),
        (9501, 16_000, 600_000, 8960),
    ];
    const LARGE_WORKING_SET: u64 = 15_616;
    let variable = fit_mib.saturating_sub(1700);
    // Guard each measured working-set band with both row and padded-cell
    // limits. A 13–16 GiB wide-cell batch is not necessarily a large GKR.
    let high_proxy = fit_mib >= 16_500 && rows >= 550_000;
    let work = if high_proxy && rows <= 725_000 && fit_mib <= 24_000 {
        LARGE_WORKING_SET
    } else {
        BANDS
            .iter()
            .find(|&&(lo, hi, max_rows, _)| (lo..=hi).contains(&fit_mib) && rows <= max_rows)
            .map_or_else(
                || {
                    (1024 + rows.saturating_mul(24).div_ceil(1024))
                        .max(1024 + variable.saturating_mul(71).div_ceil(100))
                },
                |&(_, _, _, mib)| mib,
            )
    };
    let startup_floor = if fit_mib <= 4000 && rows <= 60_000 {
        1792 + variable.div_ceil(5)
    } else {
        0
    };
    // The Init slice matches the high-space measurements to 2^26 allocated
    // leaves, not 2^27. Use the high-band proxy when reading an older plan.
    // Small nested traces can have many more interactions per row than
    // ordinary units. Use the measured peaks as floors so they never
    // replace a larger reservation from the row and cell estimates.
    let gkr_floor = match gkr_leaves {
        n if n == 1 << 25 => 6623,                       // Lean.Compiler.LCNF.Alt
        n if n == 1 << 26 && fit_mib <= 16_500 => 15884, // Cutsat.EqCnstr
        n if n >= 1 << 26 => LARGE_WORKING_SET + (n >> 26).saturating_sub(1) * 8192,
        0 if high_proxy => LARGE_WORKING_SET,
        _ => 0,
    }
    // The leaf allocation alone is a lower bound for every trace.
    .max(Budget::gkr_mib(gkr_leaves));
    with_scope_margin(work.max(startup_floor).max(gkr_floor))
}

fn with_scope_margin(mib: u64) -> u64 {
    // Keep at least 8% above the working-set predictor, then round up.
    (mib + mib.saturating_mul(8).div_ceil(100)).next_multiple_of(256)
}

/// Maximum Link scope peak (MiB, rounded up) on NestedCoverage.ndjson
/// (299 units, one batch, eight threads). LiteralAdmission.ndjson (303 units)
/// peaked at 3,647 MiB with one batch and 3,541 MiB with seven batches
/// at 25,000 rows, using three to five threads per Link in the latter run.
/// Re-measure when K or L changes (link_reservation_is_measured_for_the_pinned_keys).
const LINK_PEAK_MIB: u64 = 4287;
/// The seven-batch run through Lean.Syntax peaked at 7,754 MiB on
/// the earlier keys. Keep that allowance for unseen shapes. A single
/// prefix on the new keys does not bound the memory of a large Link.
const LARGE_LINK_FLOOR_MIB: u64 = 7754;

fn link_mib() -> u64 {
    with_scope_margin(LINK_PEAK_MIB.max(LARGE_LINK_FLOOR_MIB))
}

fn certificate_mib(rows: u64) -> u64 {
    // Repair loads the export and records/replays a witness, but never builds
    // the K trace or prover scratch. Keep the original cap for an OOM retry.
    with_scope_margin(1536 + rows.saturating_mul(6).div_ceil(1024))
}

// First-layer binary joins on the seven-batch run through Lean.Syntax peaked
// at 4,176 MiB with sixteen threads.
const BINARY_JOIN_PEAK_MIB: u64 = 4176;

fn join_mib(join: &super::JoinJob) -> u64 {
    with_scope_margin(
        match (join.prune.is_some(), join.layer, join.children.len()) {
            (true, _, _) => 6144,
            (_, 1, 2) => BINARY_JOIN_PEAK_MIB,
            (_, 1, _) => 2304,
            (_, _, 2) => 2304,
            _ => 1536,
        },
    )
}

struct Queue<'a> {
    scopes: &'a Scopes<'a>,
    plan: &'a StoredPlan,
    budget: Budget,
    machine: Machine,
    active: Vec<Running>,
    pending: Vec<Work>,
    done: BTreeSet<Key>,
    depth: BTreeMap<Key, usize>,
    failed: BTreeMap<usize, eyre::Report>,
    retry_wait: Option<(Key, BTreeSet<Key>)>,
    partial: bool,
    out: mpsc::Sender<Event>,
    events: mpsc::Receiver<Event>,
    start: Instant,
    next_progress: Instant,
    proving: Option<Instant>,
    proved_rows: u64,
    completed_cpu: f64,
    previous_cpu: Option<(Instant, f64)>,
}

impl Drop for Queue<'_> {
    fn drop(&mut self) {
        self.stop_active();
    }
}

impl Queue<'_> {
    fn stop_active(&mut self) {
        // Kill all workers before joining any output relay, and stop their
        // named scopes together, including launches still registering.
        for job in &mut self.active {
            job.child.cancel();
        }
        let units: Vec<_> = self
            .active
            .iter_mut()
            .filter_map(|job| job.child.reap_if_cancelled())
            .collect();
        stop_worker_units(&units);
        self.active.clear();
    }

    fn batch(
        &mut self,
        index: usize,
        singleton_rows: u64,
        repair: Option<Key>,
        missing: bool,
    ) -> Result<()> {
        let b = &self.plan.batches[index];
        let key = ("kernel", index);
        let id = self.plan.jobs.batches[index].clone();
        let descriptor: super::BatchJob = id.read(self.scopes.run)?;
        ensure!(
            descriptor.index == index
                && descriptor.rows == b.rows
                && descriptor.estimate_mib == b.estimate_mib
                && descriptor.kernel_shape == b.kernel_shape
                && b.kernel_shape.is_none_or(|shape| {
                    shape.gkr_leaves.is_power_of_two()
                        && Budget::padded_mib(shape.padded_cells) == b.estimate_mib
                }),
            "invalid batch cost for job {index}"
        );
        let mut dependencies = repair.into_iter().collect::<Vec<_>>();
        if missing {
            let repair = ("certificate", index);
            let limit = self.machine.repair_mib(&descriptor, self.budget);
            self.pending.push(Work::new(
                repair,
                certificate_mib(b.rows),
                limit,
                vec![id.clone()],
                vec![],
            ));
            dependencies.push(repair);
        }
        let mut kernel = Work::new(
            key,
            kernel_mib(
                b.rows,
                b.estimate_mib,
                b.kernel_shape.map_or(0, |shape| shape.gkr_leaves),
            )
            .min(self.budget.memory_mib),
            self.budget.memory_mib.min(self.machine.mib),
            vec![id.clone()],
            dependencies,
        );
        kernel.batch_mib = Some(b.estimate_mib);
        kernel.singleton_rows = singleton_rows;
        kernel.repair = Some(id.clone());
        self.pending.push(kernel);
        self.pending.push(Work::new(
            ("link", index),
            link_mib(),
            RECURSION_CAP.min(self.machine.mib),
            vec![id],
            vec![key],
        ));
        Ok(())
    }

    /// Queue the repairs, proofs and joins of the saved plan.
    fn enqueue(&mut self) -> Result<()> {
        let plan = self.plan;
        plan.validate()?;
        if let Err(error) = prune_certificates(plan, self.scopes.run) {
            eprintln!("cannot prune unreferenced certificates: {error:#}");
        }
        let binding = certificates::binding(self.scopes.run)?;
        let missing: BTreeSet<_> = (0..plan.batches.len())
            .filter(|&i| {
                let b = &plan.batches[i];
                let p = super::certificate_path(self.scopes.run, b.certificate_key());
                !match &b.piece {
                    Some(piece) => piece.source.check_file(&p).is_ok(),
                    None => certificates::matches_check(&p, plan.budget.rows, binding),
                }
            })
            .collect();
        let mut bulk = (missing.len() > 1
            && missing.iter().all(|&i| plan.batches[i].piece.is_none()))
        .then_some(("certificates", 0));
        if bulk.is_some() {
            for &i in &missing {
                let job: super::BatchJob = plan.jobs.batches[i].read(self.scopes.run)?;
                if job.needs_extended_repair() {
                    bulk = None;
                    break;
                }
            }
        }
        if let Some(key) = bulk {
            let limit = self.budget.memory_mib.min(self.machine.mib);
            self.pending.push(Work::new(
                key,
                limit,
                limit,
                missing
                    .iter()
                    .map(|&i| plan.jobs.batches[i].clone())
                    .collect(),
                vec![],
            ));
        }
        let packed: u128 = plan.batches.iter().map(|b| u128::from(b.rows)).sum();
        for (i, b) in plan.batches.iter().enumerate() {
            let singleton_rows = (u128::from(b.rows) * u128::from(plan.estimated_singleton_rows)
                / packed.max(1)) as u64;
            self.batch(
                i,
                singleton_rows,
                bulk.filter(|_| missing.contains(&i)),
                bulk.is_none() && missing.contains(&i),
            )?;
        }
        let node_key = |i: usize| match plan.nodes[i].batch {
            Some(b) => ("link", b),
            None => ("join", i),
        };
        let mut depth = vec![0; plan.nodes.len()];
        for (i, node) in plan.nodes.iter().enumerate().rev() {
            for &child in &node.children {
                depth[child] = depth[child].max(depth[i] + 1);
            }
            self.depth.insert(node_key(i), depth[i]);
            if let Some(b) = node.batch {
                self.depth.insert(("kernel", b), depth[i] + 1);
            }
        }
        for (i, node) in plan.nodes.iter().enumerate().filter(|(_, n)| n.layer != 0) {
            self.pending.push(Work::new(
                ("join", i),
                join_mib(&plan.jobs.joins[&i].read(self.scopes.run)?),
                RECURSION_CAP.min(self.machine.mib),
                vec![plan.jobs.joins[&i].clone()],
                node.children.iter().map(|&i| node_key(i)).collect(),
            ));
        }
        Ok(())
    }

    fn launch(&mut self, spec: Work, threads: usize) -> Result<()> {
        self.launch_with_promotion(spec, threads, None)
    }

    fn launch_with_promotion(
        &mut self,
        spec: Work,
        threads: usize,
        kernel_promotion: Option<u64>,
    ) -> Result<()> {
        let (kind, i) = spec.key;
        let (mut cmd, unit) =
            self.scopes
                .command(kind, i, spec.mib, spec.batch_mib, Some(threads), &spec.ids)?;
        cmd.stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .env("VLEAN_SUPERVISE_WORKER", "1");
        if let Some(target) = kernel_promotion {
            cmd.env("VLEAN_KERNEL_PROVE_MIB", target.to_string());
        }
        check_interrupted()?;
        let started = Instant::now();
        let child = ScopedChild::spawn(&mut cmd, unit.clone())?;
        let mut job = Running {
            spec,
            child,
            threads,
            proving: false,
            cgroup: None,
            kernel_promotion,
            cancel_promotion: false,
            started,
            stdout: None,
            stderr: None,
        };
        let out = job.child.process.stdout.take().unwrap();
        let err = job.child.process.stderr.take().unwrap();
        let send = self.out.clone();
        let out_unit = unit.clone();
        job.stdout =
            Some(thread::Builder::new().spawn(move || relay(out, &send, true, kind, &out_unit))?);
        let send = self.out.clone();
        job.stderr =
            Some(thread::Builder::new().spawn(move || relay(err, &send, false, kind, &unit))?);
        eprintln!("{{\"event\":\"job_start\",\"stage\":\"{kind}\",\"index\":{i},\"memory_mib\":{},\"threads\":{threads},\"seconds\":{}}}", job.spec.mib, self.start.elapsed().as_secs_f64());
        if matches!(kind, "kernel" | "link" | "join") && self.proving.is_none() {
            self.proving = Some(started);
        }
        self.active.push(job);
        Ok(())
    }

    fn receive(&mut self, event: Event) -> Result<()> {
        match event {
            Event::KernelProving(unit) => {
                if let Some(job) = self
                    .active
                    .iter_mut()
                    .find(|job| job.child.unit.as_deref() == Some(&unit))
                {
                    job.proving = true;
                }
            }
            Event::WorkerScope(unit, path) => {
                ensure!(
                    path.starts_with("/sys/fs/cgroup")
                        && path.file_name().is_some_and(|name| name == unit.as_str()),
                    "worker reported a different memory scope"
                );
                if let Some(job) = self
                    .active
                    .iter_mut()
                    .find(|job| job.child.unit.as_deref() == Some(&unit))
                {
                    job.cgroup = Some(path);
                }
            }
            Event::Wake => {}
        }
        Ok(())
    }

    fn complete(&mut self, i: usize, status: ExitStatus, timings: &mut RunTimings) -> Result<()> {
        let mut job = self.active.swap_remove(i);
        let (kind, idx) = job.spec.key;
        if let Some((_, blockers)) = &mut self.retry_wait {
            blockers.remove(&job.spec.key);
        }
        job.child.stop_if_cancelled();
        let (diagnostic, report) = job.reports()?;
        let summary = timings.jobs.entry(kind).or_default();
        summary.count += 1;
        summary.busy_seconds += report
            .as_ref()
            .map_or_else(|| job.started.elapsed().as_secs_f64(), |r| r.seconds);
        let cpu = report.map_or(0.0, |r| {
            r.usage.user_seconds
                + r.usage.system_seconds
                + r.child_usage.user_seconds
                + r.child_usage.system_seconds
        });
        summary.core_seconds += cpu;
        self.completed_cpu += cpu;
        eprintln!(
            "{}",
            serde_json::json!({"event": "job_finish", "stage": kind, "index": idx,
                "exit": status.code(), "success": status.success(), "seconds": self.start.elapsed().as_secs_f64(),
            })
        );
        if let Some(target) = job.kernel_promotion {
            // A certificate repair also needs the normal proving cap when
            // it requeues this job, even if the trace did not start.
            job.spec.mib = target;
            if job.cancel_promotion || status.code() == Some(i32::from(SCOPE_OOM_EXIT)) {
                job.spec.no_staging = true;
                eprintln!("retrying {kind} worker {idx} without staging in a {target} MiB scope");
                self.pending.push(job.spec.clone_for_queue());
                return Ok(());
            }
        }
        if status.code() == Some(i32::from(SCOPE_OOM_EXIT))
            && !job.spec.retry
            && job.spec.mib < job.spec.full_mib
        {
            job.spec.retry = true;
            job.spec.mib = job.spec.full_mib;
            eprintln!(
                "retrying {kind} worker {idx} in a {} MiB scope",
                job.spec.mib
            );
            self.pending.push(job.spec.clone_for_queue());
            return Ok(());
        }
        let result = check_worker_status(kind, idx, status, &diagnostic);
        if let Err(error) = result {
            if kind == "certificates" {
                eprintln!("retrying certificates in per-batch scopes after {error:#}");
                let binding = certificates::binding(self.scopes.run)?;
                for id in &job.spec.ids {
                    let batch: super::BatchJob = id.read(self.scopes.run)?;
                    let path = batch.certificate_path(self.scopes.run);
                    if certificates::matches_check(&path, self.budget.rows, binding) {
                        continue;
                    }
                    let key = ("certificate", batch.index);
                    self.pending.push(Work::new(
                        key,
                        certificate_mib(batch.rows),
                        self.machine.repair_mib(&batch, self.budget),
                        vec![id.clone()],
                        vec![],
                    ));
                    if let Some(kernel) = self
                        .pending
                        .iter_mut()
                        .find(|work| work.key == ("kernel", batch.index))
                    {
                        kernel.depends.push(key);
                    }
                }
                self.done.insert(job.spec.key);
                return Ok(());
            }
            if kind == "kernel" && status.code() == Some(i32::from(CERTIFICATE_FAILURE_EXIT)) {
                if let Some(id) = job.spec.repair.take() {
                    let repair = ("certificate", idx);
                    let descriptor: super::BatchJob = id.read(self.scopes.run)?;
                    self.done.remove(&repair);
                    self.pending.push(Work::new(
                        repair,
                        certificate_mib(descriptor.rows),
                        self.machine.repair_mib(&descriptor, self.budget),
                        vec![id],
                        vec![],
                    ));
                    if !job.spec.depends.contains(&repair) {
                        job.spec.depends.push(repair);
                    }
                    self.pending.push(job.spec.clone_for_queue());
                    return Ok(());
                }
            }
            if self.partial && error.is::<KernelFailure>() {
                self.failed.insert(idx, error);
                return Ok(());
            }
            if error.is::<KernelFailure>() {
                return Err(error).wrap_err_with(|| {
                    format!(
                        "batch {:?} failed; --partial isolates the failing declaration",
                        self.plan.batches[idx].units
                    )
                });
            }
            return Err(error);
        }
        self.done.insert(job.spec.key);
        self.proved_rows += job.spec.singleton_rows;
        Ok(())
    }

    fn charge(&self, job: &Running) -> Resources {
        let phase = job.proving || job.spec.retry;
        Resources {
            cpu: self.machine.cpu_charge(job.spec.key.0, job.threads, phase),
            ..self.machine.need(&job.spec, job.threads, phase)
        }
    }

    fn resources(&self) -> Resources {
        self.active
            .iter()
            .fold(Resources::default(), |used, job| used.add(self.charge(job)))
    }

    /// There is at most one pre-proving kernel scope. It fits at its full
    /// reservation once other jobs exit. Do not refill the queue until
    /// promotion resolves.
    fn promote_kernel(&mut self) -> Result<bool> {
        let free = self.machine.capacity().remaining(self.resources());
        let Some(job) = self
            .active
            .iter_mut()
            .find(|job| job.kernel_promotion.is_some())
        else {
            return Ok(false);
        };
        let target = job.kernel_promotion.unwrap();
        if job.cancel_promotion || !job.proving || target - job.spec.mib > free.mib {
            return Ok(true);
        }
        let unit = job
            .child
            .unit
            .clone()
            .ok_or_else(|| eyre!("missing kernel scope name"))?;
        let directory = job
            .cgroup
            .as_ref()
            .ok_or_else(|| eyre!("missing kernel scope path"))?;
        let previous = job.spec.mib;
        // Charge the entire hard limit before asking systemd to raise it.
        // The child's own read-back is the grant, not the command status.
        job.spec.mib = target;
        let result = super::systemd("systemctl")
            .args([
                "set-property",
                "--runtime",
                &unit,
                &format!("MemoryMax={target}M"),
            ])
            .output();
        let actual = fs::read_to_string(directory.join("memory.max"))
            .ok()
            .and_then(|cap| Some(cap.trim().parse::<u64>().ok()? >> 20));
        if actual == Some(target) {
            job.kernel_promotion = None;
            eprintln!(
                "{}",
                serde_json::json!({"event": "kernel_promotion", "index": job.spec.key.1,
                "previous_mib": previous, "memory_mib": target, "seconds": self.start.elapsed().as_secs_f64()})
            );
            return Ok(false);
        }
        // A failed resize may have changed the limit. Keep the larger charge
        // until cancellation stops the scope and the worker is reaped.
        if job.child.try_wait()?.is_none() {
            eprintln!("cannot grow kernel scope {unit}: {result:?}, read-back {actual:?}");
            job.cancel_promotion = true;
            job.child.cancel();
        }
        Ok(true)
    }

    fn admit(&mut self) -> Result<&'static str> {
        loop {
            if self.promote_kernel()? {
                return Ok("kernel_promotion");
            }
            let used = self.resources();
            let failure = self
                .failed
                .first_key_value()
                .map_or(usize::MAX, |(&i, _)| i);
            let allowed = |w: &Work| {
                failure == usize::MAX
                    || w.key.0 == "certificates"
                    || matches!(w.key.0, "kernel" | "certificate" | "link") && w.key.1 < failure
            };
            let done = &self.done;
            let ready = |w: &Work| allowed(w) && w.depends.iter().all(|k| done.contains(k));
            let now = Instant::now();
            for w in self.pending.iter_mut().filter(|w| ready(w)) {
                w.ready_since.get_or_insert(now);
            }
            let kernel_running = self.active.iter().any(|w| w.spec.key.0 == "kernel");
            let recursive_cpu: usize = self
                .active
                .iter()
                .filter(|w| matches!(w.spec.key.0, "link" | "join"))
                .map(|w| self.charge(w).cpu)
                .sum();
            let capacity = self.machine.capacity();
            let free = capacity.remaining(used);
            let feed_recursion = kernel_running && recursive_cpu < capacity.cpu / 2;
            let depth = &self.depth;
            let priority = |w: &Work| {
                let kind = match w.key.0 {
                    "kernel" if !feed_recursion => 0,
                    "link" | "join" if feed_recursion => 0,
                    "kernel" | "link" | "join" => 1,
                    _ => 2,
                };
                (
                    kind,
                    Reverse(
                        depth.get(&w.key).copied().unwrap_or(0) as u64
                            + if w.key.0 == "kernel" { w.mib / 2048 } else { 0 },
                    ),
                    w.key.0 != "link",
                    w.key.1,
                )
            };
            let candidates = || self.pending.iter().enumerate().filter(|(_, w)| ready(w));
            let retry = candidates()
                .filter(|(_, w)| {
                    w.retry && capacity.blocked_by(self.machine.minimum_need(w)).is_none()
                })
                .min_by_key(|(_, w)| priority(w))
                .map(|(i, _)| i);
            let mut runway = retry.map(|i| (i, "retry_runway"));
            if runway.is_none()
                && !self
                    .active
                    .iter()
                    .any(|w| w.spec.key.0 == "kernel" && w.spec.mib > self.machine.mib / 2)
            {
                // In a ready backlog prefer useful work to an empty runway.
                // Protect an old large K once it has waited a typical K runtime.
                runway = candidates()
                    .filter(|(_, w)| {
                        !w.retry
                            && w.key.0 == "kernel"
                            && w.mib > self.machine.mib / 2
                            && w.ready_since
                                .is_some_and(|t| now.duration_since(t) >= Duration::from_secs(40))
                            && capacity.blocked_by(self.machine.minimum_need(w)).is_none()
                    })
                    .min_by_key(|(_, w)| (w.ready_since, priority(w)))
                    .map(|(i, _)| (i, "kernel_runway"));
            }
            let mut backfill = None;
            if let Some((i, reason)) = runway {
                let next = &self.pending[i];
                let minimum = self.machine.minimum_need(next);
                if free.blocked_by(minimum).is_none() {
                    let spec = self.pending.swap_remove(i);
                    let threads = self.machine.fitting_threads(
                        &spec,
                        free,
                        self.machine.preferred_with_headroom(&spec),
                    );
                    self.retry_wait = None;
                    self.launch(spec, threads)?;
                    continue;
                }
                if self
                    .retry_wait
                    .as_ref()
                    .is_none_or(|(key, _)| *key != next.key)
                {
                    self.retry_wait = Some((
                        next.key,
                        self.active.iter().map(|job| job.spec.key).collect(),
                    ));
                }
                // A backfill may never take resources that will be needed by
                // the protected job after the original blockers finish.
                let blockers = &self.retry_wait.as_ref().unwrap().1;
                let after_drain = self
                    .active
                    .iter()
                    .filter(|job| blockers.contains(&job.spec.key))
                    .fold(free, |free, job| free.add(self.charge(job)));
                backfill = Some((after_drain.remaining(minimum), reason));
            } else if self
                .retry_wait
                .as_ref()
                .is_some_and(|(key, _)| !self.pending.iter().any(|work| work.key == *key))
            {
                self.retry_wait = None;
            }
            let blocked = |w: &Work| {
                let minimum = self.machine.minimum_need(w);
                if let Some((slack, reason)) = backfill {
                    if slack.blocked_by(minimum).is_some() {
                        return Some(reason);
                    }
                }
                free.blocked_by(minimum)
            };
            let best = candidates()
                .filter(|(_, w)| !w.retry)
                .min_by_key(|(_, w)| priority(w))
                .map(|(_, w)| w);
            let eligible = candidates()
                .filter(|(_, w)| !w.retry && blocked(w).is_none())
                .min_by_key(|(_, w)| priority(w))
                .map(|(i, _)| i);
            let Some(i) = eligible else {
                // Use a memory hole only when no unrestricted job fits and
                // one current proof can free the remaining promotion space.
                let releasing = self
                    .active
                    .iter()
                    .map(|job| job.spec.mib)
                    .max()
                    .unwrap_or(0);
                let staged = if self.machine.weighted && !candidates().any(|(_, w)| w.retry) {
                    candidates()
                        .filter(|(i, w)| {
                            runway.is_none_or(|(protected, _)| *i == protected)
                                && w.key.0 == "kernel"
                                && !w.no_staging
                                && w.mib > free.mib
                                && w.mib <= free.mib + releasing
                        })
                        .filter_map(|(i, w)| {
                            let trace = trace_reservation(w.batch_mib?);
                            let minimum = self.machine.minimum_need(w);
                            (trace + 2048 <= w.mib
                                && free
                                    .blocked_by(Resources {
                                        mib: trace,
                                        ..minimum
                                    })
                                    .is_none()
                                && capacity.blocked_by(minimum).is_none())
                            .then_some((i, trace, priority(w)))
                        })
                        .min_by_key(|(_, _, rank)| *rank)
                } else {
                    None
                };
                if let Some((i, trace, _)) = staged {
                    let mut spec = self.pending.swap_remove(i);
                    let wanted = self.machine.preferred_with_headroom(&spec);
                    let target = std::mem::replace(&mut spec.mib, trace);
                    let threads = self.machine.fitting_threads(&spec, free, wanted);
                    self.launch_with_promotion(spec, threads, Some(target))?;
                    continue;
                }
                return Ok(best.and_then(blocked).unwrap_or_else(|| {
                    if retry.is_some() {
                        "retry_runway"
                    } else {
                        "dependencies"
                    }
                }));
            };
            let spec = self.pending.swap_remove(i);
            let grant = Resources {
                mib: free.mib,
                jobs: free.jobs,
                threads: backfill
                    .map_or(free.threads, |(slack, _)| free.threads.min(slack.threads)),
                cpu: backfill.map_or(free.cpu, |(slack, _)| free.cpu.min(slack.cpu)),
            };
            let mut wanted = self.machine.preferred_with_headroom(&spec);
            let parallel = |work: &Work| matches!(work.key.0, "kernel" | "join" | "link");
            let mut room = grant.remaining(self.machine.minimum_need(&spec));
            if parallel(&spec) {
                let mut candidates: Vec<_> = self
                    .pending
                    .iter()
                    .filter(|w| !w.retry && ready(w) && parallel(w))
                    .collect();
                candidates.sort_by_key(|w| (w.mib, priority(w)));
                let mut share = 1;
                let mut waiting_kernels =
                    self.pending.iter().filter(|w| w.key.0 == "kernel").count();
                for other in candidates {
                    let need = self.machine.minimum_need(other);
                    if room.blocked_by(need).is_none() {
                        room = room.remaining(need);
                        share += 1;
                        waiting_kernels -= usize::from(other.key.0 == "kernel");
                    }
                }
                let more = !self.active.is_empty() && waiting_kernels != 0;
                wanted = self.machine.shared_width(&spec, grant, share, more);
            }
            let min = self.machine.minimum_need(&spec);
            let threads = self.machine.fitting_threads(&spec, room.add(min), wanted);
            self.launch(spec, threads)?;
        }
    }

    fn progress(&mut self, force: bool) {
        let now = Instant::now();
        if force || now >= self.next_progress {
            let secs = self.start.elapsed().as_secs_f64();
            let used = self.resources();
            let mut scope_bytes: u64 = 0;
            let mut cpu = self.completed_cpu;
            for path in self.active.iter().filter_map(|job| job.cgroup.as_ref()) {
                scope_bytes += fs::read_to_string(path.join("memory.current"))
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok())
                    .unwrap_or_default();
                cpu += fs::read_to_string(path.join("cpu.stat"))
                    .ok()
                    .and_then(|s| {
                        s.lines()
                            .find_map(|l| l.strip_prefix("usage_usec "))?
                            .parse::<u64>()
                            .ok()
                    })
                    .unwrap_or_default() as f64
                    / 1e6;
            }
            let busy = self.previous_cpu.replace((now, cpu)).map(|(then, before)| {
                (cpu - before).max(0.0) / now.duration_since(then).as_secs_f64().max(0.001)
            });
            let count = |stage| self.done.iter().filter(|(kind, _)| *kind == stage).count();
            eprintln!(
                "{}",
                serde_json::json!({"event": "prove_progress",
                    "planned": self.plan.batches.len(), "proved": count("kernel"), "links": count("link"), "joins": count("join"),
                    "proof_jobs": used.jobs, "running": self.active.len(), "committed_mib": used.mib, "machine_mib": self.machine.mib,
                    "committed_threads": used.threads, "admitted_cpu_millis": used.cpu,
                    "sampled_scope_mib": scope_bytes / (1 << 20), "sampled_busy_cores": busy,
                    "seconds": secs,
                    "estimated_singleton_rows_per_second": self.proved_rows as f64 / secs.max(0.001),
                })
            );
            self.next_progress = now + Duration::from_secs(5);
        }
    }
}

impl Work {
    fn clone_for_queue(&self) -> Self {
        Self {
            key: self.key,
            ids: self.ids.clone(),
            depends: self.depends.clone(),
            mib: self.mib,
            full_mib: self.full_mib,
            batch_mib: self.batch_mib,
            singleton_rows: self.singleton_rows,
            retry: self.retry,
            repair: self.repair.clone(),
            ready_since: None,
            no_staging: self.no_staging,
        }
    }
}

impl Scopes<'_> {
    pub(super) fn certificate_repair_mib(
        &self,
        job: &super::BatchJob,
        budget: Budget,
    ) -> Result<u64> {
        Ok(Machine::new(self)?.repair_mib(job, budget))
    }

    /// Run the planner to completion in its own scope.
    pub(crate) fn plan(&self, stage: &'static str) -> Result<()> {
        let machine = Machine::new(self)?;
        let suggest = (machine.mib.saturating_sub(6144) / 2).saturating_mul(1024) / 25;
        if suggest >= 10_000 {
            eprintln!(
                "Suggested --rows for this machine: {}",
                suggest / 10_000 * 10_000
            );
        }
        self.launch(stage, 0, machine.recording_mib, None, None)
    }

    /// Prove every batch and join of a saved plan. The inner error is the
    /// lowest-index K failure of a partial run.
    pub(crate) fn prove(
        &self,
        plan: &StoredPlan,
        budget: Budget,
        partial: bool,
        timings: &mut RunTimings,
    ) -> Result<Result<()>> {
        check_interrupted()?;
        let machine = Machine::new(self)?;
        let (out, events) = mpsc::channel();
        let start = Instant::now();
        let mut q = Queue {
            scopes: self,
            plan,
            budget,
            machine,
            active: vec![],
            pending: vec![],
            done: BTreeSet::new(),
            depth: BTreeMap::new(),
            failed: BTreeMap::new(),
            retry_wait: None,
            partial,
            out,
            events,
            start,
            next_progress: start,
            proving: None,
            proved_rows: 0,
            completed_cpu: 0.0,
            previous_cpu: None,
        };
        q.run(timings)
    }
}

impl Queue<'_> {
    fn run(&mut self, timings: &mut RunTimings) -> Result<Result<()>> {
        self.enqueue()?;
        let outcome = loop {
            check_interrupted()?;
            while let Ok(event) = self.events.try_recv() {
                self.receive(event)?;
            }
            let mut i = 0;
            while i < self.active.len() {
                if let Some(status) = self.active[i].child.try_wait()? {
                    self.complete(i, status, timings)?;
                } else {
                    i += 1;
                }
            }
            let reason = self.admit()?;
            let used = self.resources();
            timings.peak_proof_jobs = timings.peak_proof_jobs.max(used.jobs);
            self.progress(false);
            if self.active.is_empty() {
                if let Some((index, error)) = self.failed.pop_first() {
                    ensure!(
                        (0..index).all(|i| self.done.contains(&("kernel", i))),
                        "lower-index kernel jobs have not finished before recovering batch {index}"
                    );
                    break Err(error);
                }
                ensure!(
                    self.pending.is_empty(),
                    "no ready job fits {} MiB and {} threads ({reason})",
                    self.machine.mib,
                    self.machine.threads
                );
                break Ok(());
            }
            let waiting = Instant::now();
            if let Ok(event) = self.events.recv_timeout(Duration::from_millis(150)) {
                self.receive(event)?;
            }
            *timings.idle_slot_seconds.entry(reason).or_default() +=
                self.machine.capacity().cpu.saturating_sub(used.cpu) as f64 / CPU_SCALE as f64
                    * waiting.elapsed().as_secs_f64();
        };
        check_interrupted()?;
        self.progress(true);
        if let Some(started) = self.proving {
            timings.proving_seconds += started.elapsed().as_secs_f64();
            timings.proving_busy_cores = ["kernel", "link", "join"]
                .iter()
                .filter_map(|kind| timings.jobs.get(kind))
                .map(|job| job.core_seconds)
                .sum::<f64>()
                / timings.proving_seconds;
        }
        check_interrupted()?;
        Ok(outcome)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        check_interrupted, default_threads, kernel_mib, Machine, Resources, Signals, Work,
        INTERRUPTED,
    };
    use std::sync::atomic::Ordering;

    #[test]
    fn default_slots_and_width_follow_the_machine() {
        assert_eq!(default_threads(2, 24_576), (2, 1));
        assert_eq!(default_threads(4, 16_384), (6, 2));
        assert_eq!(default_threads(4, 24_576), (6, 1));
        assert_eq!(default_threads(8, 32_768), (13, 2));
        assert_eq!(default_threads(16, 27_312), (26, 5));
        assert_eq!(default_threads(8, 16_384), (13, 4));
        assert_eq!(default_threads(8, 8192), (8, 8));
        assert_eq!(default_threads(1, 24_576), (1, 1));
        assert_eq!(default_threads(64, 131_072), (104, 4));
        assert_eq!(default_threads(128, 131_072), (208, 8));
        assert_eq!(default_threads(32, 8192), (32, 32));
    }

    #[test]
    fn loans_respect_busy_cores_and_future_jobs() {
        let machine = Machine {
            mib: 64 * 1024,
            recording_mib: 10240,
            threads: 26,
            cores: 16,
            jobs: 26,
            kernel_threads: 4,
            recursive_threads: 4,
            weighted: true,
        };
        let kernel = Work::new(("kernel", 0), 5120, 10240, vec![], vec![]);
        let link = Work::new(("link", 0), 8448, 10240, vec![], vec![]);
        let all = machine.capacity();
        assert_eq!(machine.shared_width(&kernel, all, 1, true), 6);
        assert_eq!(machine.shared_width(&link, all, 1, false), 16);
        assert_eq!(machine.shared_width(&link, all, 2, false), 8);
        let busy = all.remaining(machine.need(&kernel, 12, true));
        assert_eq!(machine.shared_width(&link, busy, 2, false), 5);
        assert_eq!(machine.shared_width(&link, busy, 1, false), 9);
    }

    #[test]
    fn an_interrupt_between_stages_is_sticky() {
        let _signals = Signals::install().unwrap();
        assert!(check_interrupted().is_ok());
        assert_eq!(unsafe { libc::raise(libc::SIGINT) }, 0);
        assert!(check_interrupted().is_err());
        assert!(check_interrupted().is_err());
        INTERRUPTED.store(false, Ordering::Relaxed);
    }

    #[test]
    fn kernel_reservations_cover_measured_working_sets() {
        // Packed rows, deterministic fit, observed scope peak in MiB. The
        // archived model inputs record cells rounded up to MiB at 112 B/cell.
        for (rows, fit, peak) in [
            (103_215, 4385, 2347),
            (278_479, 8993, 4697),
            (290_662, 11630, 7643),
            (544_527, 13789, 8573),
            (499_510, 15543, 8694),
            (511_747, 15866, 8849),
            (560_637, 20955, 14995),
            (591_694, 19692, 14639),
            (676_628, 18740, 14786),
            (724_251, 23818, 15610),
        ] {
            let cells = (fit - 1700) * (1 << 20) / 112;
            assert_eq!(crate::Budget::padded_mib(cells), fit);
            assert!(
                kernel_mib(rows, crate::Budget::padded_mib(cells), 0) >= peak,
                "{rows} rows"
            );
        }
    }

    #[test]
    fn full_library_kernel_peaks_fit_with_margin_with_or_without_shape() {
        let rows = include_str!("../../tests/data/kernel-scope-peaks.tsv");
        let mut kills = 0;
        let mut measured = 0;
        for line in rows.lines().filter(|line| !line.starts_with('#')) {
            let fields: Vec<u64> = line.split('\t').map(|cell| cell.parse().unwrap()).collect();
            let [index, packed, fit, peak, cap, oom, leaves] = fields.as_slice() else {
                panic!("malformed sample");
            };
            let reservation = kernel_mib(*packed, *fit, 0);
            assert!(
                reservation * 100 >= peak * 108,
                "K {index}: {reservation} < 1.08 × {peak} MiB"
            );
            let shaped = kernel_mib(*packed, *fit, *leaves);
            let margin =
                if *leaves == 1 << 25 && (9501..=16_500).contains(fit) && *packed <= 600_000 {
                    105
                } else {
                    108
                };
            assert!(
                shaped * 100 >= peak * margin,
                "K {index} with {leaves} GKR leaves"
            );
            if *oom != 0 {
                assert!(
                    peak > cap,
                    "K {index}: expected the successful retry to exceed its first cap"
                );
                kills += 1;
            }
            measured += 1;
        }
        assert!(measured >= 80 && kills >= 17);
    }

    #[test]
    fn nested_units_reserve_their_gkr_working_set() {
        // Rows, padded cells, GKR leaves and the measured kernel peak in MiB of nested blocks
        // proved with the production kernel: few rows, but every row of a nested group carries
        // all of its members' interactions.
        for (rows, cells, leaves, peak) in [
            (5946, 3_113_302, 1 << 24, 3175),
            (13_849, 8_998_378, 1 << 24, 3482),
            (25_359, 11_271_772, 1 << 25, 5437),
            // Init through Lean.Syntax, before and after splitting the shift group.
            (202_548, 63_021_352, 1 << 25, 7065),
            (202_548, 62_490_920, 1 << 25, 6981),
            // After one-pass closing, the Init batch containing Lean.Syntax,
            // then standalone LCNF.Alt, Doc.Block, Do.Code, IR.Alt and
            // Cutsat.EqCnstr. The last run also priced the full certificate.
            (199_762, 61_478_632, 1 << 24, 4415),
            (72_864, 24_422_008, 1 << 25, 6623),
            (34_801, 16_780_974, 1 << 25, 6051),
            (33_739, 16_493_846, 1 << 25, 5971),
            (26_023, 12_289_726, 1 << 24, 3337),
            (294_266, 86_309_162, 1 << 26, 15884),
        ] {
            let reserved = kernel_mib(rows, crate::Budget::padded_mib(cells), leaves);
            assert!(reserved * 100 >= peak * 108, "{rows} rows: {reserved} MiB");
        }
    }

    #[test]
    fn gkr_leaves_raise_the_reservation_for_the_same_rows_and_cells() {
        // A small cell count alone cannot justify lowering the row estimate.
        assert!(kernel_mib(280_000, 6000, 1 << 25) >= kernel_mib(280_000, 6000, 0));
        let (rows, fit) = (400_000, 12_000);
        assert!(kernel_mib(rows, fit, 1 << 27) > kernel_mib(rows, fit, 1 << 26));
        assert!(kernel_mib(rows, fit, 1 << 28) > kernel_mib(rows, fit, 1 << 27));
        for (rows, fit, peak) in [(737_285, 19_736, 15_074), (725_804, 19_699, 14_988)] {
            let measured = kernel_mib(rows, fit, 1 << 26);
            assert_eq!(measured, 16_384);
            assert!(measured * 100 >= peak * 108);
        }
        for (rows, fit, peak, cap, leaves) in [
            (296_907, 9106, 4780, 5376, 24),
            (997_708, 20_127, 15_562, 16_896, 26),
            (976_448, 22_616, 15_901, 17_408, 26),
        ] {
            assert_eq!(kernel_mib(rows, fit, 1 << leaves), cap);
            assert!(cap * 100 >= peak * 108);
        }
    }

    #[test]
    fn recursive_reservations_leave_headroom_over_scope_peaks() {
        // Keep at least the previous allowance of 7,754 MiB with the scope
        // margin of 8% and at most one 256 MiB rounding step above it.
        assert!(super::link_mib() * 100 >= super::LINK_PEAK_MIB * 108);
        assert!(super::link_mib() * 100 >= 7754 * 108);
        assert!(super::link_mib() * 100 < super::LINK_PEAK_MIB.max(7754) * 108 + 256 * 100);
        assert!(super::with_scope_margin(super::BINARY_JOIN_PEAK_MIB) * 100 >= 4176 * 108);
        assert!(super::with_scope_margin(2304) >= 2211 * 11 / 10);
    }

    /// The Link reservation is a measurement of Links verifying one kernel key with one Link key.
    /// When either key's production pins change, this fails until the Link scope peak is
    /// re-measured and `LINK_PEAK_MIB` and these pins are updated together.
    #[test]
    fn link_reservation_is_measured_for_the_pinned_keys() {
        let pins: serde_json::Value = serde_json::from_str(include_str!(
            "../../../vlean-join/tests/join/tests/production_key_pins.json"
        ))
        .unwrap();
        let measured = serde_json::json!({
            "K": {
                "cache": [451054460, 932430566, 316179026, 1054957530, 717308152,
                    426183426, 568952307, 297577784],
                "pre_hash": [116759155, 1791310782, 563664952, 287181151, 1592285480,
                    981505758, 669019454, 1135861860],
            },
            "L": {
                "cache": [618729859, 70396916, 624935028, 973899842, 1951528889,
                    280167216, 1319203202, 535755661],
                "pre_hash": [101624525, 420250452, 462104932, 60381554, 1663046883,
                    1210687977, 524682817, 1739211534],
            },
        });
        for key in ["K", "L"] {
            assert_eq!(
                pins[key], measured[key],
                "the {key} key changed: re-measure the Link scope peak on a proving run, then \
                 update LINK_PEAK_MIB and these pinned values together"
            );
        }
    }

    #[test]
    fn certificate_repair_does_not_reserve_the_whole_machine() {
        let repair = super::certificate_mib(750_000);
        assert!(repair > super::certificate_mib(100_000));
        assert!(repair + super::kernel_mib(544_527, 13789, 0) < 24_576);
    }

    #[test]
    fn a_retry_needs_capacity_not_an_empty_queue() {
        let capacity = Resources {
            mib: 28_000,
            threads: 26,
            cpu: 16_800,
            jobs: 5,
        };
        let plan = Resources {
            mib: 6000,
            threads: 6,
            cpu: 2000,
            jobs: 0,
        };
        let retry = Resources {
            mib: 28_000,
            threads: 5,
            cpu: 3250,
            jobs: 1,
        };
        let smaller = Resources {
            mib: 10_240,
            ..retry
        };
        assert_eq!(capacity.blocked_by(retry), None);
        assert_eq!(capacity.remaining(plan).blocked_by(retry), Some("memory"));
        assert_eq!(capacity.remaining(plan).blocked_by(smaller), None);
        assert_eq!(
            Resources {
                jobs: 0,
                ..capacity
            }
            .blocked_by(smaller),
            Some("job_limit")
        );
        assert_eq!(
            Resources {
                threads: 4,
                ..capacity
            }
            .blocked_by(smaller),
            Some("threads")
        );
        assert_eq!(
            Resources {
                cpu: 3000,
                ..capacity
            }
            .blocked_by(smaller),
            Some("cpu")
        );
    }
}
