//! One owner for dependency state, worker lifetimes and machine reservations.
use super::conditional;
use super::jobs::JoinReady;
use super::planning_memory::{group_memory, Lease, LeaseState, LEASE_ENV, MAX_ENV};
use super::replay::{ReplayMismatch, StreamReplay, REPLAY_ENV};
use super::speculation::Disk;
use super::{
    certificates, check_worker_status, load, prune_certificates, stop_worker_units, Id,
    KernelFailure, ScopedChild, Scopes, StoredPlan, CERTIFICATE_FAILURE_EXIT, SCOPE_OOM_EXIT,
};
use crate::{select::LayoutTier, timing::RunTimings, Budget, LayoutPolicy, WorkerLimit};
use eyre::{ensure, eyre, Result, WrapErr};
use serde::Deserialize;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader, Read, Write},
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

type Key = (&'static str, usize);
type Statement = (u8, crate::Words, crate::Words);
const RECURSION_CAP: u64 = 10_240;
const CPU_SCALE: usize = 1000;
// Temporary keygen scratch. After construction the keys fit in the
// supervisor allowance already deducted from MemAvailable.
const PUBLICATION_MIB: u64 = 1024;
pub(crate) const KERNEL_MACHINE_MIB_ENV: &str = "VLEAN_KERNEL_MACHINE_MIB";
type PublicationKeys = Option<Result<vlean_verify::Verifier>>;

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

fn planner_target(
    current: u64,
    free: u64,
    floor: u64,
    ready: impl Iterator<Item = u64>,
) -> Option<u64> {
    let total = current + free;
    ready
        .filter(|&mib| mib > free && mib <= total.saturating_sub(floor))
        .max()
        .map(|mib| total - mib)
}

#[derive(Debug, PartialEq, Eq)]
enum Demand {
    Idle,
    Drain,
    Grow(u64),
    Hold,
}

fn planner_demand(need: u64, current: u64, free: u64) -> Demand {
    if need == 0 {
        Demand::Idle
    } else if need <= current {
        Demand::Hold
    } else if need <= current + free {
        Demand::Grow(need)
    } else {
        Demand::Drain
    }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct BatchReady {
    index: usize,
    job: String,
    certificate_ready: bool,
    #[serde(default)]
    last_input: bool,
    rows: u64,
    estimate_mib: u64,
    #[serde(default)]
    kernel_shape: Option<crate::cut::KernelShape>,
    singleton_rows: u64,
    units: Vec<String>,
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
    Batch(BatchReady),
    Join(JoinReady),
    PlannerScope(PathBuf),
    PlannerReady(u64, bool),
    PlannerNeed(u64),
    PlannerRelease(u64),
    PlannerWidth(String, usize),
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
    offers: Option<mpsc::SyncSender<conditional::Offer>>,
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
        if (stream || matches!(kind, "plan" | "recover-plan")) && line.starts_with(b"{") {
            if let Ok(json) = serde_json::from_slice::<serde_json::Value>(&line) {
                match json["event"].as_str() {
                    Some("plan_batch") => {
                        if send
                            .send(Event::Batch(serde_json::from_value(json)?))
                            .is_err()
                        {
                            break;
                        }
                    }
                    Some("plan_conditional_kernel") => {
                        if let Some(offers) = &offers {
                            if let Ok(offer) = serde_json::from_value(json["offer"].clone()) {
                                let _ = offers.try_send(offer);
                            }
                        }
                    }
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
                    Some("plan_join") => {
                        if send
                            .send(Event::Join(serde_json::from_value(json)?))
                            .is_err()
                        {
                            break;
                        }
                    }
                    Some("plan_scope") => {
                        let directory = serde_json::from_value(json["directory"].clone())?;
                        let _ = send.send(Event::PlannerScope(directory));
                    }
                    Some("plan_lease_ready") => {
                        let generation = serde_json::from_value(json["generation"].clone())?;
                        let quiescent = serde_json::from_value(json["quiescent"].clone())?;
                        let _ = send.send(Event::PlannerReady(generation, quiescent));
                    }
                    Some("plan_lease_need") => {
                        let mib = serde_json::from_value(json["mib"].clone())?;
                        let _ = send.send(Event::PlannerNeed(mib));
                    }
                    Some("plan_lease_release") => {
                        let mib = serde_json::from_value(json["mib"].clone())?;
                        let _ = send.send(Event::PlannerRelease(mib));
                    }
                    Some("plan_recorders") if !stream => {
                        let width = serde_json::from_value(json["active"].clone())?;
                        let _ = send.send(Event::PlannerWidth(unit.to_owned(), width));
                    }
                    Some("kernel_proving")
                        if stream && matches!(kind, "kernel" | conditional::STAGE) =>
                    {
                        let _ = send.send(Event::KernelProving(unit.to_owned()));
                    }
                    Some("worker_scope") if stream => {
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
    preview: Option<Statement>,
    ready_since: Option<Instant>,
    no_staging: bool,
    tier: Option<LayoutTier>,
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
            preview: None,
            ready_since: None,
            no_staging: false,
            tier: None,
        }
    }

    fn needs_runway(&self, machine_mib: u64) -> bool {
        self.key.0 == "kernel"
            && (self.mib > machine_mib / 2
                || matches!(
                    self.tier,
                    Some(LayoutTier::Intermediate | LayoutTier::Ceiling)
                ))
    }

    fn retry_after_oom(&mut self, attempted: u64, available: u64) -> bool {
        let grant = self.full_mib.min(available);
        if self.retry || grant <= attempted {
            return false;
        }
        self.retry = true;
        self.mib = grant;
        true
    }
}

fn exhausted_kernel_grant(index: usize, mib: u64) -> eyre::Report {
    eyre!(
        "kernel batch {index} exhausted its {mib} MiB grant; resume when more memory is available or start a fresh plan with different limits"
    )
}

struct Running {
    spec: Work,
    child: ScopedChild,
    threads: usize,
    proving: bool,
    recorder_width: Option<usize>,
    cgroup: Option<PathBuf>,
    kernel_promotion: Option<u64>,
    cancel_promotion: bool,
    started: Instant,
    stdout: Option<JoinHandle<Result<StreamReport>>>,
    stderr: Option<JoinHandle<Result<StreamReport>>>,
}

struct PlannerScope {
    file: PathBuf,
    replay: Option<PathBuf>,
    lease: Lease,
    directory: Option<PathBuf>,
    acknowledgement: Option<bool>,
    need: u64,
    floor: u64,
    changed: Instant,
}

impl PlannerScope {
    fn new(run: &Path, unit: &str, mib: u64, floor: u64) -> Result<Self> {
        let file = run.join(format!("{unit}.lease"));
        let lease = Lease {
            generation: 0,
            mib,
            state: LeaseState::Granted,
        };
        lease.write(&file)?;
        Ok(Self {
            file,
            replay: None,
            lease,
            directory: None,
            acknowledgement: None,
            need: 0,
            floor: floor.min(mib),
            changed: Instant::now(),
        })
    }

    fn replay(&mut self, ids: &[&str], cmd: &mut Command) -> Result<()> {
        if ids.is_empty() {
            return Ok(());
        }
        let file = self.file.with_extension("replay");
        super::publish(&file, |w| Ok(serde_json::to_writer(w, ids)?))?;
        cmd.env(REPLAY_ENV, &file);
        self.replay = Some(file);
        Ok(())
    }

    fn publish(&mut self, mib: u64, state: LeaseState) -> Result<()> {
        let lease = Lease {
            generation: self.lease.generation + 1,
            mib,
            state,
        };
        lease.write(&self.file)?;
        self.lease = lease;
        self.acknowledgement = None;
        self.changed = Instant::now();
        Ok(())
    }

    fn apply(&mut self, running: &mut Running, target: u64) -> Result<()> {
        let unit = running.child.unit.clone().unwrap();
        let directory = self.directory.as_ref().unwrap();
        let old = running.spec.mib;
        let output = Command::new("systemctl")
            .args([
                "set-property",
                "--runtime",
                &unit,
                &format!("MemoryMax={target}M"),
            ])
            .output();
        // The worker can finish while systemd is processing the change.
        // Keep charging its old cap until it is reaped.
        if running.child.try_wait()?.is_some() {
            return Ok(());
        }
        let (actual, used) = match group_memory(directory, false) {
            Ok(memory) => memory,
            Err(error)
                if error
                    .downcast_ref::<std::io::Error>()
                    .is_some_and(|e| e.kind() == std::io::ErrorKind::NotFound) =>
            {
                return Ok(())
            }
            Err(error) => return Err(error),
        };
        ensure!(
            actual <= old.max(target),
            "unexpected planner scope limit of {actual} MiB"
        );
        running.spec.mib = actual;
        if actual == target {
            eprintln!(
                "{}",
                serde_json::json!({"event": "plan_lease", "previous_mib": old, "memory_mib": target, "working_set_mib": used})
            );
            self.publish(actual, LeaseState::Granted)?;
            return Ok(());
        }
        match output {
            Ok(result) => eprintln!(
                "cannot resize planner scope {unit}: {}",
                String::from_utf8_lossy(&result.stderr).trim()
            ),
            Err(error) => eprintln!("cannot resize planner scope {unit}: {error}"),
        }
        // If live resizing is unavailable, the old (or smaller) hard cap
        // still protects the machine. Unpark the planner at that limit.
        self.publish(actual, LeaseState::Fixed)
    }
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

impl Drop for PlannerScope {
    fn drop(&mut self) {
        if let Some(file) = &self.replay {
            let _ = fs::remove_file(file);
        }
        let _ = fs::remove_file(&self.file);
    }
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
    planning_threads: usize,
    weighted: bool,
}

impl Machine {
    fn new(scopes: &Scopes<'_>) -> Result<Self> {
        let cores = thread::available_parallelism().map_or(1, usize::from);
        let cores = override_value::<usize>("RAYON_NUM_THREADS")?
            .unwrap_or(cores)
            .min(cores);
        let mib = scopes.worker_capacity_mib("MemAvailable:")?;
        let (default_slots, preferred) = default_threads(cores, mib);
        let slots = override_value::<usize>("VLEAN_CPU_SLOTS")?;
        let weighted = slots.is_none() && mib >= 16_384 && cores >= 4;
        let threads = slots
            .map(|slots| slots.min(cores.saturating_add(cores / 4)))
            .unwrap_or(default_slots);
        let jobs = override_value::<usize>("VLEAN_JOBS")?.unwrap_or(threads);
        let planning_threads = WorkerLimit::from_env()?
            .requested
            .min((cores * 3 / 8).max(1));
        Ok(Self {
            mib,
            recording_mib: mib
                .min(override_value::<u64>("VLEAN_RECORD_MEMORY_MIB")?.unwrap_or(u64::MAX)),
            threads,
            cores,
            jobs,
            planning_threads,
            kernel_threads: override_value::<usize>("VLEAN_KERNEL_THREADS")?.unwrap_or(preferred),
            recursive_threads: override_value::<usize>("VLEAN_RECURSION_THREADS")?
                .unwrap_or(preferred),
            weighted,
        })
    }

    fn publication_threads(&self, budget: Budget) -> Option<usize> {
        let spare = self
            .cores
            .min(self.threads)
            .saturating_sub(self.planning_threads);
        (self.jobs >= 2
            && spare >= 2
            && self.mib.saturating_sub(self.ordinary_planning_max(budget)) >= PUBLICATION_MIB)
            .then(|| spare.min(self.cores.div_ceil(4)))
    }

    fn repair_mib(&self, job: &super::BatchJob) -> Result<u64> {
        if job.needs_extended_repair() {
            Ok(self.recording_mib)
        } else {
            Ok(job.effective_budget()?.memory_mib.min(self.mib))
        }
    }

    fn recorder_pool_mib(&self, budget: Budget) -> u64 {
        super::COORDINATOR_MIB.saturating_add(
            crate::select::typical_recording_mib(budget)
                .saturating_mul(self.planning_threads as u64),
        )
    }

    fn planning_floor(&self, budget: Budget, kernel_cap: u64) -> u64 {
        // A wide pool retains shared pages even after active workers finish.
        // Protect up to an eighth of the machine from proof reservations,
        // without taking away the room needed for a full kernel.
        let protected = self
            .recorder_pool_mib(budget)
            .min(self.mib / 8)
            .min(self.mib.saturating_sub(kernel_cap));
        crate::select::streaming_planner_floor(budget)
            .max(protected)
            .min(self.planning_mib(budget))
    }

    fn planning_mib(&self, budget: Budget) -> u64 {
        // Keep the small-host allowance. On larger machines fund ordinary
        // recorders together, leaving at least two thirds for early proofs
        // when growing beyond that allowance.
        let initial = 25_600.min(budget.memory_mib);
        initial
            .max(self.recorder_pool_mib(budget).min(self.mib / 3))
            .min(self.recording_mib)
    }

    fn ordinary_planning_max(&self, budget: Budget) -> u64 {
        budget
            .memory_mib
            .min(self.recording_mib)
            .max(self.planning_mib(budget))
    }

    fn want(&self, kind: &str) -> usize {
        match kind {
            "plan" | "recover-plan" => self.planning_threads,
            "kernel" | conditional::STAGE => self.kernel_threads,
            "link" | "early-join" | "join" => self.recursive_threads,
            _ => 1,
        }
        .min(self.cores)
        .min(self.threads)
    }

    fn minimum(&self, work: &Work) -> usize {
        let wanted = self.preferred(work);
        match work.key.0 {
            "kernel" | conditional::STAGE | "link" | "early-join" | "join" => {
                (wanted * 2).div_ceil(3)
            }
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

    fn cpu_charge(&self, kind: &str, threads: usize, proving: bool, width: Option<usize>) -> usize {
        let nominal = threads * CPU_SCALE;
        if !self.weighted {
            return nominal;
        }
        match kind {
            "plan" | "recover-plan" => (width.unwrap_or(0) + 1).min(threads) * CPU_SCALE,
            "kernel" | conditional::STAGE if !proving => nominal.min(1500),
            "kernel" | conditional::STAGE => threads * 650,
            "link" => threads * 820,
            "early-join" | "join" => threads * 780,
            _ => nominal,
        }
    }

    fn need(&self, work: &Work, threads: usize, proving: bool) -> Resources {
        Resources {
            mib: work.mib,
            threads,
            cpu: self.cpu_charge(work.key.0, threads, proving, None),
            jobs: usize::from(!matches!(work.key.0, "plan" | "recover-plan")),
        }
    }

    fn minimum_need(&self, work: &Work) -> Resources {
        self.need(work, self.minimum(work), work.retry)
    }

    fn shared_width(&self, work: &Work, grant: Resources, ready: usize, streaming: bool) -> usize {
        // Rayon pools cannot grow after launch. Lend idle CPU to the last
        // wave, but bound the loan while more work can still arrive.
        let preferred = self.preferred(work);
        let spare = (grant.cpu / CPU_SCALE).min(self.cores);
        let fair = spare.div_ceil(ready + usize::from(streaming));
        let loan = if streaming {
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

pub(crate) fn kernel_mib(rows: u64, fit_mib: u64, gkr_leaves: u64) -> u64 {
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

pub(crate) fn link_mib() -> u64 {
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

enum ConditionalState {
    Pending,
    Running,
    Verified,
    Placed(Id),
    Abandoned,
}

struct Conditional {
    job: conditional::Descriptor,
    staged: conditional::Staged,
    state: ConditionalState,
}

impl Conditional {
    fn matches(&self, run: &Path, placed: &super::BatchJob) -> bool {
        self.job.matches_batch(run, placed) && self.staged.matches_witness(run, placed)
    }
}

struct ConditionalQueue {
    staged: BTreeMap<usize, Conditional>,
    placed: BTreeSet<String>,
    next_ticket: usize,
    send: mpsc::SyncSender<conditional::Offer>,
    offers: mpsc::Receiver<conditional::Offer>,
}

impl Default for ConditionalQueue {
    fn default() -> Self {
        let (send, offers) = mpsc::sync_channel(conditional::SLOTS);
        Self {
            staged: BTreeMap::new(),
            placed: BTreeSet::new(),
            next_ticket: 0,
            send,
            offers,
        }
    }
}

struct Queue<'a> {
    scopes: &'a Scopes<'a>,
    publication: Resources,
    budget: Budget,
    layout: Option<LayoutPolicy>,
    layout_capacity_mib: u64,
    machine: Machine,
    active: Vec<Running>,
    pending: Vec<Work>,
    done: BTreeSet<Key>,
    batches: Vec<BatchReady>,
    checkpoint: Option<StreamReplay>,
    conditional: ConditionalQueue,
    previews: Vec<Statement>,
    preview_ids: Vec<Id>,
    depth: BTreeMap<Key, usize>,
    failed: BTreeMap<usize, eyre::Report>,
    planner: Option<Key>,
    planner_scope: Option<PlannerScope>,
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

fn conditional_event(state: &str, ticket: usize, batch: Option<usize>) {
    eprintln!(
        "{}",
        serde_json::json!({"event": "conditional_kernel", "state": state, "ticket": ticket, "batch": batch})
    );
}

fn adopt_conditional(
    entry: &Conditional,
    run: &Path,
    batch: &super::BatchJob,
    ticket: usize,
) -> bool {
    match entry.staged.adopt(run, batch) {
        Ok(()) => {
            conditional_event("adopted", ticket, Some(batch.index));
            true
        }
        Err(error) => {
            eprintln!("conditional kernel {ticket} adoption failed: {error:#}");
            false
        }
    }
}

impl Drop for Queue<'_> {
    fn drop(&mut self) {
        self.stop_active();
    }
}

impl<'a> Queue<'a> {
    fn new(
        scopes: &'a Scopes<'a>,
        machine: Machine,
        budget: Budget,
        layout: Option<LayoutPolicy>,
        planner: Option<Key>,
        partial: bool,
        checkpoint: Option<StreamReplay>,
    ) -> Self {
        let (out, events) = mpsc::channel();
        let start = Instant::now();
        Self {
            scopes,
            publication: Resources::default(),
            budget,
            layout,
            layout_capacity_mib: machine.mib,
            machine,
            active: vec![],
            pending: vec![],
            done: BTreeSet::new(),
            batches: vec![],
            checkpoint,
            conditional: ConditionalQueue::default(),
            previews: vec![],
            preview_ids: vec![],
            depth: BTreeMap::new(),
            failed: BTreeMap::new(),
            planner,
            planner_scope: None,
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
        }
    }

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

    fn receive_offers(&mut self) {
        for _ in 0..conditional::SLOTS {
            let Ok(offer) = self.conditional.offers.try_recv() else {
                break;
            };
            if let Err(error) = self.offer_kernel(offer) {
                eprintln!("conditional kernel offer discarded: {error:#}");
            }
        }
    }

    fn offer_kernel(&mut self, offer: conditional::Offer) -> Result<()> {
        let q = &mut self.conditional;
        if self.planner != Some(("plan", 0))
            || self.partial
            || !offer.job.uses_layout(self.budget, self.layout)
            || q.placed.contains(&offer.job.key)
            || q.staged
                .values()
                .any(|entry| entry.job.key == offer.job.key)
            || !conditional::scratch_matches(self.scopes.run, q.staged.len())
        {
            return Ok(());
        }
        if q.staged.len() >= conditional::SLOTS {
            return Ok(());
        }
        if self.layout.is_none() {
            let bytes: u64 = q
                .staged
                .values()
                .map(|entry| entry.job.legacy_reservation())
                .sum();
            if !conditional::legacy_headroom(self.scopes.run)
                || bytes.saturating_add(offer.job.legacy_reservation())
                    > conditional::LEGACY_STAGED_BYTES
            {
                return Ok(());
            }
        }
        let fit = Budget::padded_mib(offer.job.shape.padded_cells);
        let budget = offer.job.effective_budget()?;
        let limit = budget.memory_mib.min(self.machine.mib);
        let grant =
            kernel_mib(offer.job.rows, fit, offer.job.shape.gkr_leaves).min(budget.memory_mib);
        if self.layout.is_some() && grant > self.machine.mib {
            return Ok(());
        }
        let ticket = q.next_ticket;
        let Some(staged) = offer.stage(self.scopes.run, ticket)? else {
            return Ok(());
        };
        q.next_ticket += 1;
        let mut work = Work::new(
            (conditional::STAGE, ticket),
            grant,
            limit,
            vec![staged.id.clone()],
            vec![],
        );
        work.tier = offer.job.tier;
        self.pending.push(work);
        q.staged.insert(
            ticket,
            Conditional {
                job: offer.job,
                staged,
                state: ConditionalState::Pending,
            },
        );
        Ok(())
    }

    fn bind_kernel(&mut self, descriptor: &super::BatchJob, id: &Id, kernel: &mut Work) -> bool {
        let q = &mut self.conditional;
        let Some((&ticket, entry)) = q.staged.iter_mut().find(|(_, entry)| {
            entry.job.key == descriptor.key
                && matches!(
                    entry.state,
                    ConditionalState::Pending
                        | ConditionalState::Running
                        | ConditionalState::Verified
                )
        }) else {
            return false;
        };

        // Placed work takes priority over an unstarted offer. A running
        // exact match owns the attempt until success or ordinary fallback.
        let key = (conditional::STAGE, ticket);
        if matches!(entry.state, ConditionalState::Pending) {
            self.pending.retain(|work| work.key != key);
        } else if kernel.depends.is_empty() && entry.matches(self.scopes.run, descriptor) {
            if matches!(entry.state, ConditionalState::Running) {
                entry.state = ConditionalState::Placed(id.clone());
                kernel.depends.push(key);
                conditional_event("bound", ticket, Some(descriptor.index));
                return false;
            }
            let adopted = adopt_conditional(entry, self.scopes.run, descriptor, ticket);
            q.staged.remove(&ticket);
            return adopted;
        } else if let Some(job) = self.active.iter_mut().find(|job| job.spec.key == key) {
            conditional_event("placement_changed", ticket, Some(descriptor.index));
            job.child.cancel();
            entry.state = ConditionalState::Abandoned;
            return false;
        }
        q.staged.remove(&ticket);
        conditional_event("orphaned", ticket, None);
        false
    }

    fn complete_conditional(&mut self, ticket: usize, status: ExitStatus, attempt_mib: u64) {
        let q = &mut self.conditional;
        let entry = q
            .staged
            .get_mut(&ticket)
            .expect("conditional worker has a reservation");
        if status.success() && matches!(entry.state, ConditionalState::Running) {
            entry.state = ConditionalState::Verified;
            conditional_event("verified", ticket, None);
            return;
        }
        let key = (conditional::STAGE, ticket);
        if let ConditionalState::Placed(id) = &entry.state {
            let position = self
                .pending
                .iter()
                .position(|work| work.depends.contains(&key))
                .expect("placed kernel waits for its conditional attempt");
            let adopted = status.success()
                && id
                    .read::<super::BatchJob>(self.scopes.run)
                    .is_ok_and(|descriptor| {
                        entry.matches(self.scopes.run, &descriptor)
                            && adopt_conditional(entry, self.scopes.run, &descriptor, ticket)
                    });
            if adopted {
                let work = self.pending.swap_remove(position);
                self.done.insert(work.key);
                self.proved_rows += work.singleton_rows;
            } else {
                let work = &mut self.pending[position];
                work.depends.retain(|k| *k != key);
                if status.code() == Some(i32::from(SCOPE_OOM_EXIT))
                    && !work.retry_after_oom(attempt_mib, self.machine.mib)
                    && work.tier.is_some()
                {
                    let error = exhausted_kernel_grant(work.key.1, attempt_mib);
                    eprintln!("{error}");
                    self.failed.insert(work.key.1, error);
                }
                conditional_event("fallback", ticket, Some(work.key.1));
            }
        } else {
            conditional_event("orphaned", ticket, None);
        }
        q.staged.remove(&ticket);
    }

    fn cancel_unplaced(&mut self) {
        for job in &mut self.active {
            if job.spec.key.0 == conditional::STAGE {
                let entry = self.conditional.staged.get_mut(&job.spec.key.1).unwrap();
                if matches!(entry.state, ConditionalState::Running) {
                    conditional_event("cancelled", job.spec.key.1, None);
                    job.child.cancel();
                    entry.state = ConditionalState::Abandoned;
                }
            }
        }
    }

    fn retire_unplaced(&mut self) {
        self.cancel_unplaced();
        self.conditional.placed.clear();
        self.conditional.staged.retain(|&ticket, entry| {
            if matches!(
                entry.state,
                ConditionalState::Pending | ConditionalState::Verified
            ) {
                let key = (conditional::STAGE, ticket);
                self.pending.retain(|work| work.key != key);
                conditional_event("orphaned", ticket, None);
                false
            } else {
                true
            }
        });
    }

    fn batch(&mut self, b: BatchReady, repair: Option<Key>, missing: bool) -> Result<()> {
        ensure!(
            b.index == self.batches.len(),
            "out-of-order batch publication {}",
            b.index
        );
        let key = ("kernel", b.index);
        let id = Id(b.job.clone());
        let descriptor: super::BatchJob = id.read(self.scopes.run)?;
        let budget = descriptor.check_layout(self.budget, self.layout)?;
        ensure!(
            descriptor.index == b.index
                && descriptor.rows == b.rows
                && descriptor.estimate_mib == b.estimate_mib
                && descriptor.kernel_shape == b.kernel_shape
                && b.kernel_shape.is_none_or(|shape| {
                    shape.gkr_leaves.is_power_of_two()
                        && Budget::padded_mib(shape.padded_cells) == b.estimate_mib
                }),
            "invalid batch cost for job {}",
            b.index
        );
        let grant = kernel_mib(
            b.rows,
            b.estimate_mib,
            b.kernel_shape.map_or(0, |shape| shape.gkr_leaves),
        )
        .min(budget.memory_mib);
        let promoted = matches!(
            descriptor.tier,
            Some(LayoutTier::Intermediate | LayoutTier::Ceiling)
        );
        let capacity = if promoted {
            self.layout_capacity_mib
        } else {
            self.machine.mib
        };
        ensure!(
            !promoted || grant <= capacity,
            "batch {} needs a {grant} MiB K grant but this host allows {capacity} MiB for workers; use a different host or create a fresh plan",
            b.index,
        );
        if let Some(checkpoint) = &mut self.checkpoint {
            checkpoint.record(self.scopes.run, b.index, &id);
        }
        let mut dependencies = repair.into_iter().collect::<Vec<_>>();
        if missing {
            let repair = ("certificate", b.index);
            let limit = self.machine.repair_mib(&descriptor)?;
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
            grant,
            budget.memory_mib.min(capacity),
            vec![id.clone()],
            dependencies,
        );
        kernel.tier = descriptor.tier;
        kernel.batch_mib = Some(b.estimate_mib);
        kernel.singleton_rows = b.singleton_rows;
        kernel.repair = Some(id.clone());
        if self.planner == Some(("plan", 0)) && !self.partial {
            self.conditional.placed.insert(descriptor.key.clone());
        }
        if self.bind_kernel(&descriptor, &id, &mut kernel) {
            self.done.insert(key);
            self.proved_rows += kernel.singleton_rows;
        } else {
            self.pending.push(kernel);
        }
        self.pending.push(Work::new(
            ("link", b.index),
            link_mib(),
            RECURSION_CAP.min(self.machine.mib),
            vec![id],
            vec![key],
        ));
        self.batches.push(b);
        Ok(())
    }

    fn plan(&mut self, plan: &StoredPlan, streamed: bool) -> Result<()> {
        plan.validate()?;
        ensure!(
            plan.budget == self.budget && plan.layout == self.layout,
            "plan policy differs from the run binding"
        );
        if streamed {
            ensure!(
                self.batches.len() == plan.batches.len(),
                "planner did not publish every batch"
            );
            for b in &self.batches {
                ensure!(
                    plan.jobs.batches[b.index].0 == b.job,
                    "published descriptor differs at batch {}",
                    b.index
                );
                let info = &plan.batches[b.index];
                ensure!(
                    info.rows == b.rows
                        && info.estimate_mib == b.estimate_mib
                        && info.kernel_shape == b.kernel_shape,
                    "published batch cost differs at batch {}",
                    b.index
                );
            }
        } else {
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
                        None => certificates::matches_check(
                            &p,
                            plan.budget.rows,
                            binding,
                            plan.layout.map(|_| b.rows),
                        ),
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
                let limit = LayoutPolicy::ordinary(self.layout, self.budget)
                    .memory_mib
                    .min(self.machine.mib);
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
                let singleton_rows = (u128::from(b.rows)
                    * u128::from(plan.estimated_singleton_rows)
                    / packed.max(1)) as u64;
                self.batch(
                    BatchReady {
                        index: i,
                        job: plan.jobs.batches[i].0.clone(),
                        certificate_ready: !missing.contains(&i),
                        last_input: i + 1 == plan.batches.len(),
                        rows: b.rows,
                        estimate_mib: b.estimate_mib,
                        kernel_shape: b.kernel_shape,
                        singleton_rows,
                        units: b.units.clone(),
                    },
                    bulk.filter(|_| missing.contains(&i)),
                    bulk.is_none() && missing.contains(&i),
                )?;
            }
        }
        let node_key = |i: usize| match plan.nodes[i].batch {
            Some(b) => ("link", b),
            None => ("join", i),
        };
        let statements: BTreeSet<_> = plan
            .nodes
            .iter()
            .filter(|n| n.layer != 0)
            .map(|n| (n.layer, n.before, n.after))
            .collect();
        ensure!(
            self.previews.iter().all(|s| statements.contains(s)),
            "early join differs from canonical plan"
        );
        let previews: BTreeMap<_, _> = self
            .previews
            .iter()
            .copied()
            .enumerate()
            .map(|(i, s)| (s, i))
            .collect();
        let mut depth = vec![0; plan.nodes.len()];
        for (i, node) in plan.nodes.iter().enumerate().rev() {
            for &child in &node.children {
                depth[child] = depth[child].max(depth[i] + 1);
            }
            self.depth.insert(node_key(i), depth[i]);
            if let Some(b) = node.batch {
                self.depth.insert(("kernel", b), depth[i] + 1);
            } else if let Some(&j) = previews.get(&(node.layer, node.before, node.after)) {
                self.depth.insert(("early-join", j), depth[i]);
            }
        }
        for (i, node) in plan.nodes.iter().enumerate().filter(|(_, n)| n.layer != 0) {
            let preview = previews.get(&(node.layer, node.before, node.after));
            let mib = if preview.is_some() {
                1024
            } else {
                join_mib(&plan.jobs.joins[&i].read(self.scopes.run)?)
            };
            let mut depends: Vec<_> = node.children.iter().map(|&i| node_key(i)).collect();
            depends.extend(preview.map(|&i| ("early-join", i)));
            let mut work = Work::new(
                ("join", i),
                mib,
                RECURSION_CAP.min(self.machine.mib),
                vec![plan.jobs.joins[&i].clone()],
                depends,
            );
            work.preview = preview.map(|_| (node.layer, node.before, node.after));
            self.pending.push(work);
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
        if self.planner == Some(spec.key) {
            let mut control = PlannerScope::new(
                self.scopes.run,
                &unit,
                spec.mib,
                self.machine.planning_floor(
                    LayoutPolicy::ordinary(self.layout, self.budget),
                    self.budget.memory_mib,
                ),
            )?;
            if self.partial {
                cmd.env("VLEAN_PLAN_IN_ORDER", "1");
            } else {
                let mut ids: Vec<_> = self.batches.iter().map(|b| b.job.as_str()).collect();
                if let Some(checkpoint) = &self.checkpoint {
                    ids.extend(
                        checkpoint
                            .expected
                            .iter()
                            .skip(ids.len())
                            .map(|id| id.0.as_str()),
                    );
                }
                control.replay(&ids, &mut cmd)?;
            }
            cmd.env("VLEAN_STREAM_PLAN", "1")
                .env("VLEAN_PLAN_WORKERS", threads.to_string())
                .env(LEASE_ENV, &control.file)
                .env(MAX_ENV, self.machine.recording_mib.to_string())
                .env(KERNEL_MACHINE_MIB_ENV, self.layout_capacity_mib.to_string());
            self.planner_scope = Some(control);
        }
        check_interrupted()?;
        let started = Instant::now();
        let child = ScopedChild::spawn(&mut cmd, unit.clone())?;
        let mut job = Running {
            spec,
            child,
            threads,
            proving: false,
            recorder_width: None,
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
        let offers = (kind == "plan" && !self.partial).then(|| self.conditional.send.clone());
        job.stdout = Some(
            thread::Builder::new()
                .spawn(move || relay(out, &send, true, kind, &out_unit, offers))?,
        );
        let send = self.out.clone();
        job.stderr = Some(
            thread::Builder::new().spawn(move || relay(err, &send, false, kind, &unit, None))?,
        );
        eprintln!("{{\"event\":\"job_start\",\"stage\":\"{kind}\",\"index\":{i},\"memory_mib\":{},\"threads\":{threads},\"seconds\":{}}}", job.spec.mib, self.start.elapsed().as_secs_f64());
        if matches!(kind, "kernel" | "link" | "join" | conditional::STAGE) && self.proving.is_none()
        {
            self.proving = Some(started);
        }
        if kind == conditional::STAGE {
            self.conditional.staged.get_mut(&i).unwrap().state = ConditionalState::Running;
        }
        self.active.push(job);
        Ok(())
    }

    fn receive(&mut self, event: Event) -> Result<()> {
        match event {
            Event::Batch(mut b) => {
                if let Some(previous) = self.batches.get(b.index) {
                    // The ordered checkpoint is replayed after a planner
                    // restart. Availability may change while a repair runs.
                    b.certificate_ready = previous.certificate_ready;
                    // Refusals outside the prefix may be rediscovered later.
                    // This hint controls admission only, not the statement.
                    b.last_input = previous.last_input;
                    ensure!(
                        &b == previous,
                        "restarted planner changed batch {}",
                        b.index
                    );
                    return Ok(());
                }
                if self
                    .checkpoint
                    .as_ref()
                    .and_then(|c| c.expected.get(b.index))
                    .is_some_and(|expected| b.job != expected.0)
                {
                    return Err(eyre!("published descriptor differs at batch {}", b.index))
                        .wrap_err(ReplayMismatch);
                }
                let missing = !b.certificate_ready;
                self.batch(b, None, missing)?;
            }
            Event::Join(ready) => {
                if let Some(previous) = self.preview_ids.get(ready.index) {
                    ensure!(
                        previous == &ready.job,
                        "restarted planner changed early join {}",
                        ready.index
                    );
                    return Ok(());
                }
                let join: super::JoinJob = ready.job.read(self.scopes.run)?;
                ensure!(
                    ready.index == self.previews.len() && ready.index == join.index,
                    "out-of-order early join"
                );
                let mut depends = Vec::new();
                let mib = join_mib(&join);
                for child in join.children {
                    if child.layer == 0 {
                        ensure!(child.index < self.batches.len(), "early join link missing");
                        depends.push(("link", child.index));
                    } else {
                        ensure!(
                            self.previews.get(child.index).is_some_and(|s| Some(*s)
                                == child.preview_before.map(|before| (
                                    child.layer,
                                    before,
                                    child.after
                                ))),
                            "early join child differs"
                        );
                        depends.push(("early-join", child.index));
                    }
                }
                self.previews.push((join.layer, join.before, join.after));
                self.preview_ids.push(ready.job.clone());
                self.pending.push(Work::new(
                    ("early-join", ready.index),
                    mib,
                    RECURSION_CAP.min(self.machine.mib),
                    vec![ready.job],
                    depends,
                ));
            }
            Event::PlannerScope(path) => {
                if let Some(control) = &mut self.planner_scope {
                    let unit = self
                        .active
                        .iter()
                        .find(|job| self.planner == Some(job.spec.key))
                        .and_then(|job| job.child.unit.as_deref());
                    // A finishing planner may be removed before its last
                    // stdout events are relayed.
                    if let Some(unit) = unit {
                        ensure!(
                            path.starts_with("/sys/fs/cgroup")
                                && path.file_name().is_some_and(|n| n == unit),
                            "planner reported a different memory scope"
                        );
                        control.directory = Some(path);
                    }
                }
            }
            Event::PlannerReady(generation, quiescent) => {
                if let Some(control) = &mut self.planner_scope {
                    if generation == control.lease.generation {
                        control.acknowledgement =
                            Some(quiescent || control.acknowledgement == Some(true));
                    }
                }
            }
            Event::PlannerNeed(mib) => {
                if let Some(control) = &mut self.planner_scope {
                    // The single planner stream reports current demand in order.
                    control.need = mib;
                }
            }
            Event::PlannerRelease(mib) => {
                if let Some(control) = &mut self.planner_scope {
                    if control.need == mib {
                        control.need = 0;
                    }
                }
            }
            Event::PlannerWidth(unit, width) => {
                if let Some(job) = self
                    .active
                    .iter_mut()
                    .find(|job| job.child.unit.as_deref() == Some(&unit))
                {
                    job.recorder_width = Some(width.min(job.threads));
                }
            }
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

    fn complete(&mut self, i: usize, status: ExitStatus, timings: &mut RunTimings) -> Result<bool> {
        let mut job = self.active.swap_remove(i);
        let (kind, idx) = job.spec.key;
        if let Some((_, blockers)) = &mut self.retry_wait {
            blockers.remove(&job.spec.key);
        }
        job.child.stop_if_cancelled();
        let (diagnostic, report) = job.reports()?;
        // The relay is now joined. Every publication that preceded this
        // planner's exit is in the queue before we load the final index.
        if self.planner == Some(job.spec.key) {
            while let Ok(event) = self.events.try_recv() {
                self.receive(event)?;
            }
            self.planner_scope.take();
        }
        let summary = timings
            .jobs
            .entry(if kind == "early-join" { "join" } else { kind })
            .or_default();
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
        if kind == conditional::STAGE {
            self.complete_conditional(idx, status, job.spec.mib);
            return Ok(false);
        }
        if let Some(target) = job.kernel_promotion {
            // A certificate repair also needs the normal proving cap when
            // it requeues this job, even if the trace did not start.
            job.spec.mib = target;
            if job.cancel_promotion || status.code() == Some(i32::from(SCOPE_OOM_EXIT)) {
                job.spec.no_staging = true;
                eprintln!("retrying {kind} worker {idx} without staging in a {target} MiB scope");
                self.pending.push(job.spec.clone_for_queue());
                return Ok(false);
            }
        }
        if status.code() == Some(i32::from(SCOPE_OOM_EXIT))
            && job.spec.retry_after_oom(job.spec.mib, self.machine.mib)
        {
            eprintln!(
                "retrying {kind} worker {idx} in a {} MiB scope",
                job.spec.mib
            );
            self.pending.push(job.spec.clone_for_queue());
            return Ok(false);
        }
        if kind == "kernel"
            && self.layout.is_some()
            && status.code() == Some(i32::from(SCOPE_OOM_EXIT))
        {
            let error = exhausted_kernel_grant(idx, job.spec.mib);
            eprintln!("{error}");
            self.failed.insert(idx, error);
            return Ok(false);
        }
        let result = check_worker_status(kind, idx, status, &diagnostic);
        if let Err(error) = result {
            if kind == "certificates" {
                eprintln!("retrying certificates in per-batch scopes after {error:#}");
                let binding = certificates::binding(self.scopes.run)?;
                for id in &job.spec.ids {
                    let batch: super::BatchJob = id.read(self.scopes.run)?;
                    let path = batch.certificate_path(self.scopes.run);
                    if certificates::matches_check(
                        &path,
                        batch.effective_budget()?.rows,
                        binding,
                        batch.expected_rows(),
                    ) {
                        continue;
                    }
                    let key = ("certificate", batch.index);
                    self.pending.push(Work::new(
                        key,
                        certificate_mib(batch.rows),
                        self.machine.repair_mib(&batch)?,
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
                return Ok(false);
            }
            if kind == "kernel" && status.code() == Some(i32::from(CERTIFICATE_FAILURE_EXIT)) {
                if let Some(id) = job.spec.repair.take() {
                    let repair = ("certificate", idx);
                    let descriptor: super::BatchJob = id.read(self.scopes.run)?;
                    self.done.remove(&repair);
                    self.pending.push(Work::new(
                        repair,
                        certificate_mib(descriptor.rows),
                        self.machine.repair_mib(&descriptor)?,
                        vec![id],
                        vec![],
                    ));
                    if !job.spec.depends.contains(&repair) {
                        job.spec.depends.push(repair);
                    }
                    self.pending.push(job.spec.clone_for_queue());
                    return Ok(false);
                }
            }
            if self.partial && error.is::<KernelFailure>() {
                self.failed.insert(idx, error);
                return Ok(false);
            }
            if error.is::<KernelFailure>() {
                return Err(error).wrap_err_with(|| {
                    format!(
                        "batch {:?} failed; --partial isolates the failing declaration",
                        self.batches[idx].units
                    )
                });
            }
            return Err(error);
        }
        self.done.insert(job.spec.key);
        self.proved_rows += job.spec.singleton_rows;
        Ok(self.planner == Some(job.spec.key))
    }

    fn charge(&self, job: &Running) -> Resources {
        let phase = job.proving || job.spec.retry;
        Resources {
            cpu: self
                .machine
                .cpu_charge(job.spec.key.0, job.threads, phase, job.recorder_width),
            ..self.machine.need(&job.spec, job.threads, phase)
        }
    }

    fn resources(&self) -> Resources {
        self.active
            .iter()
            .fold(self.publication, |used, job| used.add(self.charge(job)))
    }

    fn conditional_state(&self, job: &Running) -> Option<&ConditionalState> {
        (job.spec.key.0 == conditional::STAGE)
            .then(|| &self.conditional.staged[&job.spec.key.1].state)
    }

    // Subtract workers before clamping free capacity. CPU can already
    // be overcommitted when recorders wake or kernels start proving.
    fn used_after_conditional_drain(&self, abandoned_only: bool) -> Resources {
        self.active.iter().fold(self.publication, |used, job| {
            match self.conditional_state(job) {
                Some(ConditionalState::Abandoned) => used,
                Some(ConditionalState::Running) if !abandoned_only => used,
                _ => used.add(self.charge(job)),
            }
        })
    }

    fn after_conditional_drain(&self) -> Resources {
        self.machine
            .capacity()
            .remaining(self.used_after_conditional_drain(false))
    }

    /// Cancel enough unplaced workers to meet a need that fits after draining.
    /// Placed workers keep their reservations.
    fn drain_conditional(&mut self, need: Resources) {
        let capacity = self.machine.capacity();
        let mut used = self.used_after_conditional_drain(true);
        if capacity.remaining(used).blocked_by(need).is_none() {
            return;
        }
        let mut running: Vec<_> = self
            .active
            .iter()
            .enumerate()
            .filter(|(_, job)| {
                matches!(self.conditional_state(job), Some(ConditionalState::Running))
            })
            .map(|(i, job)| (i, self.charge(job)))
            .collect();
        running.sort_by_key(|(_, charge)| Reverse(charge.mib));
        for (i, charge) in running {
            let job = &mut self.active[i];
            let ticket = job.spec.key.1;
            conditional_event("cancelled", ticket, None);
            job.child.cancel();
            self.conditional.staged.get_mut(&ticket).unwrap().state = ConditionalState::Abandoned;
            used = used.remaining(charge);
            if capacity.remaining(used).blocked_by(need).is_none() {
                break;
            }
        }
    }

    /// There is at most one pre-proving kernel scope. It fits at its full
    /// reservation beside the current planner lease once other jobs exit.
    /// Do not change that lease or refill the queue until promotion resolves.
    fn promote_kernel(&mut self) -> Result<bool> {
        let free = self.machine.capacity().remaining(self.resources());
        let Some(i) = self
            .active
            .iter()
            .position(|job| job.kernel_promotion.is_some())
        else {
            return Ok(false);
        };
        let job = &self.active[i];
        let target = job.kernel_promotion.unwrap();
        if job.cancel_promotion || !job.proving {
            return Ok(true);
        }
        let extra = target - job.spec.mib;
        if extra > free.mib {
            if extra <= self.after_conditional_drain().mib {
                self.drain_conditional(Resources {
                    mib: extra,
                    ..Resources::default()
                });
            }
            return Ok(true);
        }
        let job = &mut self.active[i];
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
        let result = Command::new("systemctl")
            .args([
                "set-property",
                "--runtime",
                &unit,
                &format!("MemoryMax={target}M"),
            ])
            .output();
        let actual = group_memory(directory, false).ok().map(|(cap, _)| cap);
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

    /// Returns true while an ordered recorder waits for a larger hard cap.
    fn adjust_planner_memory(&mut self) -> Result<bool> {
        let Some(i) = self
            .active
            .iter()
            .position(|job| self.planner == Some(job.spec.key))
        else {
            return Ok(false);
        };
        let free = self.machine.capacity().remaining(self.resources());
        let after_conditional = self.after_conditional_drain();
        let Some(control) = &mut self.planner_scope else {
            return Ok(false);
        };
        if control.lease.state == LeaseState::Fixed || control.directory.is_none() {
            return Ok(false);
        }
        let plan = &mut self.active[i];
        let current = plan.spec.mib;
        let need = control.need.min(self.machine.recording_mib);
        match planner_demand(need, current, free.mib) {
            Demand::Drain => {
                // Supersede an outstanding shrink so ordinary recorders
                // can use the current hard limit while proofs drain.
                if control.lease.state == LeaseState::Shrinking {
                    control.publish(current, LeaseState::Granted)?;
                }
                self.cancel_unplaced();
                return Ok(true);
            }
            Demand::Grow(target) => {
                control.apply(plan, target)?;
                return Ok(false);
            }
            Demand::Hold => {
                if control.lease.state == LeaseState::Shrinking {
                    control.publish(current, LeaseState::Granted)?;
                }
                return Ok(false);
            }
            Demand::Idle => {}
        }
        let ordinary = LayoutPolicy::ordinary(self.layout, self.budget);
        let ordinary_max = self.machine.ordinary_planning_max(ordinary);
        let returning_extended_grant = current > ordinary_max;
        if control.lease.state == LeaseState::Shrinking {
            if let Some(quiescent) = control.acknowledgement {
                let directory = control.directory.as_ref().unwrap();
                let (_, used) = match group_memory(directory, quiescent && returning_extended_grant)
                {
                    Ok(memory) => memory,
                    Err(error)
                        if error
                            .downcast_ref::<std::io::Error>()
                            .is_some_and(|e| e.kind() == std::io::ErrorKind::NotFound) =>
                    {
                        return Ok(false)
                    }
                    Err(error) => return Err(error),
                };
                let target = control.lease.mib;
                if used + 512 <= target {
                    control.apply(plan, target)?;
                } else if quiescent {
                    // No recorder is active. The remainder is the importer,
                    // buffered data or cache, so choose a safe higher floor.
                    control.floor = control
                        .floor
                        .max((used + 512).min(current).min(ordinary_max));
                    control.publish(current, LeaseState::Granted)?;
                }
            }
            return Ok(false);
        }
        let failure = self
            .failed
            .first_key_value()
            .map_or(usize::MAX, |(&i, _)| i);
        let ready = |w: &&Work| {
            w.preview.is_none()
                && w.key.0 != conditional::STAGE
                && (failure == usize::MAX
                    || matches!(w.key.0, "kernel" | "certificate" | "link") && w.key.1 < failure)
                && w.depends.iter().all(|k| self.done.contains(k))
        };
        let mut waiting = self.pending.iter().filter(ready).peekable();
        if returning_extended_grant && control.changed.elapsed() < Duration::from_secs(2) {
            // A failed return can be retried after cache writeback without
            // permanently keeping an elevated floor or spinning on the lease.
            return Ok(false);
        }
        let release_target = ordinary_max.max(control.floor);
        let mut shrink = (current > release_target).then_some(release_target);
        // A large retry can require both a smaller planner lease and
        // reclaiming unplaced work. Request only the residual shrink.
        if after_conditional.jobs > 0 {
            let ready_mib = waiting
                .clone()
                .filter(|w| {
                    Resources {
                        mib: u64::MAX,
                        ..after_conditional
                    }
                    .blocked_by(self.machine.minimum_need(w))
                    .is_none()
                })
                .map(|w| w.mib);
            if let Some(target) =
                planner_target(current, after_conditional.mib, control.floor, ready_mib)
            {
                shrink = Some(shrink.map_or(target, |prior| prior.min(target)));
            }
        }
        if let Some(target) = shrink {
            control.publish(target, LeaseState::Shrinking)?;
            return Ok(false);
        }
        // When the proof queue is empty, restore the affordable pool in one
        // grant. Growing one worker every 15 s can leave a wide host idle for minutes.
        let target = (current + free.mib).min(self.machine.planning_mib(ordinary));
        if waiting.peek().is_none()
            && target >= current + 2048
            && control.changed.elapsed() >= Duration::from_secs(15)
        {
            control.apply(plan, target)?;
        }
        Ok(false)
    }

    fn ceiling_busy(&self) -> bool {
        self.active
            .iter()
            .any(|job| job.spec.tier == Some(LayoutTier::Ceiling))
    }

    fn admit(&mut self) -> Result<&'static str> {
        if !self.partial {
            if let Some((_, error)) = self.failed.pop_first() {
                return Err(error);
            }
        }
        loop {
            if self.promote_kernel()? {
                return Ok("kernel_promotion");
            }
            if self.adjust_planner_memory()? {
                return Ok("planner_growth");
            }
            let used = self.resources();
            let failure = self
                .failed
                .first_key_value()
                .map_or(usize::MAX, |(&i, _)| i);
            let ceiling_busy = self.ceiling_busy();
            let planner_key = self.planner;
            let allowed = |w: &Work| {
                Some(w.key) == planner_key
                    || failure == usize::MAX
                    || w.key.0 == "certificates"
                    || matches!(w.key.0, "kernel" | "certificate" | "link") && w.key.1 < failure
            };
            let done = &self.done;
            // The one-ceiling-kernel limit must not let an unplaced
            // attempt hold the slot ahead of a ready, placed kernel.
            if ceiling_busy
                && self.pending.iter().any(|work| {
                    work.key.0 == "kernel"
                        && work.tier == Some(LayoutTier::Ceiling)
                        && allowed(work)
                        && work.depends.iter().all(|key| done.contains(key))
                })
            {
                for job in &mut self.active {
                    if job.spec.key.0 != conditional::STAGE
                        || job.spec.tier != Some(LayoutTier::Ceiling)
                    {
                        continue;
                    }
                    let ticket = job.spec.key.1;
                    let entry = self.conditional.staged.get_mut(&ticket).unwrap();
                    if matches!(entry.state, ConditionalState::Running) {
                        conditional_event("cancelled", ticket, None);
                        job.child.cancel();
                        entry.state = ConditionalState::Abandoned;
                    }
                }
            }
            let ready = |w: &Work| {
                allowed(w)
                    && !(ceiling_busy && w.tier == Some(LayoutTier::Ceiling))
                    && w.depends.iter().all(|k| done.contains(k))
            };
            let now = Instant::now();
            for w in self.pending.iter_mut().filter(|w| ready(w)) {
                w.ready_since.get_or_insert(now);
            }
            if let Some(i) = self
                .pending
                .iter()
                .position(|w| w.preview.is_some() && ready(w))
            {
                let job = self.pending.swap_remove(i);
                let (layer, before, after) = job.preview.unwrap();
                super::adopt_preview(self.scopes.run, job.key.1, layer, before, after)?;
                let preview = job
                    .depends
                    .iter()
                    .find_map(|&(kind, index)| (kind == "early-join").then_some(index));
                eprintln!(
                    "{}",
                    serde_json::json!({"event": "join_adopted",
                        "index": job.key.1, "preview": preview, "seconds": self.start.elapsed().as_secs_f64()
                    })
                );
                self.done.insert(job.key);
                continue;
            }

            let kernel_running = self.active.iter().any(|w| w.spec.key.0 == "kernel");
            let recursive_cpu: usize = self
                .active
                .iter()
                .filter(|w| matches!(w.spec.key.0, "link" | "early-join" | "join"))
                .map(|w| self.charge(w).cpu)
                .sum();
            let capacity = self.machine.capacity();
            let free = capacity.remaining(used);
            let feed_recursion = kernel_running && recursive_cpu < capacity.cpu / 2;
            let depth = &self.depth;
            let priority = |w: &Work| {
                let kind = match w.key.0 {
                    "plan" | "recover-plan" => 0,
                    "kernel" if !feed_recursion => 1,
                    "link" | "early-join" | "join" if feed_recursion => 1,
                    "kernel" | "link" | "early-join" | "join" => 2,
                    _ => 3,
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
            let planner = self
                .active
                .iter()
                .find(|job| self.planner == Some(job.spec.key));
            let drained = planner.map_or(capacity, |job| capacity.remaining(self.charge(job)));
            let candidates = || {
                self.pending.iter().enumerate().filter(|(_, w)| {
                    w.key.0 != conditional::STAGE && w.preview.is_none() && ready(w)
                })
            };
            let retry = candidates()
                .filter(|(_, w)| {
                    w.retry && drained.blocked_by(self.machine.minimum_need(w)).is_none()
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
                            && w.needs_runway(self.machine.mib)
                            && w.ready_since
                                .is_some_and(|t| now.duration_since(t) >= Duration::from_secs(40))
                            && drained.blocked_by(self.machine.minimum_need(w)).is_none()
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
                if self.after_conditional_drain().blocked_by(minimum).is_none() {
                    self.drain_conditional(minimum);
                    return Ok("conditional_drain");
                }
                if self
                    .retry_wait
                    .as_ref()
                    .is_none_or(|(key, _)| *key != next.key)
                {
                    self.retry_wait = Some((
                        next.key,
                        self.active
                            .iter()
                            .filter(|job| self.planner != Some(job.spec.key))
                            .map(|job| job.spec.key)
                            .collect(),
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
                let reason = best.and_then(blocked);
                let after_conditional = self.after_conditional_drain();
                let reclaim = candidates()
                    .filter(|(_, work)| !work.retry)
                    .filter_map(|(_, work)| {
                        let need = self.machine.minimum_need(work);
                        (after_conditional.blocked_by(need).is_none()
                            && backfill.is_none_or(|(slack, _)| slack.blocked_by(need).is_none()))
                        .then(|| (priority(work), need))
                    })
                    .min_by_key(|(rank, _)| *rank)
                    .map(|(_, need)| need);
                if let Some(need) = reclaim {
                    self.drain_conditional(need);
                    return Ok("conditional_drain");
                }
                // Use a memory hole only when no unrestricted job fits and
                // one current proof can free the remaining promotion space.
                // Keep the planner lease fixed while this trace is held.
                let releasing = self
                    .active
                    .iter()
                    .filter(|job| self.planner != Some(job.spec.key))
                    .map(|job| job.spec.mib)
                    .max()
                    .unwrap_or(0);
                let shrink_pending = self
                    .planner_scope
                    .as_ref()
                    .is_some_and(|control| control.lease.state == LeaseState::Shrinking);
                let staged = if self.machine.weighted
                    && !shrink_pending
                    && !candidates().any(|(_, w)| w.retry)
                {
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
                                && drained.blocked_by(minimum).is_none())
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
                if let Some(reason) = reason {
                    return Ok(reason);
                }
                if candidates().any(|(_, work)| work.retry) {
                    return Ok("retry_runway");
                }
                if self.launch_conditional(free)? {
                    continue;
                }
                return Ok("dependencies");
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
            let parallel =
                |work: &Work| matches!(work.key.0, "kernel" | "join" | "early-join" | "link");
            let mut room = grant.remaining(self.machine.minimum_need(&spec));
            if parallel(&spec) {
                let mut candidates: Vec<_> = self
                    .pending
                    .iter()
                    .filter(|w| w.preview.is_none() && !w.retry && ready(w) && parallel(w))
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
                // The planner can still be writing its manifest when it
                // publishes the last physical batch. That kernel may run
                // for seconds with the Rayon width we choose here.
                let more_input = self.planner.is_some()
                    && !self.batches.last().is_some_and(|batch| batch.last_input);
                let streaming = more_input || (!self.active.is_empty() && waiting_kernels != 0);
                wanted = self.machine.shared_width(&spec, grant, share, streaming);
            }
            let min = self.machine.minimum_need(&spec);
            let threads = self.machine.fitting_threads(&spec, room.add(min), wanted);
            self.launch(spec, threads)?;
        }
    }

    fn launch_conditional(&mut self, mut free: Resources) -> Result<bool> {
        if self.planner != Some(("plan", 0))
            || self.planner_scope.as_ref().is_some_and(|control| {
                control.need > control.lease.mib || control.lease.state == LeaseState::Shrinking
            })
        {
            return Ok(false);
        }
        if let Some(control) = &self.planner_scope {
            let restore = self
                .machine
                .planning_mib(LayoutPolicy::ordinary(self.layout, self.budget))
                .saturating_sub(control.lease.mib);
            free.mib = free.mib.saturating_sub(restore);
        }
        let ceiling_busy = self.ceiling_busy();
        let Some(i) = self.pending.iter().position(|work| {
            work.key.0 == conditional::STAGE
                && !(ceiling_busy && work.tier == Some(LayoutTier::Ceiling))
                && free.blocked_by(self.machine.minimum_need(work)).is_none()
        }) else {
            return Ok(false);
        };
        if self.layout.is_none() && !conditional::legacy_headroom(self.scopes.run) {
            return Ok(false);
        }
        if !Disk::try_lock(self.scopes.run)
            .and_then(|disk| disk.can_launch())
            .unwrap_or(false)
        {
            return Ok(false);
        }
        let work = self.pending.swap_remove(i);
        let ticket = work.key.1;
        let threads = self
            .machine
            .fitting_threads(&work, free, self.machine.preferred(&work));
        if let Err(error) = self.launch(work, threads) {
            check_interrupted()?;
            eprintln!("conditional kernel {ticket} launch failed: {error:#}");
            self.conditional.staged.remove(&ticket);
            conditional_event("orphaned", ticket, None);
        }
        Ok(true)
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
            let storage = Disk::try_lock(self.scopes.run)
                .and_then(|disk| disk.totals())
                .ok();
            eprintln!(
                "{}",
                serde_json::json!({"event": "prove_progress",
                    "planned": self.batches.len(), "proved": count("kernel"), "links": count("link"), "joins": count("join"),
                    "conditional_kernels": self.conditional.staged.len(),
                    "conditional_reserved_bytes": storage.map(|(_, conditional)| conditional),
                    "speculative_reserved_bytes": storage.map(|(total, _)| total),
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
            preview: self.preview,
            ready_since: None,
            no_staging: self.no_staging,
            tier: self.tier,
        }
    }
}

impl Scopes<'_> {
    pub(super) fn certificate_repair_mib(&self, job: &super::BatchJob) -> Result<u64> {
        Machine::new(self)?.repair_mib(job)
    }

    fn worker_capacity_mib(&self, field: &str) -> Result<u64> {
        let meminfo = fs::read_to_string("/proc/meminfo")?;
        let available: u64 = meminfo
            .lines()
            .find_map(|line| line.strip_prefix(field))
            .and_then(|line| line.split_whitespace().next())
            .ok_or_else(|| eyre!("missing {field}"))?
            .parse()?;
        let mib = (available / 1024)
            .saturating_sub(768)
            .min(
                self.slice
                    .as_ref()
                    .map_or(u64::MAX, |(_, m)| m.saturating_sub(1536)),
            )
            .min(override_value::<u64>("VLEAN_MACHINE_MEMORY_MIB")?.unwrap_or(u64::MAX));
        ensure!(mib > 0, "no machine memory available for proof workers");
        Ok(mib)
    }

    // Only a permanent host or slice limit can make a new layout require
    // a cut. The queue still caps every grant at the available memory.
    pub(super) fn layout_capacity_mib(&self) -> Result<u64> {
        self.worker_capacity_mib("MemTotal:")
    }

    pub(super) fn kernel_capacity_mib(&self) -> Result<u64> {
        self.worker_capacity_mib("MemAvailable:")
    }

    pub(crate) fn recording_mib(&self) -> Result<u64> {
        Ok(Machine::new(self)?.recording_mib)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn schedule(
        &self,
        cached: Option<&StoredPlan>,
        preparation: Option<(&'static str, &mut PublicationKeys)>,
        budget: Budget,
        layout: Option<LayoutPolicy>,
        partial: bool,
        checkpoint: Option<StreamReplay>,
        timings: &mut RunTimings,
        commit_plan: impl FnOnce() -> Result<()>,
    ) -> Result<(Option<StoredPlan>, Result<()>)> {
        check_interrupted()?;
        let machine = Machine::new(self)?;
        let prepare = preparation.as_ref().map(|(stage, _)| *stage);
        let mut q = Queue::new(
            self,
            machine,
            budget,
            layout,
            prepare.map(|kind| (kind, 0)),
            partial,
            checkpoint,
        );
        if layout.is_some() {
            q.layout_capacity_mib = self.layout_capacity_mib()?;
        }
        // A single machine snapshot governs both the supervisor and workers.
        // Derive keys independently, without reading any worker artifacts.
        thread::scope(|scope| {
            let keys = preparation.and_then(|(_, slot)| {
                if slot.is_some() {
                    return None;
                }
                let threads = q
                    .machine
                    .publication_threads(LayoutPolicy::ordinary(layout, budget))?;
                let pool = rayon::ThreadPoolBuilder::new()
                    .num_threads(threads)
                    .build()
                    .ok()?;
                let task = thread::Builder::new()
                    .spawn_scoped(scope, move || pool.install(vlean_verify::Verifier::local))
                    .ok()?;
                q.publication = Resources {
                    mib: PUBLICATION_MIB,
                    threads,
                    cpu: threads * CPU_SCALE,
                    jobs: 0,
                };
                Some((task, slot))
            });
            let result = q.run(
                cached,
                prepare,
                timings,
                commit_plan,
                keys.as_ref().map(|(task, _)| task),
            );
            if let Some((task, slot)) = keys {
                *slot = Some(task.join().unwrap_or_else(|e| std::panic::resume_unwind(e)));
            }
            result
        })
    }
}

impl Queue<'_> {
    fn run(
        &mut self,
        cached: Option<&StoredPlan>,
        prepare: Option<&'static str>,
        timings: &mut RunTimings,
        commit_plan: impl FnOnce() -> Result<()>,
        keys: Option<&thread::ScopedJoinHandle<'_, Result<vlean_verify::Verifier>>>,
    ) -> Result<(Option<StoredPlan>, Result<()>)> {
        let start = self.start;
        let mut planned = None;
        let mut commit_plan = Some(commit_plan);
        if let Some(key) = self.planner {
            let ordinary = LayoutPolicy::ordinary(self.layout, self.budget);
            let full = self.machine.ordinary_planning_max(ordinary);
            self.pending.push(Work::new(
                key,
                self.machine.planning_mib(ordinary),
                full,
                vec![],
                vec![],
            ));
            let suggest = (self.machine.mib.saturating_sub(6144) / 2).saturating_mul(1024) / 25;
            if suggest >= 10_000 {
                eprintln!(
                    "Suggested --rows for this machine: {}",
                    suggest / 10_000 * 10_000
                );
            }
        } else {
            self.plan(cached.ok_or_else(|| eyre!("missing proof plan"))?, false)?;
        }
        let outcome = loop {
            check_interrupted()?;
            while let Ok(event) = self.events.try_recv() {
                self.receive(event)?;
            }
            self.receive_offers();
            let mut i = 0;
            while i < self.active.len() {
                if let Some(status) = self.active[i].child.try_wait()? {
                    if self.complete(i, status, timings)? {
                        if self
                            .checkpoint
                            .as_ref()
                            .is_some_and(|c| self.batches.len() < c.expected.len())
                        {
                            return Err(eyre!(
                                "planner ended before replaying the published prefix"
                            ))
                            .wrap_err(ReplayMismatch);
                        }
                        self.planner = None;
                        self.retire_unplaced();
                        timings.add(prepare.unwrap(), start);
                        let plan = load(self.scopes.run)?;
                        if plan.batches.is_empty()
                            || (!self.partial && !plan.inventory.excluded.is_empty())
                        {
                            commit_plan.take().unwrap()()?;
                            check_interrupted()?;
                            return Ok((Some(plan), Ok(())));
                        }
                        self.plan(&plan, true)?;
                        commit_plan.take().unwrap()()?;
                        planned = Some(plan);
                    }
                } else {
                    i += 1;
                }
            }
            if keys.is_none_or(|task| task.is_finished()) {
                self.publication = Resources::default();
            }
            let reason = self.admit()?;
            let used = self.resources();
            timings.peak_proof_jobs = timings.peak_proof_jobs.max(used.jobs);
            self.progress(false);
            if self.active.is_empty() && self.publication.threads == 0 {
                if let Some((index, error)) = self.failed.pop_first() {
                    ensure!(
                        self.planner.is_none(),
                        "planner not complete for partial recovery"
                    );
                    ensure!(
                        (0..index).all(|i| self.done.contains(&("kernel", i))),
                        "lower-index kernel jobs have not finished before recovering batch {index}"
                    );
                    break Err(error);
                }
                if let Some(work) = self
                    .pending
                    .iter()
                    .filter(|work| {
                        matches!(
                            work.tier,
                            Some(LayoutTier::Intermediate | LayoutTier::Ceiling)
                        ) && work.mib > self.machine.mib
                            && work.depends.iter().all(|key| self.done.contains(key))
                    })
                    .min_by_key(|work| work.mib)
                {
                    let available = self.scopes.kernel_capacity_mib()?;
                    if available >= work.mib {
                        self.machine.mib = available;
                        continue;
                    }
                    break Err(eyre!(
                        "kernel batch {} needs a {} MiB grant but only {available} MiB is available; resume when memory is available",
                        work.key.1, work.mib
                    ));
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
        if let Some(plan) = &planned {
            if let Err(error) = plan.jobs.prune(self.scopes.run) {
                eprintln!("cannot prune obsolete job files: {error:#}");
            }
            if let Err(error) = prune_certificates(plan, self.scopes.run) {
                eprintln!("cannot prune unreferenced certificates: {error:#}");
            }
        }
        if let Some(started) = self.proving {
            timings.proving_seconds += started.elapsed().as_secs_f64();
            timings.proving_busy_cores = ["kernel", "link", "join", conditional::STAGE]
                .iter()
                .filter_map(|kind| timings.jobs.get(kind))
                .map(|job| job.core_seconds)
                .sum::<f64>()
                / timings.proving_seconds;
        }
        check_interrupted()?;
        Ok((planned, outcome))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{cut::KernelShape, select::Source};
    use std::{os::unix::process::ExitStatusExt, time::SystemTime};

    fn with_conditional_queue(
        test: impl FnOnce(&mut Queue<'_>, &conditional::Offer, &super::super::BatchJob) -> Result<()>,
    ) -> Result<()> {
        let stamp = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
        let run = std::env::temp_dir().join(format!(
            "vlean-scheduler-{}-{}",
            std::process::id(),
            stamp.as_nanos()
        ));
        fs::create_dir(&run)?;
        struct Scratch(PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        let _scratch = Scratch(run.clone());
        let lock = fs::File::create(run.join("lock"))?;
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let scopes = Scopes {
            bin: Path::new("unused"),
            input: &input,
            run: &run,
            lock: &lock,
            slice: None,
            _signals: Signals(unsafe { std::mem::zeroed() }, 0),
        };
        let budget = Budget {
            rows: 256,
            memory_mib: 12_288,
        };
        let machine = Machine {
            mib: 16_384,
            recording_mib: 16_384,
            threads: 16,
            cores: 12,
            jobs: 8,
            kernel_threads: 3,
            recursive_threads: 3,
            planning_threads: 4,
            weighted: true,
        };
        let mut queue = Queue::new(
            &scopes,
            machine,
            budget,
            None,
            Some(("plan", 0)),
            false,
            None,
        );
        fs::write(run.join("binding.json"), b"scheduler fixture")?;
        let binding = certificates::binding(&run)?.unwrap();
        let cache = certificates::Candidates::new(&run)?;
        let cert = Source::new(&input)?.emit(&[0], budget.rows)?;
        let checked = vlean_refcheck::check(&cert)?;
        let roots = [checked.import_chain, checked.export_root];
        let key = certificates::key(
            &super::super::digest(roots[0])?,
            &super::super::digest(roots[1])?,
        );
        let checkpoint = cache.recording(&[0], budget.rows);
        cache.write_at(&checkpoint, &key, &cert)?;
        let check = certificates::open_check(&checkpoint.join(format!("{key}.bin")))?;
        let shape = KernelShape {
            padded_cells: 1024,
            gkr_leaves: 1024,
            interaction_slots: 10,
            max_air_height: 0,
        };
        let offer = serde_json::from_value(serde_json::json!({
            "recording": checkpoint.file_name().unwrap().to_str().unwrap(),
            "job": {
                "key": key,
                "rows": cert.rules.len(),
                "shape": shape,
                "budget": budget,
                "roots": roots,
                "binding": binding,
                "verifier": ([0; 8]),
                "certificate": check.digest,
                "bytes": check.bytes,
            },
        }))?;
        let batch = super::super::BatchJob {
            layout: None,
            tier: None,
            index: 0,
            budget,
            rows: cert.rules.len() as u64,
            estimate_mib: Budget::padded_mib(shape.padded_cells),
            kernel_shape: Some(shape),
            extended_recording: false,
            key,
            indices: vec![0],
            initial: Id(String::new()),
            source_exports: vec![],
            imports: vec![],
            export_payloads: vec![],
            import_root: roots[0],
            export_root: roots[1],
            before: [0; 8],
            after: [0; 8],
            link: Id(String::new()),
            piece: None,
        };
        test(&mut queue, &offer, &batch)
    }

    fn fake_worker(key: Key, mib: u64) -> Result<Running> {
        let mut process = Command::new("true").spawn()?;
        process.wait()?;
        Ok(Running {
            spec: Work::new(key, mib, mib, vec![], vec![]),
            child: ScopedChild {
                process,
                unit: None,
                stopping: false,
            },
            threads: 3,
            proving: false,
            recorder_width: None,
            cgroup: None,
            kernel_promotion: None,
            cancel_promotion: false,
            started: Instant::now(),
            stdout: None,
            stderr: None,
        })
    }

    fn stage(
        q: &mut Queue<'_>,
        offer: &conditional::Offer,
        ticket: usize,
        state: ConditionalState,
    ) -> Result<()> {
        q.conditional.staged.insert(
            ticket,
            Conditional {
                job: offer.job.clone(),
                staged: offer
                    .stage(q.scopes.run, ticket)?
                    .expect("space for test proof"),
                state,
            },
        );
        Ok(())
    }

    #[test]
    fn an_aged_promoted_kernel_reserves_less_than_half_the_host() -> Result<()> {
        with_conditional_queue(|q, _, _| {
            q.machine.mib = 246_147;
            q.machine.threads = 64;
            for index in 0..5 {
                q.active.push(fake_worker(("kernel", index), 28_000)?);
            }
            let mut large = Work::new(("kernel", 5), 110_080, 131_072, vec![], vec![]);
            large.tier = Some(LayoutTier::Ceiling);
            large.ready_since = Some(Instant::now() - Duration::from_secs(41));
            q.pending.push(large);
            q.admit()?;
            assert_eq!(q.retry_wait.as_ref().unwrap().0, ("kernel", 5));
            Ok(())
        })
    }

    #[test]
    fn only_one_ceiling_kernel_can_run_including_speculative_attempts() -> Result<()> {
        for kind in ["kernel", conditional::STAGE] {
            with_conditional_queue(|q, offer, _| {
                if kind == conditional::STAGE {
                    stage(q, offer, 0, ConditionalState::Running)?;
                }
                let mut running = fake_worker((kind, 0), 4096)?;
                running.spec.tier = Some(LayoutTier::Ceiling);
                q.active.push(running);
                let mut next = Work::new(("kernel", 1), 4096, 8192, vec![], vec![]);
                next.tier = Some(LayoutTier::Ceiling);
                q.pending.push(next);
                q.admit()?;
                assert_eq!(q.pending.len(), 1);
                assert_eq!(q.active.len(), 1);
                if kind == conditional::STAGE {
                    assert!(matches!(
                        q.conditional.staged[&0].state,
                        ConditionalState::Abandoned
                    ));
                }
                Ok(())
            })?;
        }
        Ok(())
    }

    #[test]
    fn runway_reclaims_unplaced_capacity_before_considering_backfill() -> Result<()> {
        for (kind, retry) in [("kernel", true), ("kernel", false), ("plan", true)] {
            with_conditional_queue(|q, offer, _| {
                stage(q, offer, 0, ConditionalState::Running)?;
                q.active.push(fake_worker((conditional::STAGE, 0), 8192)?);
                stage(q, offer, 1, ConditionalState::Running)?;
                q.active.push(fake_worker((conditional::STAGE, 1), 1024)?);
                let mut protected = Work::new((kind, 0), 12_288, 12_288, vec![], vec![]);
                protected.retry = retry;
                protected.ready_since = Some(Instant::now() - Duration::from_secs(41));
                q.pending.push(protected);
                q.pending
                    .push(Work::new(("link", 1), 6144, 6144, vec![], vec![]));

                assert_eq!(q.admit()?, "conditional_drain");
                assert!(matches!(
                    q.conditional.staged[&0].state,
                    ConditionalState::Abandoned
                ));
                assert_eq!(q.admit()?, "conditional_drain");
                assert!(matches!(
                    q.conditional.staged[&1].state,
                    ConditionalState::Running
                ));
                assert_eq!(q.pending.len(), 2);
                Ok(())
            })?;
        }
        Ok(())
    }

    #[test]
    fn a_blocked_runway_does_not_reclaim_capacity_for_disallowed_backfill() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            stage(q, offer, 0, ConditionalState::Running)?;
            q.active.push(fake_worker((conditional::STAGE, 0), 4096)?);
            q.active.push(fake_worker(("kernel", 2), 6144)?);
            let mut protected = Work::new(("kernel", 0), 12_288, 12_288, vec![], vec![]);
            protected.retry = true;
            q.pending.push(protected);
            q.pending
                .push(Work::new(("link", 1), 8192, 8192, vec![], vec![]));

            assert_eq!(q.admit()?, "retry_runway");
            assert!(matches!(
                q.conditional.staged[&0].state,
                ConditionalState::Running
            ));
            assert_eq!(q.retry_wait.as_ref().unwrap().0, ("kernel", 0));
            Ok(())
        })
    }

    #[test]
    fn promotion_waits_for_only_the_conditional_workers_it_needs() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            q.active.push(fake_worker(("plan", 0), 6000)?);
            q.planner_scope = Some(PlannerScope::new(q.scopes.run, "plan", 6000, 3000)?);
            let mut kernel = fake_worker(("kernel", 0), 2000)?;
            kernel.kernel_promotion = Some(6500);
            kernel.proving = true;
            q.active.push(kernel);
            for (ticket, mib, state) in [
                (0, 2000, ConditionalState::Abandoned),
                (1, 2000, ConditionalState::Running),
                (2, 3000, ConditionalState::Running),
                (3, 1000, ConditionalState::Placed(Id(String::new()))),
            ] {
                stage(q, offer, ticket, state)?;
                q.active
                    .push(fake_worker((conditional::STAGE, ticket), mib)?);
            }

            assert_eq!(q.admit()?, "kernel_promotion");
            assert!(matches!(
                q.conditional.staged[&1].state,
                ConditionalState::Running
            ));
            assert!(matches!(
                q.conditional.staged[&2].state,
                ConditionalState::Abandoned
            ));
            assert!(matches!(
                q.conditional.staged[&3].state,
                ConditionalState::Placed(_)
            ));
            assert_eq!(q.admit()?, "kernel_promotion");
            assert!(matches!(
                q.conditional.staged[&1].state,
                ConditionalState::Running
            ));
            assert_eq!(q.planner_scope.as_ref().unwrap().lease.generation, 0);
            Ok(())
        })
    }

    #[test]
    fn a_lower_priority_kernel_can_reclaim_memory_without_shrinking_the_planner() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            q.machine.threads = 13;
            q.machine.recursive_threads = 12;
            q.active.push(fake_worker(("plan", 0), 8192)?);
            // An active kernel gives the ready Link priority, but even a
            // drained conditional cannot give it the threads it needs.
            q.active.push(fake_worker(("kernel", 2), 0)?);
            let mut planner = PlannerScope::new(q.scopes.run, "plan", 8192, 3000)?;
            planner.directory = Some(q.scopes.run.to_owned());
            q.planner_scope = Some(planner);
            stage(q, offer, 0, ConditionalState::Running)?;
            q.active.push(fake_worker((conditional::STAGE, 0), 4096)?);
            q.pending
                .push(Work::new(("kernel", 0), 8192, 12_288, vec![], vec![]));
            q.pending
                .push(Work::new(("link", 1), 4096, 4096, vec![], vec![]));

            assert_eq!(q.admit()?, "conditional_drain");
            assert!(matches!(
                q.conditional.staged[&0].state,
                ConditionalState::Abandoned
            ));
            assert_eq!(q.planner_scope.as_ref().unwrap().lease.generation, 0);
            Ok(())
        })
    }

    #[test]
    fn released_oom_growth_can_fund_a_ready_kernel() -> Result<()> {
        with_conditional_queue(|q, _, _| {
            q.machine.mib = 58_000;
            q.machine.recording_mib = 50_000;
            q.budget.memory_mib = 32_768;
            q.active.push(fake_worker(("plan", 0), 46_000)?);
            let mut planner = PlannerScope::new(q.scopes.run, "plan", 46_000, 4_096)?;
            planner.directory = Some(q.scopes.run.to_owned());
            planner.changed = Instant::now() - Duration::from_secs(3);
            q.planner_scope = Some(planner);
            q.pending
                .push(Work::new(("kernel", 0), 28_000, 32_768, vec![], vec![]));
            q.receive(Event::PlannerNeed(46_000))?;
            q.receive(Event::PlannerNeed(25_600))?;
            assert_eq!(q.planner_scope.as_ref().unwrap().need, 25_600);
            q.receive(Event::PlannerRelease(25_600))?;
            assert!(!q.adjust_planner_memory()?);
            let planner = q.planner_scope.as_ref().unwrap();
            assert!(planner.lease.state == LeaseState::Shrinking);
            assert_eq!(planner.lease.mib, 30_000);
            Ok(())
        })
    }

    #[test]
    fn full_retry_can_shrink_the_planner_and_reclaim_conditional_memory() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            q.active.push(fake_worker(("plan", 0), 8192)?);
            let mut planner = PlannerScope::new(q.scopes.run, "plan", 8192, 3000)?;
            planner.directory = Some(q.scopes.run.to_owned());
            q.planner_scope = Some(planner);
            stage(q, offer, 0, ConditionalState::Running)?;
            q.active.push(fake_worker((conditional::STAGE, 0), 6144)?);
            let mut retry = Work::new(("kernel", 0), 12_288, 12_288, vec![], vec![]);
            retry.retry = true;
            q.pending.push(retry);

            assert_eq!(q.admit()?, "retry_runway");
            let planner = q.planner_scope.as_mut().unwrap();
            assert!(planner.lease.state == LeaseState::Shrinking);
            assert_eq!(planner.lease.mib, 4096);
            // Simulate the read-back of a successful shrink.
            planner.publish(4096, LeaseState::Granted)?;
            q.active[0].spec.mib = 4096;
            assert_eq!(q.admit()?, "conditional_drain");
            assert!(matches!(
                q.conditional.staged[&0].state,
                ConditionalState::Abandoned
            ));
            Ok(())
        })
    }

    #[test]
    fn bound_conditional_oom_queues_the_full_kernel_retry() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            for mib in [2048, 12_288] {
                stage(q, offer, 0, ConditionalState::Placed(Id(String::new())))?;
                q.pending.push(Work::new(
                    ("kernel", 0),
                    mib,
                    12_288,
                    vec![],
                    vec![(conditional::STAGE, 0)],
                ));
                q.complete_conditional(
                    0,
                    ExitStatus::from_raw(i32::from(SCOPE_OOM_EXIT) << 8),
                    mib,
                );

                let kernel = q.pending.pop().unwrap();
                assert_eq!(kernel.retry, mib < kernel.full_mib);
                assert_eq!(kernel.mib, kernel.full_mib);
                assert!(kernel.depends.is_empty());
                assert!(q.conditional.staged.is_empty());
                assert_eq!(Disk::lock(q.scopes.run)?.bytes()?, 0);
            }
            Ok(())
        })
    }

    #[test]
    fn bound_adaptive_conditional_oom_requires_a_larger_grant_for_retry() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            for attempt_mib in [2048, 12_288] {
                stage(q, offer, 0, ConditionalState::Placed(Id(String::new())))?;
                let mut kernel = Work::new(
                    ("kernel", 0),
                    12_288,
                    12_288,
                    vec![],
                    vec![(conditional::STAGE, 0)],
                );
                kernel.tier = Some(LayoutTier::Ordinary);
                q.pending.push(kernel);
                q.complete_conditional(
                    0,
                    ExitStatus::from_raw(i32::from(SCOPE_OOM_EXIT) << 8),
                    attempt_mib,
                );
                let kernel = q.pending.pop().unwrap();
                if attempt_mib < kernel.full_mib {
                    assert!(kernel.retry);
                    assert!(q.failed.is_empty());
                } else {
                    let error = q.admit().unwrap_err();
                    assert!(error.to_string().contains("exhausted its 12288 MiB grant"));
                    assert!(error.to_string().contains("fresh plan"));
                }
                assert!(q.conditional.staged.is_empty());
            }
            Ok(())
        })
    }

    #[test]
    fn placed_whole_kernel_and_repair_use_the_selected_memory_tier() -> Result<()> {
        with_conditional_queue(|q, _, original| {
            q.budget = Budget {
                rows: 5_000_000,
                memory_mib: 131_072,
            };
            q.layout = Some(serde_json::from_value(serde_json::json!({
                "version": 1,
                "ordinary": { "rows": 1_000_000, "memory_mib": 32_768 },
            }))?);
            q.machine.mib = 100_000;
            let mut job: super::super::BatchJob =
                serde_json::from_slice(&serde_json::to_vec(original)?)?;
            job.budget = q.budget;
            job.layout = q.layout;
            job.tier = Some(LayoutTier::Intermediate);
            job.rows = 1_500_000;
            let shape = KernelShape {
                gkr_leaves: 16,
                ..job.kernel_shape.unwrap()
            };
            job.kernel_shape = Some(shape);
            let event = |run: &Path| -> Result<_> {
                let id = super::super::jobs::json(run, &job)?;
                Ok(BatchReady {
                    index: 0,
                    job: id.0,
                    certificate_ready: false,
                    last_input: true,
                    rows: job.rows,
                    estimate_mib: job.estimate_mib,
                    kernel_shape: job.kernel_shape,
                    singleton_rows: job.rows,
                    units: vec!["whole".into()],
                })
            };
            let initial = kernel_mib(job.rows, job.estimate_mib, shape.gkr_leaves);
            q.layout_capacity_mib = initial - 1;
            assert!(q.batch(event(q.scopes.run)?, None, true).is_err());
            assert!(q.pending.is_empty());
            q.layout_capacity_mib = 100_000;
            q.machine.mib = initial - 1;
            q.batch(event(q.scopes.run)?, None, true)?;
            let repair = q
                .pending
                .iter()
                .find(|work| work.key == ("certificate", 0))
                .unwrap();
            assert_eq!(repair.full_mib, initial - 1);
            let kernel = q
                .pending
                .iter_mut()
                .find(|work| work.key == ("kernel", 0))
                .unwrap();
            assert_eq!(kernel.mib, initial);
            assert_eq!(kernel.batch_mib, Some(job.estimate_mib));
            assert_eq!(kernel.full_mib, 65_536);
            // The drained queue can refresh its available snapshot before
            // starting this kernel. Retry within that snapshot exactly once.
            assert!(kernel.retry_after_oom(initial, initial + 2048));
            assert_eq!(kernel.mib, initial + 2048);
            assert!(!kernel.retry_after_oom(kernel.mib, 65_536));
            Ok(())
        })
    }

    #[test]
    fn placement_with_a_missing_certificate_abandons_the_conditional() -> Result<()> {
        with_conditional_queue(|q, offer, descriptor| {
            stage(q, offer, 0, ConditionalState::Running)?;
            q.active.push(fake_worker((conditional::STAGE, 0), 2048)?);
            let id = super::super::jobs::json(q.scopes.run, descriptor)?;
            q.batch(
                BatchReady {
                    index: 0,
                    job: id.0,
                    certificate_ready: false,
                    last_input: false,
                    rows: descriptor.rows,
                    estimate_mib: descriptor.estimate_mib,
                    kernel_shape: descriptor.kernel_shape,
                    singleton_rows: descriptor.rows,
                    units: vec![],
                },
                None,
                true,
            )?;

            assert!(matches!(
                q.conditional.staged[&0].state,
                ConditionalState::Abandoned
            ));
            assert!(q.conditional.placed.contains(&descriptor.key));
            let kernel = q
                .pending
                .iter()
                .find(|work| work.key == ("kernel", 0))
                .unwrap();
            assert_eq!(kernel.depends, [("certificate", 0)]);
            Ok(())
        })
    }

    #[test]
    fn duplicate_conditional_offers_share_a_single_reservation() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            q.offer_kernel(offer.clone())?;
            let run = q.scopes.run;
            let bytes = || Disk::lock(run)?.bytes();
            let reserved = bytes()?;
            assert!(reserved > conditional::PROOF_BYTES);
            q.offer_kernel(offer.clone())?;
            assert_eq!(q.conditional.next_ticket, 1);
            assert_eq!(bytes()?, reserved);
            q.retire_unplaced();
            assert_eq!(bytes()?, 0);
            Ok(())
        })
    }

    #[test]
    fn a_full_conditional_queue_keeps_verified_proofs() -> Result<()> {
        with_conditional_queue(|q, offer, _| {
            for ticket in 0..conditional::SLOTS {
                stage(q, offer, ticket, ConditionalState::Verified)?;
                q.conditional.staged.get_mut(&ticket).unwrap().job.key = ticket.to_string();
            }
            q.conditional.next_ticket = conditional::SLOTS;
            q.offer_kernel(offer.clone())?;
            assert_eq!(q.conditional.next_ticket, conditional::SLOTS);
            assert!(q
                .conditional
                .staged
                .keys()
                .copied()
                .eq(0..conditional::SLOTS));
            assert!(q.pending.is_empty());
            Ok(())
        })
    }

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
    fn defer_publication_keys_when_recording_needs_the_machine() {
        let mut machine = Machine {
            mib: 20 * 1024,
            recording_mib: 20 * 1024,
            threads: 26,
            cores: 16,
            jobs: 26,
            kernel_threads: 4,
            recursive_threads: 4,
            planning_threads: 6,
            weighted: true,
        };
        let budget = super::Budget {
            rows: 250_000,
            memory_mib: 10240,
        };
        assert_eq!(machine.publication_threads(budget), Some(4));
        machine.mib = budget.memory_mib;
        assert_eq!(machine.publication_threads(budget), None);
        machine.mib += 1024;
        machine.threads = 7;
        assert_eq!(machine.publication_threads(budget), None);
        machine.threads = 8;
        assert_eq!(machine.publication_threads(budget), Some(2));
        machine.jobs = 1;
        assert_eq!(machine.publication_threads(budget), None);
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
            planning_threads: 6,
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
    fn conditional_kernels_use_trace_and_proving_cpu_weights() {
        let machine = Machine {
            mib: 16_384,
            recording_mib: 16_384,
            threads: 8,
            cores: 6,
            jobs: 8,
            kernel_threads: 4,
            recursive_threads: 4,
            planning_threads: 2,
            weighted: true,
        };
        assert_eq!(machine.cpu_charge(conditional::STAGE, 4, false, None), 1500);
        assert_eq!(machine.cpu_charge(conditional::STAGE, 4, true, None), 2600);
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

    #[test]
    fn wide_planner_keeps_room_for_recorders_when_proofs_queue() {
        let mut machine = Machine {
            mib: 246_508,
            recording_mib: 246_508,
            threads: 104,
            cores: 64,
            jobs: 104,
            kernel_threads: 6,
            recursive_threads: 6,
            planning_threads: 24,
            weighted: true,
        };
        let budget = super::Budget {
            rows: 1_000_000,
            memory_mib: 32_768,
        };
        let initial = machine.planning_mib(budget);
        assert_eq!(initial, 1536 + 24 * 2796);
        assert_eq!(machine.ordinary_planning_max(budget), initial);
        let floor = machine.planning_floor(budget, budget.memory_mib);
        assert_eq!(floor, machine.mib / 8);
        // On the 64-core Init run a proof reservation shrank the planner
        // from 10,988 to 8,684 MiB, killing a recorder in its own cgroup.
        assert_eq!(
            super::planner_target(10_988, 0, floor, [2304].into_iter()),
            None
        );
        assert_eq!(
            super::planner_target(initial, 0, floor, [initial - 8684, 16_384].into_iter()),
            Some(initial - 16_384)
        );
        machine.recording_mib = 8192;
        assert_eq!(machine.planning_mib(budget), 8192);
        assert_eq!(machine.planning_floor(budget, budget.memory_mib), 8192);
        assert_eq!(machine.ordinary_planning_max(budget), 8192);
        machine.mib = 36_864;
        machine.recording_mib = machine.mib;
        assert_eq!(machine.planning_mib(budget), 25_600);
        assert_eq!(
            machine.planning_floor(budget, budget.memory_mib),
            crate::select::streaming_planner_floor(budget)
        );
    }

    #[test]
    fn planner_lends_only_enough_memory_to_feed_a_ready_proof() {
        assert_eq!(
            super::planner_target(25_600, 2400, 6000, [1800, 9600, 24_000].into_iter()),
            Some(18_400)
        );
        assert_eq!(
            super::planner_target(6000, 3000, 6000, [4096].into_iter()),
            None
        );
        assert_eq!(
            super::planner_target(12_000, 3000, 6000, [2048].into_iter()),
            None
        );
    }

    #[test]
    fn a_grant_is_held_even_if_a_ready_proof_could_trigger_a_shrink() {
        use super::{planner_demand, planner_target, Demand};
        let need = 12_288;
        assert_eq!(planner_demand(need, 8192, 2048), Demand::Drain);
        assert_eq!(planner_demand(need, 8192, 6144), Demand::Grow(need));
        // A ready proof would shrink the grant immediately without a
        // persistent demand. Only the recorder's release makes it idle.
        assert!(planner_target(need, 2048, 4096, [4096].into_iter()).is_some());
        assert_eq!(planner_demand(need, need, 2048), Demand::Hold);
        assert_eq!(planner_demand(0, need, 2048), Demand::Idle);
    }
}
