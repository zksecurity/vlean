//! One owner for dependency state, worker lifetimes and machine reservations.
use super::jobs::JoinReady;
use super::planning_memory::{group_memory, Lease, LeaseState, LEASE_ENV, MAX_ENV};
use super::{
    certificates, check_worker_status, load, prune_certificates, stop_worker_units, Id,
    KernelFailure, ScopedChild, Scopes, StoredPlan, CERTIFICATE_FAILURE_EXIT, SCOPE_OOM_EXIT,
};
use crate::{timing::RunTimings, Budget, WorkerLimit};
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

fn retry_fits(mib: u64, threads: usize, proof: bool, free: (u64, usize, usize)) -> bool {
    mib <= free.0 && threads <= free.1 && (!proof || free.2 != 0)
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
    Wake,
}

fn relay(
    reader: impl Read,
    send: &mpsc::Sender<Event>,
    stream: bool,
) -> Result<(String, Option<JobReport>)> {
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
                    Some("plan_batch") => {
                        if send
                            .send(Event::Batch(serde_json::from_value(json)?))
                            .is_err()
                        {
                            break;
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
        }
    }
}

struct Running {
    spec: Work,
    child: ScopedChild,
    threads: usize,
    started: Instant,
    stdout: Option<JoinHandle<Result<(String, Option<JobReport>)>>>,
    stderr: Option<JoinHandle<Result<(String, Option<JobReport>)>>>,
}

struct PlannerScope {
    file: PathBuf,
    lease: Lease,
    directory: Option<PathBuf>,
    acknowledgement: Option<bool>,
    need: u64,
    floor: u64,
    changed: Instant,
}

impl PlannerScope {
    fn new(run: &Path, unit: &str, mib: u64, budget: Budget) -> Result<Self> {
        let file = run.join(format!("{unit}.lease"));
        let lease = Lease {
            generation: 0,
            mib,
            state: LeaseState::Granted,
        };
        lease.write(&file)?;
        Ok(Self {
            file,
            lease,
            directory: None,
            acknowledgement: None,
            need: 0,
            floor: crate::select::streaming_planner_floor(budget).min(mib),
            changed: Instant::now(),
        })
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
        let (actual, used) = match group_memory(directory) {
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

impl Drop for PlannerScope {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.file);
    }
}

impl Running {
    fn reports(&mut self) -> Result<(String, Option<JobReport>)> {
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
    threads: usize,
    cores: usize,
    jobs: usize,
    kernel_threads: usize,
    recursive_threads: usize,
    planning_threads: usize,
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
        let threads = override_value::<usize>("VLEAN_CPU_SLOTS")?
            .unwrap_or(default_slots)
            .min(cores.saturating_add(cores / 4));
        let jobs = override_value::<usize>("VLEAN_JOBS")?.unwrap_or(threads);
        let planning_threads = WorkerLimit::from_env()?
            .requested
            .min((cores * 3 / 8).max(1));
        Ok(Self {
            mib,
            threads,
            cores,
            jobs,
            planning_threads,
            kernel_threads: override_value::<usize>("VLEAN_KERNEL_THREADS")?.unwrap_or(preferred),
            recursive_threads: override_value::<usize>("VLEAN_RECURSION_THREADS")?
                .unwrap_or(preferred),
        })
    }

    fn planning_mib(&self, budget: Budget) -> u64 {
        // Six full-library recorders peak at about 24 GiB, including cache.
        25_600.min(budget.memory_mib).min(self.mib)
    }

    fn want(&self, kind: &str) -> usize {
        match kind {
            "plan" | "recover-plan" => self.planning_threads,
            "kernel" => self.kernel_threads,
            "link" | "early-join" | "join" => self.recursive_threads,
            "final" => self.cores,
            _ => 1,
        }
        .min(self.cores)
        .min(self.threads)
    }

    fn minimum(&self, work: &Work) -> usize {
        let wanted = self.preferred(work);
        match work.key.0 {
            "kernel" | "link" | "early-join" | "join" => (wanted * 2).div_ceil(3),
            _ => 1,
        }
    }

    fn preferred(&self, work: &Work) -> usize {
        let wanted = self.want(work.key.0);
        if work.key.0 == "kernel" && work.mib > self.mib / 2 {
            // Memory already prevents overlapping large kernels. Give that
            // proof more of the CPU budget, leaving the rest to recursion.
            wanted.max((self.cores * 5).div_ceil(8)).min(self.threads)
        } else {
            wanted
        }
    }
}

fn default_threads(cores: usize, mib: u64) -> (usize, usize) {
    let lanes = (mib / 8192).clamp(1, 3) as usize;
    let slots = cores + if lanes > 1 { cores / 4 } else { 0 };
    (slots, cores.div_ceil(lanes))
}

fn kernel_mib(rows: u64, fit_mib: u64, gkr_leaves: u64) -> u64 {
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
    let gkr_floor = match gkr_leaves {
        n if n >= 1 << 26 => LARGE_WORKING_SET + (n >> 26).saturating_sub(1) * 8192,
        0 if high_proxy => LARGE_WORKING_SET,
        _ => 0,
    };
    with_scope_margin(work.max(startup_floor).max(gkr_floor))
}

fn with_scope_margin(mib: u64) -> u64 {
    // Keep at least 8% above the working-set predictor, then round up.
    (mib + mib.saturating_mul(8).div_ceil(100)).next_multiple_of(256)
}

fn link_mib(fit_mib: u64) -> u64 {
    with_scope_margin(if fit_mib <= 24_000 { 4224 } else { 4608 })
}

fn certificate_mib(rows: u64) -> u64 {
    // Repair loads the export and records/replays a witness, but never builds
    // the K trace or prover scratch. Keep the original cap for an OOM retry.
    with_scope_margin(1536 + rows.saturating_mul(6).div_ceil(1024))
}

fn join_mib(join: &super::JoinJob) -> u64 {
    with_scope_margin(
        match (join.prune.is_some(), join.layer, join.children.len()) {
            (true, _, _) => 6144,
            (_, 1, 2) => 4224,
            (_, 1, _) => 2304,
            (_, _, 2) => 2560,
            _ => 1536,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::{check_interrupted, default_threads, kernel_mib, Signals, INTERRUPTED};
    use std::sync::atomic::Ordering;

    #[test]
    fn default_slots_and_width_follow_the_machine() {
        assert_eq!(default_threads(16, 27_312), (20, 6));
        assert_eq!(default_threads(8, 16_384), (10, 4));
        assert_eq!(default_threads(8, 8192), (8, 8));
        assert_eq!(default_threads(1, 24_576), (1, 1));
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
            assert!(
                shaped * 100 >= peak * 108,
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
    fn gkr_leaves_raise_the_reservation_for_the_same_rows_and_cells() {
        let (rows, fit) = (400_000, 12_000);
        assert!(kernel_mib(rows, fit, 1 << 27) > kernel_mib(rows, fit, 1 << 26));
        assert!(kernel_mib(rows, fit, 1 << 28) > kernel_mib(rows, fit, 1 << 27));
    }

    #[test]
    fn recursive_reservations_leave_headroom_over_scope_peaks() {
        assert!(super::link_mib(24_000) >= 4172 * 11 / 10);
        assert!(super::with_scope_margin(4224) >= 4143 * 11 / 10);
    }

    #[test]
    fn certificate_repair_does_not_reserve_the_whole_machine() {
        let repair = super::certificate_mib(750_000);
        assert!(repair > super::certificate_mib(100_000));
        assert!(repair + super::kernel_mib(544_527, 13789, 0) < 24_576);
    }

    #[test]
    fn a_retry_needs_capacity_not_an_empty_queue() {
        let planner_mib = 6000;
        let machine_mib = 28_000;
        let with_planner = (machine_mib - planner_mib, 14, 3);
        assert!(super::retry_fits(10_240, 4, true, with_planner));
        assert!(!super::retry_fits(28_000, 6, true, with_planner));
        assert!(super::retry_fits(4864, 4, true, with_planner));
        assert!(super::retry_fits(28_000, 6, true, (machine_mib, 20, 3)));
        assert!(!super::retry_fits(10_240, 4, true, (20_000, 12, 0)));
        assert!(super::retry_fits(10_240, 4, false, (20_000, 12, 0)));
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

struct Queue<'a> {
    scopes: &'a Scopes<'a>,
    budget: Budget,
    machine: Machine,
    active: Vec<Running>,
    pending: Vec<Work>,
    done: BTreeSet<Key>,
    batches: Vec<BatchReady>,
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

    fn batch(&mut self, b: BatchReady, repair: Option<Key>, missing: bool) -> Result<()> {
        ensure!(
            b.index == self.batches.len(),
            "out-of-order batch publication {}",
            b.index
        );
        let key = ("kernel", b.index);
        let id = Id(b.job.clone());
        let descriptor: super::BatchJob = id.read(self.scopes.run)?;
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
        let mut dependencies = repair.into_iter().collect::<Vec<_>>();
        if missing {
            let repair = ("certificate", b.index);
            self.pending.push(Work::new(
                repair,
                certificate_mib(b.rows),
                self.budget.memory_mib.min(self.machine.mib),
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
        kernel.singleton_rows = b.singleton_rows;
        kernel.repair = Some(id.clone());
        self.pending.push(kernel);
        self.pending.push(Work::new(
            ("link", b.index),
            link_mib(b.estimate_mib),
            RECURSION_CAP.min(self.machine.mib),
            vec![id],
            vec![key],
        ));
        self.batches.push(b);
        Ok(())
    }

    fn plan(&mut self, plan: &StoredPlan, streamed: bool) -> Result<()> {
        plan.validate()?;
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
                        None => certificates::matches_check(&p, plan.budget.rows, binding),
                    }
                })
                .collect();
            let bulk = (missing.len() > 1
                && missing.iter().all(|&i| plan.batches[i].piece.is_none()))
            .then_some(("certificates", 0));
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
                let singleton_rows = (u128::from(b.rows)
                    * u128::from(plan.estimated_singleton_rows)
                    / packed.max(1)) as u64;
                self.batch(
                    BatchReady {
                        index: i,
                        job: plan.jobs.batches[i].0.clone(),
                        certificate_ready: !missing.contains(&i),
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
        let root = plan.nodes.len() - 1;
        self.pending.push(Work::new(
            ("final", root),
            1024,
            RECURSION_CAP.min(self.machine.mib),
            vec![plan.jobs.joins[&root].clone()],
            vec![node_key(root)],
        ));
        Ok(())
    }

    fn launch(&mut self, spec: Work, threads: usize) -> Result<()> {
        let (kind, i) = spec.key;
        let (mut cmd, unit) =
            self.scopes
                .command(kind, i, spec.mib, spec.batch_mib, Some(threads), &spec.ids)?;
        cmd.stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .env("VLEAN_SUPERVISE_WORKER", "1");
        if self.planner == Some(spec.key) {
            let control = PlannerScope::new(self.scopes.run, &unit, spec.mib, self.budget)?;
            cmd.env("VLEAN_STREAM_PLAN", "1")
                .env("VLEAN_PLAN_WORKERS", threads.to_string())
                .env(LEASE_ENV, &control.file)
                .env(MAX_ENV, spec.full_mib.to_string());
            self.planner_scope = Some(control);
        }
        check_interrupted()?;
        let started = Instant::now();
        let child = ScopedChild::spawn(&mut cmd, unit)?;
        let mut job = Running {
            spec,
            child,
            threads,
            started,
            stdout: None,
            stderr: None,
        };
        let out = job.child.process.stdout.take().unwrap();
        let err = job.child.process.stderr.take().unwrap();
        let send = self.out.clone();
        job.stdout = Some(thread::Builder::new().spawn(move || relay(out, &send, true))?);
        let send = self.out.clone();
        job.stderr = Some(thread::Builder::new().spawn(move || relay(err, &send, false))?);
        eprintln!("{{\"event\":\"job_start\",\"stage\":\"{kind}\",\"index\":{i},\"memory_mib\":{},\"threads\":{threads},\"seconds\":{}}}", job.spec.mib, self.start.elapsed().as_secs_f64());
        if matches!(kind, "kernel" | "link" | "join" | "final") && self.proving.is_none() {
            self.proving = Some(started);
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
                    ensure!(
                        &b == previous,
                        "restarted planner changed batch {}",
                        b.index
                    );
                    return Ok(());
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
                    control.need = control.need.max(mib);
                }
            }
            Event::PlannerRelease(mib) => {
                if let Some(control) = &mut self.planner_scope {
                    if control.need == mib {
                        control.need = 0;
                    }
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
        summary.core_seconds += report.map_or(0.0, |r| {
            r.usage.user_seconds
                + r.usage.system_seconds
                + r.child_usage.user_seconds
                + r.child_usage.system_seconds
        });
        eprintln!(
            "{}",
            serde_json::json!({"event": "job_finish", "stage": kind, "index": idx,
                "exit": status.code(), "success": status.success(), "seconds": self.start.elapsed().as_secs_f64(),
            })
        );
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
                    if certificates::matches_check(&path, self.budget.rows, binding) {
                        continue;
                    }
                    let key = ("certificate", batch.index);
                    self.pending.push(Work::new(
                        key,
                        certificate_mib(batch.rows),
                        job.spec.full_mib,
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
                    let rows = self.batches[idx].rows;
                    self.done.remove(&repair);
                    self.pending.push(Work::new(
                        repair,
                        certificate_mib(rows),
                        job.spec.full_mib,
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

    fn resources(&self) -> (u64, usize, usize) {
        let mut used = (0, 0, 0);
        for job in &self.active {
            used.0 += job.spec.mib;
            used.1 += job.threads;
            used.2 += usize::from(self.planner != Some(job.spec.key));
        }
        used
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
        let (used_mib, used_threads, used_jobs) = self.resources();
        let free = self.machine.mib - used_mib;
        let free_threads = self.machine.threads - used_threads;
        let Some(control) = &mut self.planner_scope else {
            return Ok(false);
        };
        if control.lease.state == LeaseState::Fixed || control.directory.is_none() {
            return Ok(false);
        }
        let plan = &mut self.active[i];
        let current = plan.spec.mib;
        let need = control.need.min(plan.spec.full_mib);
        match planner_demand(need, current, free) {
            Demand::Drain => return Ok(true),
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
        if control.lease.state == LeaseState::Shrinking {
            if let Some(quiescent) = control.acknowledgement {
                let directory = control.directory.as_ref().unwrap();
                let (_, used) = match group_memory(directory) {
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
                    control.floor = control.floor.max((used + 512).min(current));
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
                && (failure == usize::MAX
                    || matches!(w.key.0, "kernel" | "certificate" | "link") && w.key.1 < failure)
                && w.depends.iter().all(|k| self.done.contains(k))
        };
        let mut waiting = self.pending.iter().filter(ready).peekable();
        if used_jobs < self.machine.jobs {
            let ready_mib = waiting
                .clone()
                .filter(|w| self.machine.minimum(w) <= free_threads)
                .map(|w| w.mib);
            if let Some(target) = planner_target(current, free, control.floor, ready_mib) {
                control.publish(target, LeaseState::Shrinking)?;
                return Ok(false);
            }
        }
        // No available work to feed. Lend another recorder's worth of
        // memory to planning without immediately reversing a recent shrink.
        let target = (current + free).min(self.machine.planning_mib(self.budget));
        if waiting.peek().is_none()
            && target >= current + 2048
            && control.changed.elapsed() >= Duration::from_secs(5)
        {
            control.apply(plan, target)?;
        }
        Ok(false)
    }

    fn admit(&mut self) -> Result<&'static str> {
        loop {
            if self.adjust_planner_memory()? {
                return Ok("planner_growth");
            }
            let used = self.resources();
            let failure = self
                .failed
                .first_key_value()
                .map_or(usize::MAX, |(&i, _)| i);
            let allowed = |w: &Work| {
                (w.key.0, w.key.1) == self.planner.unwrap_or(("", 0))
                    || failure == usize::MAX
                    || w.key.0 == "certificates"
                    || matches!(w.key.0, "kernel" | "certificate" | "link") && w.key.1 < failure
            };
            let ready = |w: &Work| allowed(w) && w.depends.iter().all(|k| self.done.contains(k));
            if let Some(i) = self
                .pending
                .iter()
                .position(|w| w.preview.is_some() && ready(w))
            {
                let job = self.pending.swap_remove(i);
                let (layer, before, after) = job.preview.unwrap();
                super::adopt_preview(self.scopes.run, job.key.1, layer, before, after)?;
                self.done.insert(job.key);
                continue;
            }
            let kernel_running = self.active.iter().any(|w| w.spec.key.0 == "kernel");
            let recursive_threads: usize = self
                .active
                .iter()
                .filter(|w| matches!(w.spec.key.0, "link" | "early-join" | "join"))
                .map(|w| w.threads)
                .sum();
            // Once a K is running, recursive work makes better use of the
            // unaffected cores than starting another serial trace/replay phase.
            let feed_recursion = kernel_running && recursive_threads < self.machine.threads / 2;
            let priority = |w: &Work| {
                let kind = match w.key.0 {
                    "plan" | "recover-plan" | "final" => 0,
                    "kernel" if !feed_recursion => 1,
                    "link" | "early-join" | "join" if feed_recursion => 1,
                    "kernel" | "link" | "early-join" | "join" => 2,
                    _ => 3,
                };
                (
                    kind,
                    Reverse(
                        self.depth.get(&w.key).copied().unwrap_or(0) as u64
                            + if w.key.0 == "kernel" { w.mib / 2048 } else { 0 },
                    ),
                    w.key.0 != "link",
                    w.key.1,
                )
            };
            let free_threads = self.machine.threads - used.1;
            let free_mib = self.machine.mib - used.0;
            let planner = self
                .active
                .iter()
                .find(|job| self.planner == Some(job.spec.key));
            let retry = self
                .pending
                .iter()
                .enumerate()
                .filter(|(_, w)| w.retry && ready(w))
                .filter(|(_, w)| {
                    planner.is_none_or(|job| {
                        retry_fits(
                            w.mib,
                            self.machine.minimum(w),
                            true,
                            (
                                self.machine.mib - job.spec.mib,
                                self.machine.threads - job.threads,
                                self.machine.jobs,
                            ),
                        )
                    })
                })
                .min_by_key(|(_, w)| priority(w))
                .map(|(i, _)| i);
            let mut retry_slack = None;
            if let Some(i) = retry {
                let retry = &self.pending[i];
                let minimum = self.machine.minimum(retry);
                let proof = self.planner != Some(retry.key);
                if retry_fits(
                    retry.mib,
                    minimum,
                    proof,
                    (free_mib, free_threads, self.machine.jobs - used.2),
                ) {
                    let spec = self.pending.swap_remove(i);
                    let threads = self.machine.preferred(&spec).min(free_threads);
                    self.retry_wait = None;
                    self.launch(spec, threads)?;
                    continue;
                }
                if self
                    .retry_wait
                    .as_ref()
                    .is_none_or(|(key, _)| *key != retry.key)
                {
                    self.retry_wait = Some((
                        retry.key,
                        self.active
                            .iter()
                            .filter(|job| self.planner != Some(job.spec.key))
                            .map(|job| job.spec.key)
                            .collect(),
                    ));
                }
                // Backfill only with capacity the retry will not need after
                // the jobs that currently block it have drained.
                let blockers = &self.retry_wait.as_ref().unwrap().1;
                let after_drain = self
                    .active
                    .iter()
                    .filter(|job| blockers.contains(&job.spec.key))
                    .fold(
                        (free_mib, free_threads, self.machine.jobs - used.2),
                        |free, job| (free.0 + job.spec.mib, free.1 + job.threads, free.2 + 1),
                    );
                retry_slack = Some((
                    after_drain.0.saturating_sub(retry.mib),
                    after_drain.1.saturating_sub(minimum),
                    after_drain.2.saturating_sub(usize::from(proof)),
                ));
            } else if self.retry_wait.as_ref().is_some_and(|(key, _)| {
                !self
                    .pending
                    .iter()
                    .any(|work| work.retry && work.key == *key)
            }) {
                // A planner grow can temporarily park this retry. Keep its
                // blocker set so a later shrink cannot turn backfill into
                // more work the retry has to wait on.
                self.retry_wait = None;
            }
            let mut reason = "dependencies";
            // If one small K completion would admit a large queued K, keep
            // that slot available. Otherwise a succession of small jobs can
            // leave the largest branch until the very end of a run.
            let runway = self
                .pending
                .iter()
                .filter(|w| !w.retry && w.key.0 == "kernel" && ready(w))
                .max_by_key(|w| w.mib)
                .filter(|w| w.mib > self.machine.mib / 2 && w.mib > free_mib)
                .and_then(|w| {
                    self.active
                        .iter()
                        .filter(|active| {
                            active.spec.mib <= self.machine.mib / 2
                                && (active.spec.key.0 == "kernel"
                                    || !kernel_running
                                        && matches!(
                                            active.spec.key.0,
                                            "link" | "early-join" | "join"
                                        ))
                        })
                        .map(|active| free_mib + active.spec.mib)
                        .filter(|available| *available >= w.mib)
                        .min()
                        .map(|available| available - w.mib)
                });
            let eligible = self
                .pending
                .iter()
                .enumerate()
                .filter(|(_, w)| !w.retry && ready(w))
                .filter(|(_, w)| {
                    if retry_slack.is_some_and(|(mib, threads, jobs)| {
                        w.mib > mib
                            || self.machine.minimum(w) > threads
                            || (jobs == 0 && self.planner != Some(w.key))
                    }) {
                        reason = "retry_runway";
                        return false;
                    }
                    if runway.is_some_and(|offset| offset < w.mib) {
                        reason = "kernel_runway";
                        return false;
                    }
                    if w.mib > free_mib {
                        reason = "memory";
                        return false;
                    }
                    if used.2 >= self.machine.jobs && self.planner != Some(w.key) {
                        reason = "job_limit";
                        return false;
                    }
                    let minimum = self.machine.minimum(w);
                    if free_threads < minimum {
                        reason = "threads";
                        return false;
                    }
                    true
                })
                .min_by_key(|(_, w)| priority(w))
                .map(|(i, _)| i);
            let Some(i) = eligible else {
                return Ok(reason);
            };
            let spec = self.pending.swap_remove(i);
            let lend_threads = retry_slack.map_or(free_threads, |(_, t, _)| t.min(free_threads));
            let mut threads = self.machine.preferred(&spec).min(lend_threads);
            if matches!(spec.key.0, "kernel" | "join" | "early-join" | "link") {
                let mut candidates: Vec<_> = self
                    .pending
                    .iter()
                    .filter(|w| {
                        w.preview.is_none()
                            && !w.retry
                            && ready(w)
                            && matches!(w.key.0, "kernel" | "join" | "early-join" | "link")
                    })
                    .collect();
                candidates.sort_by_key(|w| (w.mib, priority(w)));
                let mut ram = free_mib - spec.mib;
                let min = self.machine.minimum(&spec);
                let mut available = free_threads - min;
                let mut share = 1;
                for other in candidates {
                    if used.2 + share >= self.machine.jobs || other.mib > ram {
                        break;
                    }
                    let needed = self.machine.minimum(other);
                    if needed <= available {
                        ram -= other.mib;
                        available -= needed;
                        share += 1;
                    }
                }
                if share == 1 && self.planner.is_none() {
                    let finite_loan =
                        !self.active.is_empty() && self.pending.iter().any(|w| w.key.0 == "kernel");
                    threads = lend_threads.min(self.machine.cores);
                    if finite_loan {
                        threads = threads.min(self.machine.preferred(&spec).saturating_add(2));
                    }
                } else {
                    threads = threads
                        .min(free_threads.div_ceil(share))
                        .min(min + available)
                        .max(min);
                }
            }
            self.launch(spec, threads)?;
        }
    }

    fn progress(&mut self, force: bool) {
        let now = Instant::now();
        if force || now >= self.next_progress {
            let secs = self.start.elapsed().as_secs_f64();
            let (mib, threads, jobs) = self.resources();
            let count = |stage| self.done.iter().filter(|(kind, _)| *kind == stage).count();
            eprintln!(
                "{}",
                serde_json::json!({"event": "prove_progress",
                    "planned": self.batches.len(), "proved": count("kernel"), "links": count("link"), "joins": count("join"),
                    "proof_jobs": jobs, "running": self.active.len(), "committed_mib": mib, "machine_mib": self.machine.mib,
                    "committed_threads": threads, "seconds": secs,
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
        }
    }
}

impl Scopes<'_> {
    pub(crate) fn schedule(
        &self,
        cached: Option<&StoredPlan>,
        prepare: Option<&'static str>,
        budget: Budget,
        partial: bool,
        timings: &mut RunTimings,
        commit_plan: impl FnOnce() -> Result<()>,
    ) -> Result<(Option<StoredPlan>, Result<()>)> {
        check_interrupted()?;
        let machine = Machine::new(self)?;
        let (out, events) = mpsc::channel();
        let start = Instant::now();
        let mut q = Queue {
            scopes: self,
            budget,
            machine,
            active: vec![],
            pending: vec![],
            done: BTreeSet::new(),
            batches: vec![],
            previews: vec![],
            preview_ids: vec![],
            depth: BTreeMap::new(),
            failed: BTreeMap::new(),
            planner: prepare.map(|kind| (kind, 0)),
            planner_scope: None,
            retry_wait: None,
            partial,
            out,
            events,
            start,
            next_progress: start,
            proving: None,
            proved_rows: 0,
        };
        let mut planned = None;
        let mut commit_plan = Some(commit_plan);
        if let Some(key) = q.planner {
            let full = budget.memory_mib.min(q.machine.mib);
            q.pending.push(Work::new(
                key,
                q.machine.planning_mib(budget),
                full,
                vec![],
                vec![],
            ));
            let suggest = (q.machine.mib.saturating_sub(6144) / 2).saturating_mul(1024) / 25;
            if suggest >= 10_000 {
                eprintln!(
                    "Suggested --rows for this machine: {}",
                    suggest / 10_000 * 10_000
                );
            }
        } else {
            q.plan(cached.ok_or_else(|| eyre!("missing proof plan"))?, false)?;
        }
        let outcome = loop {
            check_interrupted()?;
            while let Ok(event) = q.events.try_recv() {
                q.receive(event)?;
            }
            let mut i = 0;
            while i < q.active.len() {
                if let Some(status) = q.active[i].child.try_wait()? {
                    if q.complete(i, status, timings)? {
                        q.planner = None;
                        timings.add(prepare.unwrap(), start);
                        let plan = load(self.run)?;
                        if plan.batches.is_empty()
                            || (!partial && !plan.inventory.excluded.is_empty())
                        {
                            commit_plan.take().unwrap()()?;
                            check_interrupted()?;
                            return Ok((Some(plan), Ok(())));
                        }
                        q.plan(&plan, true)?;
                        commit_plan.take().unwrap()()?;
                        planned = Some(plan);
                    }
                } else {
                    i += 1;
                }
            }
            let reason = q.admit()?;
            let (_, threads, jobs) = q.resources();
            timings.peak_proof_jobs = timings.peak_proof_jobs.max(jobs);
            q.progress(false);
            if q.active.is_empty() {
                if let Some((index, error)) = q.failed.pop_first() {
                    ensure!(
                        q.planner.is_none(),
                        "planner not complete for partial recovery"
                    );
                    ensure!(
                        (0..index).all(|i| q.done.contains(&("kernel", i))),
                        "lower-index kernel jobs have not finished before recovering batch {index}"
                    );
                    break Err(error);
                }
                ensure!(
                    q.pending.is_empty(),
                    "no ready job fits {} MiB and {} threads ({reason})",
                    q.machine.mib,
                    q.machine.threads
                );
                break Ok(());
            }
            let waiting = Instant::now();
            if let Ok(event) = q.events.recv_timeout(Duration::from_millis(150)) {
                q.receive(event)?;
            }
            *timings.idle_slot_seconds.entry(reason).or_default() +=
                (q.machine.threads - threads) as f64 * waiting.elapsed().as_secs_f64();
        };
        check_interrupted()?;
        q.progress(true);
        if let Some(plan) = &planned {
            if let Err(error) = plan.jobs.prune(self.run) {
                eprintln!("cannot prune obsolete job files: {error:#}");
            }
            if let Err(error) = prune_certificates(plan, self.run) {
                eprintln!("cannot prune unreferenced certificates: {error:#}");
            }
        }
        if let Some(started) = q.proving {
            timings.proving_seconds += started.elapsed().as_secs_f64();
            timings.proving_busy_cores = ["kernel", "link", "join", "final"]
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
