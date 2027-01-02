use serde::Serialize;
use std::{
    cell::RefCell,
    collections::BTreeMap,
    path::Path,
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Default, Serialize)]
struct Usage {
    user_seconds: f64,
    system_seconds: f64,
    minor_faults: i64,
    major_faults: i64,
}

fn usage(who: libc::c_int) -> (Usage, i64) {
    // SAFETY: getrusage writes to an initialized, correctly aligned rusage.
    let mut r: libc::rusage = unsafe { std::mem::zeroed() };
    assert_eq!(unsafe { libc::getrusage(who, &mut r) }, 0);
    let seconds = |t: libc::timeval| t.tv_sec as f64 + t.tv_usec as f64 * 1e-6;
    (
        Usage {
            user_seconds: seconds(r.ru_utime),
            system_seconds: seconds(r.ru_stime),
            minor_faults: r.ru_minflt,
            major_faults: r.ru_majflt,
        },
        r.ru_maxrss,
    )
}

impl Usage {
    fn since(self, before: Self) -> Self {
        Self {
            user_seconds: self.user_seconds - before.user_seconds,
            system_seconds: self.system_seconds - before.system_seconds,
            minor_faults: self.minor_faults - before.minor_faults,
            major_faults: self.major_faults - before.major_faults,
        }
    }

    fn add(&mut self, other: Self) {
        self.user_seconds += other.user_seconds;
        self.system_seconds += other.system_seconds;
        self.minor_faults += other.minor_faults;
        self.major_faults += other.major_faults;
    }
}

#[derive(Default, Serialize)]
struct Phase {
    seconds: f64,
    #[serde(flatten)]
    usage: Usage,
}

const PHASES: [&str; 8] = [
    "keygen",
    "input_read",
    "descriptor_read",
    "native_check",
    "trace",
    "prove",
    "self_verify",
    "output_write",
];

pub(crate) struct Job {
    start: Instant,
    before: Usage,
    phases: RefCell<BTreeMap<&'static str, Phase>>,
}

impl Job {
    pub(crate) fn start() -> Self {
        Self {
            start: Instant::now(),
            before: usage(libc::RUSAGE_SELF).0,
            phases: RefCell::new(
                PHASES
                    .into_iter()
                    .map(|name| (name, Phase::default()))
                    .collect(),
            ),
        }
    }

    pub(crate) fn measure<T>(&self, name: &'static str, f: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let before = usage(libc::RUSAGE_SELF).0;
        let result = f();
        let elapsed = start.elapsed().as_secs_f64();
        let delta = usage(libc::RUSAGE_SELF).0.since(before);
        self.add(name, elapsed, delta);
        result
    }

    fn add(&self, name: &'static str, seconds: f64, delta: Usage) {
        let mut phases = self.phases.borrow_mut();
        let phase = phases.entry(name).or_default();
        phase.seconds += seconds;
        phase.usage.add(delta);
    }

    pub(crate) fn report(self, stage: &str, index: usize, created: Option<bool>, scope: &Path) {
        let seconds = self.start.elapsed().as_secs_f64();
        let (end, rss_kib) = usage(libc::RUSAGE_SELF);
        let children = usage(libc::RUSAGE_CHILDREN).0;
        let usage = end.since(self.before);
        let phases = self.phases.into_inner();
        let accounted: f64 = phases.values().map(|phase| phase.seconds).sum();
        let scope_peak = std::fs::read_to_string(scope.join("memory.peak"))
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok());
        println!(
            "{}",
            serde_json::json!({
                "event": "job", "stage": stage, "index": index,
                "created": created, "success": created.is_some(),
                "seconds": seconds, "phases": phases,
                "other_seconds": (seconds - accounted).max(0.0),
                "user_seconds": usage.user_seconds, "system_seconds": usage.system_seconds,
                "minor_faults": usage.minor_faults, "major_faults": usage.major_faults,
                "child_usage": children,
                "peak_rss_bytes": rss_kib * 1024, "scope_peak_bytes": scope_peak,
            })
        );
    }
}

pub(crate) struct Progress {
    stage: &'static str,
    start: Instant,
    next: Instant,
}

impl Progress {
    pub(crate) fn new(stage: &'static str) -> Self {
        let start = Instant::now();
        Self {
            stage,
            start,
            next: start,
        }
    }

    pub(crate) fn update(&mut self, done: usize, total: usize, rows: u64) {
        self.update_with(done, total, rows, |event| eprintln!("{event}"));
    }

    pub(crate) fn update_with(
        &mut self,
        done: usize,
        total: usize,
        rows: u64,
        emit: impl FnOnce(serde_json::Value),
    ) {
        let now = Instant::now();
        if done == total || now >= self.next {
            emit(serde_json::json!({
                "event": "plan_progress", "stage": self.stage, "units_done": done,
                "units_total": total, "rows": rows, "seconds": (now - self.start).as_secs_f64(),
            }));
            self.next = now + Duration::from_secs(10);
        }
    }
}

#[derive(Debug, Default, Serialize)]
pub struct RunTimings {
    pub seconds: f64,
    pub stage_seconds: BTreeMap<&'static str, f64>,
    pub jobs: BTreeMap<&'static str, JobTotals>,
    pub estimated_singleton_rows: u64,
    pub packed_rows: u64,
    pub units: usize,
    pub batches: usize,
    pub estimated_singleton_rows_per_second: f64,
}

#[derive(Debug, Default, Serialize)]
pub struct JobTotals {
    pub count: usize,
    pub busy_seconds: f64,
    pub core_seconds: f64,
}

impl RunTimings {
    pub(crate) fn add(&mut self, stage: &'static str, start: Instant) {
        *self.stage_seconds.entry(stage).or_default() += start.elapsed().as_secs_f64();
    }

    /// Time a worker that is reaped before `run` returns.
    pub(crate) fn job<T>(&mut self, kind: &'static str, run: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let before = usage(libc::RUSAGE_CHILDREN).0;
        let result = run();
        let cpu = usage(libc::RUSAGE_CHILDREN).0.since(before);
        let totals = self.jobs.entry(kind).or_default();
        totals.count += 1;
        totals.busy_seconds += start.elapsed().as_secs_f64();
        totals.core_seconds += cpu.user_seconds + cpu.system_seconds;
        result
    }
}
