use super::{
    checked_boundary, Budget, MeasuredBoundary, Mode, PhaseTimer, Selection, Source, Unit, Words,
    Work, WorkerLimit,
};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    os::unix::net::UnixStream,
    path::Path,
    time::Duration,
};

// This is a transport fault. Ordinary recorder refusals are sent in Reply.
#[derive(Debug)]
pub(super) struct WorkerFailure(pub eyre::Report);

impl std::fmt::Display for WorkerFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:#}", self.0)
    }
}

impl std::error::Error for WorkerFailure {}

// Reserve for the recorder's stack and private pages in addition to the
// variable trace estimate. The prover's working-set reserve does not apply.
const WORKER_FLOOR_MIB: u64 = 256;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Reply {
    index: usize,
    elapsed: Duration,
    boundary: std::result::Result<MeasuredBoundary, String>,
}

fn send(socket: &UnixStream, value: &impl Serialize) -> Result<()> {
    let bytes = serde_json::to_vec(value)?;
    let mut socket = socket;
    socket.write_all(&(bytes.len() as u64).to_le_bytes())?;
    socket.write_all(&bytes)?;
    Ok(())
}

fn receive<T: DeserializeOwned>(socket: &mut BufReader<UnixStream>) -> Result<Option<T>> {
    if socket.fill_buf()?.is_empty() {
        return Ok(None);
    }
    let mut size = [0; 8];
    socket.read_exact(&mut size)?;
    let mut frame = socket.take(u64::from_le_bytes(size));
    let value = T::deserialize(&mut serde_json::Deserializer::from_reader(&mut frame))?;
    ensure!(
        frame.limit() == 0,
        "worker frame length does not match its payload"
    );
    Ok(Some(value))
}

fn work(
    parent: libc::pid_t,
    socket: UnixStream,
    source: &mut Source,
    units: &[Unit],
    budget: Budget,
) -> Result<()> {
    // Linux clears the parent-death signal on fork. Check for a racing exit.
    if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } == -1 {
        return Err(io::Error::last_os_error().into());
    }
    ensure!(unsafe { libc::getppid() } == parent, "planner exited");
    // This is the sole thread in the child, before any Rayon initialization.
    std::env::set_var("RAYON_NUM_THREADS", "1");
    let mut socket = BufReader::new(socket);
    while let Some(index) = receive::<usize>(&mut socket)? {
        ensure!(index < units.len(), "invalid singleton index {index}");
        let mut phase = PhaseTimer::start();
        let boundary = checked_boundary(source, units, &[index], budget, &mut phase)
            .map_err(|e| e.to_string());
        send(
            socket.get_ref(),
            &Reply {
                index,
                elapsed: phase.elapsed(),
                boundary,
            },
        )?;
    }
    Ok(())
}

struct Worker {
    pid: Option<libc::pid_t>,
    socket: BufReader<UnixStream>,
}

impl Worker {
    fn wait(&mut self) -> io::Result<()> {
        let pid = self.pid.expect("unreaped singleton worker");
        loop {
            let ret = unsafe { libc::waitpid(pid, std::ptr::null_mut(), 0) };
            if ret == pid {
                self.pid = None;
                return Ok(());
            }
            let err = io::Error::last_os_error();
            if err.kind() != io::ErrorKind::Interrupted {
                if err.raw_os_error() == Some(libc::ECHILD) {
                    self.pid = None;
                }
                return Err(err);
            }
        }
    }
}

pub(super) struct SingletonWorkers {
    workers: Vec<Worker>,
    candidates: Vec<usize>,
    limit: WorkerLimit,
    memory_limit: Option<usize>,
    pub(super) windows: usize,
    pub(super) requests: usize,
    pub(super) max_window: usize,
    replies: BTreeMap<usize, Reply>,
}

impl SingletonWorkers {
    pub(super) fn start(
        source: &mut Source,
        units: &[Unit],
        budget: Budget,
        selection: &Selection,
        base: &HashSet<Words>,
        limit: WorkerLimit,
        startup: &mut Duration,
    ) -> Option<Self> {
        let mut count = limit.requested.min(selection.first.unwrap_or(usize::MAX));
        if count <= 1 {
            limit.report(1, "selection admits at most one unit");
            return None;
        }
        let candidates = units
            .iter()
            .enumerate()
            .filter(|(_, unit)| {
                // Possible candidates only. The coordinator still decides eligibility.
                unit.reason.is_none()
                    && unit.cores.iter().any(|core| !base.contains(core))
                    && (selection.names.is_empty()
                        || unit
                            .entries
                            .iter()
                            .any(|e| selection.names.contains(&e.name)))
            })
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        count = count.min(candidates.len());
        let mut reason = "candidate count or --first limit";
        if limit.automatic && count > 1 {
            let headroom = match memory_headroom_mib() {
                Ok(headroom) => headroom,
                Err(error) => {
                    limit.report(1, &format!("cannot read memory headroom: {error}"));
                    return None;
                }
            };
            let slots = (headroom / WORKER_FLOOR_MIB) as usize;
            if slots < count {
                count = slots;
                reason = "available memory for singleton workers";
            }
        }
        if count <= 1 {
            limit.report(1, reason);
            return None;
        }

        // The pinned kernel keygen is serial. Share its model with the children,
        // and check again after setup in case a dependency starts threads.
        let mut phase = PhaseTimer::start();
        if !single_threaded() {
            limit.report(1, "cannot verify a single-threaded loader");
            return None;
        }
        source.costs(&mut phase);
        if !single_threaded() {
            limit.report(1, "cost-model setup left a multithreaded loader");
            return None;
        }
        // Retain wait statuses even when the launcher ignored SIGCHLD.
        if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_DFL) } == libc::SIG_ERR {
            limit.report(
                1,
                &format!(
                    "cannot enable worker reaping: {}",
                    io::Error::last_os_error()
                ),
            );
            return None;
        }
        source.env.store.separate_input_index();
        let mut this = Self {
            workers: Vec::with_capacity(count),
            candidates,
            replies: BTreeMap::new(),
            limit,
            memory_limit: None,
            windows: 0,
            requests: 0,
            max_window: 0,
        };
        let parent = unsafe { libc::getpid() };
        for _ in 0..count {
            let (local, child) = match UnixStream::pair() {
                Ok(pair) => pair,
                Err(err) => {
                    limit.report(1, &format!("cannot open worker sockets: {err}"));
                    return None;
                }
            };
            // The standalone CLI owns the still single-threaded process.
            let pid = unsafe { libc::fork() };
            if pid == 0 {
                drop(local);
                this.workers.clear();
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    work(parent, child, source, units, budget)
                }));
                if let Ok(Err(err)) = &result {
                    let _ = writeln!(io::stderr().lock(), "singleton worker: {err:#}");
                }
                unsafe { libc::_exit(i32::from(!matches!(result, Ok(Ok(()))))) };
            }
            if pid < 0 {
                let err = io::Error::last_os_error();
                limit.report(1, &format!("cannot fork a worker: {err}"));
                return None;
            }
            drop(child);
            this.workers.push(Worker {
                pid: Some(pid),
                socket: BufReader::new(local),
            });
        }
        if count < limit.requested {
            limit.report(count, reason);
        }
        *startup += phase.elapsed();
        Some(this)
    }

    pub(super) fn record(
        &mut self,
        index: usize,
        units: &[Unit],
        mode: Mode,
        available: &HashSet<Words>,
        remaining: Option<usize>,
        worker_elapsed: &mut Duration,
    ) -> Result<Result<MeasuredBoundary>> {
        if !self.replies.contains_key(&index) {
            self.record_window(index, units, mode, available, remaining, worker_elapsed)
                .map_err(WorkerFailure)?;
        }
        let reply = self.replies.remove(&index).ok_or_else(|| {
            WorkerFailure(eyre!("missing singleton worker reply for unit {index}"))
        })?;
        Ok(reply.boundary.map_err(eyre::Report::msg))
    }

    fn record_window(
        &mut self,
        first: usize,
        units: &[Unit],
        mode: Mode,
        available: &HashSet<Words>,
        remaining: Option<usize>,
        worker_elapsed: &mut Duration,
    ) -> Result<()> {
        let headroom = if self.limit.automatic {
            memory_headroom_mib()?
        } else {
            u64::MAX
        };
        let mut indices = Vec::with_capacity(self.workers.len());
        let mut reserved = 0u64;
        let mut memory_limit = None;
        let start = self.candidates.partition_point(|&index| index < first);
        // Bound how far ahead ready results may be buffered. After a window
        // drains, an unresolved candidate can get its own slot when requested.
        for &index in self.candidates[start..]
            .iter()
            .take(self.workers.len().saturating_mul(2))
        {
            if indices.len() == self.workers.len()
                || remaining.is_some_and(|remaining| index - first >= remaining)
            {
                break;
            }
            // Availability only grows. Count every intervening index against
            // --first because a serial cut can also admit a unit.
            if self.replies.contains_key(&index)
                || (mode == Mode::Strict
                    && units[index].deps.iter().any(|dep| !available.contains(dep)))
            {
                continue;
            }
            let mib = WORKER_FLOOR_MIB
                + units[index]
                    .work
                    .mib()
                    .saturating_sub(Work::default().mib());
            if !indices.is_empty() && reserved.saturating_add(mib) > headroom {
                if self.memory_limit != Some(indices.len()) {
                    self.limit
                        .report(indices.len(), "available memory for this singleton window");
                }
                memory_limit = Some(indices.len());
                break;
            }
            reserved = reserved.saturating_add(mib);
            let worker = &self.workers[indices.len()];
            let pid = worker.pid.expect("running singleton worker");
            send(worker.socket.get_ref(), &index)
                .wrap_err_with(|| format!("singleton worker {pid} failed sending unit {index}"))?;
            indices.push(index);
        }
        self.memory_limit = memory_limit;
        self.windows += 1;
        self.requests += indices.len();
        self.max_window = self.max_window.max(indices.len());
        for (worker, index) in self.workers.iter_mut().zip(indices) {
            let pid = worker.pid.expect("running singleton worker");
            let reply: Reply = receive(&mut worker.socket)
                .and_then(|reply| reply.ok_or_eyre("worker exited without a reply"))
                .wrap_err_with(|| {
                    format!("singleton worker {pid} failed recording unit {index}")
                })?;
            ensure!(
                reply.index == index,
                "singleton worker {pid} returned unit {} for requested unit {index}",
                reply.index
            );
            *worker_elapsed += reply.elapsed;
            self.replies.insert(index, reply);
        }
        Ok(())
    }

    pub(super) fn finish(self) -> Result<()> {
        ensure!(
            self.replies.is_empty(),
            "unconsumed singleton worker replies"
        );
        // No work remains. Drop sends SIGKILL even to a stopped idle worker.
        Ok(())
    }
}

impl Drop for SingletonWorkers {
    fn drop(&mut self) {
        for worker in &self.workers {
            if let Some(pid) = worker.pid {
                unsafe { libc::kill(pid, libc::SIGKILL) };
            }
        }
        for worker in &mut self.workers {
            if worker.pid.is_some() {
                let _ = worker.wait();
            }
        }
    }
}

fn single_threaded() -> bool {
    fs::read_dir("/proc/self/task")
        .and_then(|tasks| tasks.collect::<io::Result<Vec<_>>>())
        .is_ok_and(|tasks| tasks.len() == 1)
}

fn memory_headroom_mib() -> Result<u64> {
    let meminfo = fs::read_to_string("/proc/meminfo")?;
    let available = meminfo
        .lines()
        .find_map(|line| line.strip_prefix("MemAvailable:"))
        .and_then(|value| value.trim().strip_suffix(" kB"))
        .ok_or_else(|| eyre!("missing host MemAvailable"))?
        .parse::<u64>()?;
    let mut available_mib = available / 1024;
    // A systemd scope can impose a smaller limit than the host's memory.
    if let Ok(cgroups) = fs::read_to_string("/proc/self/cgroup") {
        if let Some(group) = cgroups.lines().find_map(|line| line.strip_prefix("0::/")) {
            let group = Path::new("/sys/fs/cgroup").join(group);
            for ancestor in group
                .ancestors()
                .take_while(|p| p.starts_with("/sys/fs/cgroup"))
            {
                let read = |name| {
                    fs::read_to_string(ancestor.join(name))
                        .ok()?
                        .trim()
                        .parse::<u64>()
                        .ok()
                };
                if let (Some(max), Some(current)) = (read("memory.max"), read("memory.current")) {
                    // The cgroup includes cached file pages it can reclaim as
                    // workers fault in anonymous pages.
                    let inactive_file = fs::read_to_string(ancestor.join("memory.stat"))
                        .ok()
                        .and_then(|stats| {
                            stats.lines().find_map(|line| {
                                line.strip_prefix("inactive_file ")?.parse::<u64>().ok()
                            })
                        })
                        .unwrap_or(0);
                    let working_set = current.saturating_sub(inactive_file);
                    available_mib = available_mib.min(max.saturating_sub(working_set) >> 20);
                }
            }
        }
    }
    Ok(available_mib)
}
