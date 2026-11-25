use super::{
    checked_boundary, Budget, MeasuredBoundary, PhaseTimer, Selection, Source, Unit, Words, Work,
    WorkerLimit,
};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    net::Shutdown,
    os::unix::net::UnixStream,
    path::Path,
    sync::mpsc::{self, Receiver, Sender},
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

// This is a transport fault. Ordinary recorder refusals are sent in Reply.
#[derive(Debug)]
pub(super) struct WorkerFailure(pub eyre::Report, pub SingletonQueueStats);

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
    growth_mib: Option<u64>,
) -> Result<()> {
    // Linux clears the parent-death signal on fork. Check for a racing exit.
    if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } == -1 {
        return Err(io::Error::last_os_error().into());
    }
    ensure!(unsafe { libc::getppid() } == parent, "planner exited");
    // Prefer losing an isolated recording if the kernel has to reclaim memory.
    let _ = fs::write("/proc/self/oom_score_adj", "1000");
    let no_core = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    unsafe { libc::setrlimit(libc::RLIMIT_CORE, &no_core) };
    if let Some(growth_mib) = growth_mib {
        limit_address_growth(growth_mib)?;
    }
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

// Charge allocations above the inherited mapping separately from the shared
// export. This is a virtual address ceiling, not a private RSS measurement.
fn limit_address_growth(growth_mib: u64) -> Result<()> {
    let status = fs::read_to_string("/proc/self/status")?;
    let inherited_kib = status
        .lines()
        .find_map(|line| line.strip_prefix("VmSize:"))
        .and_then(|value| value.trim().strip_suffix(" kB"))
        .ok_or_eyre("missing worker VmSize")?
        .parse::<u64>()?;
    let ceiling = inherited_kib
        .saturating_mul(1024)
        .saturating_add(growth_mib.saturating_mul(1 << 20));
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    if unsafe { libc::getrlimit(libc::RLIMIT_AS, &mut limit) } != 0 {
        return Err(io::Error::last_os_error().into());
    }
    limit.rlim_cur = limit.rlim_cur.min(ceiling as libc::rlim_t);
    if unsafe { libc::setrlimit(libc::RLIMIT_AS, &limit) } != 0 {
        return Err(io::Error::last_os_error().into());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
pub struct SingletonQueueStats {
    pub workers: usize,
    pub dispatched: usize,
    pub collected: usize,
    pub used: usize,
    pub discarded: usize,
    pub discarded_faults: usize,
    pub cancelled: usize,
    pub max_in_flight: usize,
    pub coordinator_recordings: usize,
    pub serial_retries: usize,
    pub busy: Duration,
    pub wall: Duration,
    pub recording: Duration,
}

struct Job {
    index: usize,
    mib: u64,
    start: Instant,
}

struct Completion {
    slot: usize,
    index: usize,
    end: Instant,
    reply: Result<Reply>,
}

struct Worker {
    pid: Option<libc::pid_t>,
    socket: UnixStream,
    dispatch: Option<Sender<usize>>,
    bridge: Option<JoinHandle<()>>,
    job: Option<Job>,
}

impl Worker {
    fn new(pid: libc::pid_t, socket: UnixStream) -> Self {
        Self {
            pid: Some(pid),
            socket,
            dispatch: None,
            bridge: None,
            job: None,
        }
    }

    fn bridge(&mut self, slot: usize, complete: Sender<Completion>) -> Result<()> {
        let (dispatch, tasks) = mpsc::channel();
        let mut socket = BufReader::new(self.socket.try_clone()?);
        let worker = self
            .pid
            .map_or_else(|| format!("slot {slot}"), |pid| pid.to_string());
        self.bridge = Some(thread::Builder::new().spawn(move || {
            for index in tasks {
                let exchange = || -> Result<Reply> {
                    send(socket.get_ref(), &index).wrap_err("sending request")?;
                    let reply: Reply =
                        receive(&mut socket)?.ok_or_eyre("worker exited without a reply")?;
                    ensure!(
                        reply.index == index,
                        "returned unit {} instead of {index}",
                        reply.index
                    );
                    Ok(reply)
                };
                let reply = std::panic::catch_unwind(std::panic::AssertUnwindSafe(exchange))
                    .unwrap_or_else(|_| Err(eyre!("worker I/O bridge panicked")))
                    .wrap_err_with(|| {
                        format!("singleton worker {worker} failed recording unit {index}")
                    });
                let failed = reply.is_err();
                if complete
                    .send(Completion {
                        slot,
                        index,
                        end: Instant::now(),
                        reply,
                    })
                    .is_err()
                    || failed
                {
                    break;
                }
            }
        })?);
        self.dispatch = Some(dispatch);
        Ok(())
    }

    fn signal(&self, signal: libc::c_int) {
        if let Some(pid) = self.pid {
            unsafe { libc::kill(pid, signal) };
        }
    }

    fn terminate(&mut self) {
        self.signal(libc::SIGKILL);
        // Wake the bridge independently of child exit and of any partial reply.
        let _ = self.socket.shutdown(Shutdown::Both);
        self.dispatch.take();
    }

    fn reap(&mut self) {
        if let Some(bridge) = self.bridge.take() {
            let _ = bridge.join();
        }
        if let Some(pid) = self.pid.take() {
            loop {
                if unsafe { libc::waitpid(pid, std::ptr::null_mut(), 0) } >= 0
                    || io::Error::last_os_error().kind() != io::ErrorKind::Interrupted
                {
                    break;
                }
            }
        }
    }
}

pub(super) struct SingletonWorkers {
    workers: Vec<Worker>,
    complete: Receiver<Completion>,
    candidates: Vec<usize>,
    cursor: usize,
    next: usize,
    limit: WorkerLimit,
    memory_limit: Option<usize>,
    growth_mib: Option<u64>,
    reported_growth_limit: bool,
    stats: SingletonQueueStats,
    start: Instant,
    replies: BTreeMap<usize, Result<Reply>>,
}

pub(super) fn recording_mib(work: Work) -> u64 {
    WORKER_FLOOR_MIB + work.mib().saturating_sub(Work::default().mib())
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
        if selection.first == Some(0) {
            limit.report(1, "selection requests zero units");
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
        let mut count = limit.requested.min(candidates.len());
        let mut reason = "candidate count";
        let mut growth_mib = None;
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
            if count > 1 {
                growth_mib = Some((headroom / count as u64).min(budget.memory_mib));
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
        let (complete, receiver) = mpsc::channel();
        let mut this = Self {
            workers: Vec::with_capacity(count),
            complete: receiver,
            candidates,
            cursor: 0,
            next: 0,
            limit,
            memory_limit: None,
            growth_mib,
            reported_growth_limit: false,
            stats: SingletonQueueStats {
                workers: count,
                ..Default::default()
            },
            start: Instant::now(),
            replies: BTreeMap::new(),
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
                // Speculative crashes are observed through the socket. If needed,
                // the serial retry reports any recorder failure on the real stderr.
                if let Ok(sink) = fs::OpenOptions::new().write(true).open("/dev/null") {
                    use std::os::fd::AsRawFd;
                    unsafe { libc::dup2(sink.as_raw_fd(), libc::STDERR_FILENO) };
                }
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    work(parent, child, source, units, budget, growth_mib)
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
            this.workers.push(Worker::new(pid, local));
        }
        // Start I/O threads only after the last fork from the main thread.
        for (slot, worker) in this.workers.iter_mut().enumerate() {
            if let Err(err) = worker.bridge(slot, complete.clone()) {
                limit.report(1, &format!("cannot start worker I/O: {err}"));
                return None;
            }
        }
        this.start = Instant::now();
        if count < limit.requested {
            limit.report(count, reason);
        }
        *startup += phase.elapsed();
        Some(this)
    }

    // Selection can advance without asking for a recording. No IPC wait
    // is allowed on this path, including when the worker is still running.
    pub(super) fn advance(&mut self, index: usize, units: &[Unit], speculate: bool) {
        self.cursor = index;
        self.next = self
            .next
            .max(self.candidates.partition_point(|&i| i < index));
        self.collect();
        while self
            .replies
            .first_key_value()
            .is_some_and(|(&i, _)| i < index)
        {
            let (_, result) = self.replies.pop_first().unwrap();
            self.stats.discarded_faults += usize::from(result.is_err());
        }
        if speculate {
            self.fill(units);
        }
    }

    pub(super) fn record(
        &mut self,
        index: usize,
        units: &[Unit],
    ) -> Result<Option<Result<MeasuredBoundary>>> {
        loop {
            if let Some(reply) = self.replies.remove(&index) {
                match reply {
                    Ok(reply) => {
                        self.stats.used += 1;
                        return Ok(Some(reply.boundary.map_err(eyre::Report::msg)));
                    }
                    Err(error) => return Err(WorkerFailure(error, self.stop()).into()),
                }
            }
            if !self
                .workers
                .iter()
                .any(|w| w.job.as_ref().is_some_and(|job| job.index == index))
            {
                // A hung skipped job can occupy a worker forever. An undispatched
                // request can always be checked by the coordinator instead.
                if self.stats.coordinator_recordings == 0
                    && self.workers.iter().all(|worker| worker.dispatch.is_none())
                {
                    self.limit.report(1, "no singleton workers remain");
                }
                self.stats.coordinator_recordings += 1;
                return Ok(None);
            }
            match self.complete.recv() {
                Ok(completion) => self.completed(completion),
                Err(error) => return Err(WorkerFailure(error.into(), self.stop()).into()),
            }
            self.collect();
            if !self.replies.get(&index).is_some_and(Result::is_err) {
                self.fill(units);
            }
        }
    }

    fn collect(&mut self) {
        while let Ok(completion) = self.complete.try_recv() {
            self.completed(completion);
        }
    }

    fn completed(&mut self, event: Completion) {
        let worker = &mut self.workers[event.slot];
        let Some(job) = worker.job.take() else {
            // A cut may have cancelled this job after the bridge sent its event.
            return;
        };
        debug_assert_eq!(job.index, event.index);
        self.stats.busy += event.end.saturating_duration_since(job.start);
        if let Ok(reply) = &event.reply {
            self.stats.collected += 1;
            self.stats.recording += reply.elapsed;
        } else {
            worker.terminate();
        }
        if event.index >= self.cursor {
            self.replies.insert(event.index, event.reply);
        } else {
            self.stats.discarded_faults += usize::from(event.reply.is_err());
        }
    }

    fn fill(&mut self, units: &[Unit]) {
        let beginning = self.candidates.partition_point(|&i| i < self.cursor);
        let horizon = beginning
            .saturating_add(self.workers.len().saturating_mul(2))
            .min(self.candidates.len());
        if self.next >= horizon {
            return;
        }
        let mut reserved = self.reserved();
        let mut memory = None;
        let mut in_flight = self.workers.iter().filter(|w| w.job.is_some()).count();
        for worker in &mut self.workers {
            if self.next == horizon {
                break;
            }
            let Some(dispatch) = worker.dispatch.as_ref().filter(|_| worker.job.is_none()) else {
                continue;
            };
            while self.next < horizon
                && self.growth_mib.is_some_and(|ceiling| {
                    recording_mib(units[self.candidates[self.next]].work) > ceiling
                })
            {
                if !self.reported_growth_limit {
                    self.limit.report(1, "using the coordinator for a recording above the worker address-space allowance");
                    self.reported_growth_limit = true;
                }
                self.next += 1;
            }
            if self.next == horizon {
                break;
            }
            let index = self.candidates[self.next];
            let mib = recording_mib(units[index].work);
            if self.limit.automatic {
                let headroom = *memory.get_or_insert_with(|| memory_headroom_mib().unwrap_or(0));
                if reserved.saturating_add(mib) > headroom {
                    if self.memory_limit != Some(in_flight) {
                        self.limit.report(
                            in_flight.max(1),
                            "available memory for singleton recordings",
                        );
                        self.memory_limit = Some(in_flight);
                    }
                    break;
                }
            }
            self.next += 1;
            let start = Instant::now();
            worker.job = Some(Job { index, mib, start });
            if dispatch.send(index).is_err() {
                // The bridge never received this job. The coordinator can
                // record it inline if selection eventually requests it.
                worker.job = None;
                worker.terminate();
                continue;
            }
            self.stats.dispatched += 1;
            in_flight += 1;
            reserved = reserved.saturating_add(mib);
        }
        self.stats.max_in_flight = self.stats.max_in_flight.max(in_flight);
    }

    fn reserved(&self) -> u64 {
        self.workers
            .iter()
            .filter_map(|w| w.job.as_ref())
            .fold(0, |sum, job| sum.saturating_add(job.mib))
    }

    pub(super) fn pause_for<T>(&mut self, reserve: u64, f: impl FnOnce() -> T) -> T {
        self.collect();
        let mut active_mib = self.reserved();
        if active_mib == 0 {
            return f();
        }
        let headroom = if self.limit.automatic {
            memory_headroom_mib().unwrap_or(0)
        } else {
            u64::MAX
        };
        let cancelled = self.stats.cancelled;
        while active_mib != 0 && active_mib.saturating_add(reserve) > headroom {
            let worker = self
                .workers
                .iter_mut()
                .filter(|w| w.job.is_some())
                .max_by_key(|w| {
                    let index = w.job.as_ref().unwrap().index;
                    (index < self.cursor, index)
                })
                .unwrap();
            let job = worker.job.take().unwrap();
            active_mib -= job.mib;
            self.stats.busy += job.start.elapsed();
            self.stats.cancelled += 1;
            worker.terminate();
            worker.reap();
        }
        if cancelled != self.stats.cancelled {
            let live = self.workers.iter().filter(|w| w.dispatch.is_some()).count();
            self.limit.report(
                live.max(1),
                "reclaimed speculative recording memory for coordinator work",
            );
        }
        for worker in &self.workers {
            if worker.job.is_some() {
                worker.signal(libc::SIGSTOP);
            }
        }
        let pause = Instant::now();
        let result = f();
        self.collect();
        // Exclude the pause from the remaining jobs' occupancy estimates.
        let paused = pause.elapsed();
        for worker in &mut self.workers {
            if let Some(job) = &mut worker.job {
                job.start += paused;
                worker.signal(libc::SIGCONT);
            }
        }
        result
    }

    pub(super) fn stop(&mut self) -> SingletonQueueStats {
        self.collect();
        for worker in &mut self.workers {
            if let Some(job) = worker.job.take() {
                self.stats.busy += job.start.elapsed();
                self.stats.cancelled += 1;
            }
            worker.terminate();
        }
        for worker in &mut self.workers {
            worker.reap();
        }
        self.stats.discarded_faults += self.replies.values().filter(|r| r.is_err()).count();
        self.replies.clear();
        self.stats.wall = self.start.elapsed();
        self.stats.discarded = self.stats.dispatched - self.stats.used;
        self.stats
    }
}

impl Drop for SingletonWorkers {
    fn drop(&mut self) {
        self.stop();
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

#[cfg(test)]
mod tests {
    use super::*;

    fn socket_pool(
        count: usize,
    ) -> Result<(SingletonWorkers, Vec<BufReader<UnixStream>>, [Unit; 2])> {
        let (complete, receiver) = mpsc::channel();
        let mut pool = SingletonWorkers {
            workers: Vec::new(),
            complete: receiver,
            candidates: vec![0, 1],
            cursor: 0,
            next: 0,
            limit: WorkerLimit {
                requested: count,
                automatic: false,
            },
            memory_limit: None,
            growth_mib: None,
            reported_growth_limit: false,
            stats: SingletonQueueStats {
                workers: count,
                ..Default::default()
            },
            start: Instant::now(),
            replies: BTreeMap::new(),
        };
        let mut endpoints = Vec::new();
        for slot in 0..count {
            let (socket, endpoint) = UnixStream::pair()?;
            endpoint.set_read_timeout(Some(Duration::from_secs(5)))?;
            pool.workers.push(Worker {
                pid: None,
                socket,
                dispatch: None,
                bridge: None,
                job: None,
            });
            pool.workers[slot].bridge(slot, complete.clone())?;
            endpoints.push(BufReader::new(endpoint));
        }
        let units = std::array::from_fn(|index| Unit {
            index,
            entries: vec![],
            cores: vec![],
            deps: vec![],
            work: Work::default(),
            reason: None,
        });
        Ok((pool, endpoints, units))
    }

    fn reply(socket: &UnixStream, index: usize) -> Result<()> {
        send(
            socket,
            &Reply {
                index,
                elapsed: Duration::from_millis(1),
                boundary: Ok((vec![], Work::default())),
            },
        )
    }

    #[test]
    fn skipped_partial_frame_does_not_block_other_work_or_cleanup() -> Result<()> {
        for count in [1, 2] {
            let (completed, done) = mpsc::channel();
            thread::spawn(move || {
                let result: Result<()> = (|| {
                    let (mut pool, mut sockets, units) = socket_pool(count)?;
                    pool.advance(0, &units, true);
                    assert_eq!(receive::<usize>(&mut sockets[0])?, Some(0));
                    // The skipped worker sends a header, then never sends a
                    // payload or closes the socket. The bridge blocks in read.
                    sockets[0].get_ref().write_all(&100u64.to_le_bytes())?;
                    if count == 2 {
                        assert_eq!(receive::<usize>(&mut sockets[1])?, Some(1));
                        reply(sockets[1].get_ref(), 1)?;
                    }
                    pool.advance(1, &units, true);
                    assert_eq!(pool.record(1, &units)?.is_some(), count == 2);
                    let stats = pool.stop();
                    assert_eq!(stats.discarded, 1);
                    assert_eq!(stats.cancelled, 1);
                    assert_eq!(stats.coordinator_recordings, usize::from(count == 1));
                    Ok(())
                })();
                let _ = completed.send(result);
            });
            done.recv_timeout(Duration::from_secs(8))
                .wrap_err("waited for a skipped job")??;
        }
        Ok(())
    }

    #[test]
    fn jobs_above_the_address_allowance_go_to_the_coordinator() -> Result<()> {
        let (mut pool, _, units) = socket_pool(2)?;
        pool.growth_mib = Some(WORKER_FLOOR_MIB - 1);
        pool.advance(0, &units, true);
        assert!(pool.record(0, &units)?.is_none());
        let stats = pool.stop();
        assert_eq!(stats.dispatched, 0);
        assert_eq!(stats.coordinator_recordings, 1);
        Ok(())
    }

    #[test]
    fn malformed_reply_matters_only_if_requested() -> Result<()> {
        for (count, needed) in [(1, true), (2, true), (4, true), (2, false), (4, false)] {
            for wrong_index in [false, true] {
                let (mut pool, mut sockets, units) = socket_pool(count)?;
                pool.advance(0, &units, true);
                assert_eq!(receive::<usize>(&mut sockets[0])?, Some(0));
                if wrong_index {
                    reply(sockets[0].get_ref(), 9)?;
                } else {
                    send(sockets[0].get_ref(), &serde_json::json!({"unexpected": 0}))?;
                }
                let event = pool.complete.recv_timeout(Duration::from_secs(5))?;
                assert!(event.reply.is_err());
                pool.completed(event);
                if needed {
                    let Err(error) = pool.record(0, &units) else {
                        eyre::bail!("accepted a malformed reply for a required recording");
                    };
                    assert!(error.is::<WorkerFailure>(), "{error:#}");
                } else {
                    assert_eq!(receive::<usize>(&mut sockets[1])?, Some(1));
                    reply(sockets[1].get_ref(), 1)?;
                    pool.advance(1, &units, true);
                    assert!(pool.record(1, &units)?.unwrap().is_ok());
                    assert_eq!(pool.stop().discarded_faults, 1);
                }
            }
        }
        Ok(())
    }
}
