use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    net::Shutdown,
    os::unix::net::UnixStream,
    path::Path,
    sync::mpsc::{self, Receiver, Sender},
    thread::{self, JoinHandle},
    time::{Duration, Instant},
};

#[derive(Clone, Copy, Debug, Default, Deserialize, Serialize)]
pub struct WorkerUsage {
    pub cpu: Duration,
    pub minor_faults: u64,
    pub major_faults: u64,
}

impl WorkerUsage {
    pub(super) fn read() -> Self {
        // RUSAGE_SELF includes the recorder thread spawned by this process.
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } != 0 {
            return Self::default();
        }
        let time = |t: libc::timeval| {
            Duration::from_secs(t.tv_sec as u64) + Duration::from_micros(t.tv_usec as u64)
        };
        Self {
            cpu: time(usage.ru_utime) + time(usage.ru_stime),
            minor_faults: usage.ru_minflt as u64,
            major_faults: usage.ru_majflt as u64,
        }
    }

    pub(super) fn since(self, before: Self) -> Self {
        Self {
            cpu: self.cpu.saturating_sub(before.cpu),
            minor_faults: self.minor_faults.saturating_sub(before.minor_faults),
            major_faults: self.major_faults.saturating_sub(before.major_faults),
        }
    }

    pub(super) fn add(&mut self, other: Self) {
        self.cpu += other.cpu;
        self.minor_faults += other.minor_faults;
        self.major_faults += other.major_faults;
    }
}

pub(super) trait IndexedReply: DeserializeOwned + Serialize + Send + 'static {
    fn index(&self) -> usize;

    fn terminal(&self) -> bool {
        true
    }
}

pub(super) fn send(socket: &UnixStream, value: &impl Serialize) -> Result<()> {
    let bytes = serde_json::to_vec(value)?;
    let mut socket = socket;
    socket.write_all(&(bytes.len() as u64).to_le_bytes())?;
    socket.write_all(&bytes)?;
    Ok(())
}

pub(super) fn receive<T: DeserializeOwned>(
    socket: &mut BufReader<UnixStream>,
) -> Result<Option<T>> {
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

fn serve<R: IndexedReply>(
    _label: &'static str,
    parent: libc::pid_t,
    socket: UnixStream,
    run: &mut (impl FnMut(usize, &UnixStream) -> Result<R> + Send),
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
    super::on_planner_stack(|| {
        // The child's Rayon work runs on this thread and its fixed stack.
        rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .use_current_thread()
            .build_global()?;
        let mut socket = BufReader::new(socket);
        #[cfg(debug_assertions)]
        let fault = std::env::var("VLEAN_PLAN_TEST_WORKER_FAULT").ok();
        while let Some(index) = receive::<usize>(&mut socket)? {
            #[cfg(debug_assertions)]
            if let Some((job, signal)) = fault.as_deref().and_then(|spec| spec.rsplit_once(':')) {
                if job == format!("{_label}:{index}") {
                    let signal = match signal {
                        "stop" => libc::SIGSTOP,
                        "kill" => libc::SIGKILL,
                        "malformed" => {
                            send(socket.get_ref(), &serde_json::json!({"unexpected": true}))?;
                            return Ok(());
                        }
                        _ => return Err(eyre!("unknown test worker signal")),
                    };
                    unsafe { libc::raise(signal) };
                }
            }
            send(socket.get_ref(), &run(index, socket.get_ref())?)?;
        }
        Ok(())
    })
}

pub(super) struct Job {
    pub(super) index: usize,
    pub(super) start: Instant,
}

pub(super) struct Completion<R> {
    pub(super) slot: usize,
    pub(super) index: usize,
    pub(super) end: Instant,
    pub(super) reply: Result<R>,
}

pub(super) struct Worker {
    pub(super) pid: Option<libc::pid_t>,
    pub(super) socket: UnixStream,
    pub(super) dispatch: Option<Sender<usize>>,
    pub(super) bridge: Option<JoinHandle<()>>,
    pub(super) job: Option<Job>,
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

    pub(super) fn bridge<R: IndexedReply>(
        &mut self,
        label: &'static str,
        slot: usize,
        complete: Sender<Completion<R>>,
    ) -> Result<()> {
        let (dispatch, tasks) = mpsc::channel();
        let mut socket = BufReader::new(self.socket.try_clone()?);
        let worker = self
            .pid
            .map_or_else(|| format!("slot {slot}"), |pid| pid.to_string());
        self.bridge = Some(thread::Builder::new().spawn(move || {
            for index in tasks {
                let mut exchange = || -> Result<()> {
                    send(socket.get_ref(), &index).wrap_err("sending request")?;
                    let mut progress = false;
                    loop {
                        let reply: R =
                            receive(&mut socket)?.ok_or_eyre("worker exited without a reply")?;
                        ensure!(
                            reply.index() == index,
                            "returned unit {} instead of {index}",
                            reply.index()
                        );
                        let terminal = reply.terminal();
                        ensure!(terminal || !progress, "duplicate worker progress frame");
                        if complete
                            .send(Completion {
                                slot,
                                index,
                                end: Instant::now(),
                                reply: Ok(reply),
                            })
                            .is_err()
                            || terminal
                        {
                            return Ok(());
                        }
                        progress = true;
                    }
                };
                let exchange =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(&mut exchange))
                        .unwrap_or_else(|_| Err(eyre!("worker I/O bridge panicked")))
                        .wrap_err_with(|| format!("{label} worker {worker} failed job {index}"));
                if let Err(error) = exchange {
                    let _ = complete.send(Completion {
                        slot,
                        index,
                        end: Instant::now(),
                        reply: Err(error),
                    });
                    break;
                }
            }
        })?);
        self.dispatch = Some(dispatch);
        Ok(())
    }

    pub(super) fn is_stopped(&self) -> bool {
        if !self.kernel_stopped() {
            return false;
        }
        // A foregrounded process group may resume the coordinator before
        // SIGCONT reaches its workers.
        thread::sleep(Duration::from_millis(25));
        self.kernel_stopped()
    }

    fn kernel_stopped(&self) -> bool {
        self.pid.is_some_and(|pid| {
            fs::read_to_string(format!("/proc/{pid}/stat"))
                .ok()
                .and_then(|stat| {
                    stat.rsplit_once(") ")
                        .map(|(_, fields)| fields.starts_with('T'))
                })
                == Some(true)
        })
    }

    pub(super) fn terminate(&mut self) {
        if let Some(pid) = self.pid {
            unsafe { libc::kill(pid, libc::SIGKILL) };
        }
        // Wake the bridge independently of child exit and of any partial reply.
        let _ = self.socket.shutdown(Shutdown::Both);
        self.dispatch.take();
    }

    pub(super) fn reap(&mut self) {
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

pub(super) struct ProcessPool<R> {
    pub(super) label: &'static str,
    pub(super) workers: Vec<Worker>,
    pub(super) complete: Receiver<Completion<R>>,
}

impl<R: IndexedReply> ProcessPool<R> {
    pub(super) fn start(
        label: &'static str,
        count: usize,
        mut run: impl FnMut(usize) -> Result<R> + Send,
    ) -> Result<Self> {
        Self::start_streaming(label, count, |index, _| run(index))
    }

    pub(super) fn start_streaming(
        label: &'static str,
        count: usize,
        mut run: impl FnMut(usize, &UnixStream) -> Result<R> + Send,
    ) -> Result<Self> {
        ensure!(single_threaded(), "cannot verify a single-threaded loader");
        // Retain wait statuses even when the launcher ignored SIGCHLD.
        if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_DFL) } == libc::SIG_ERR {
            return Err(io::Error::last_os_error()).wrap_err("enable worker reaping");
        }
        let (complete, receiver) = mpsc::channel();
        let mut pool = Self {
            label,
            workers: Vec::with_capacity(count),
            complete: receiver,
        };
        let parent = unsafe { libc::getpid() };
        for _ in 0..count {
            let (local, child) = UnixStream::pair().wrap_err("open worker sockets")?;
            // The scoped planning worker owns the still single-threaded process.
            let pid = unsafe { libc::fork() };
            if pid == 0 {
                drop(local);
                pool.workers.clear();
                // Diagnostics from another process must not interleave with
                // the planner. Required job errors are reported over the socket.
                if let Ok(sink) = fs::OpenOptions::new().write(true).open("/dev/null") {
                    use std::os::fd::AsRawFd;
                    unsafe { libc::dup2(sink.as_raw_fd(), libc::STDERR_FILENO) };
                }
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    serve(label, parent, child, &mut run)
                }));
                if let Ok(Err(err)) = &result {
                    let _ = writeln!(io::stderr().lock(), "{label} worker: {err:#}");
                }
                unsafe { libc::_exit(i32::from(!matches!(result, Ok(Ok(()))))) };
            }
            if pid < 0 {
                return Err(io::Error::last_os_error()).wrap_err("fork worker");
            }
            drop(child);
            pool.workers.push(Worker::new(pid, local));
        }
        // In particular, no bridge thread exists during any fork.
        for (slot, worker) in pool.workers.iter_mut().enumerate() {
            worker
                .bridge(label, slot, complete.clone())
                .wrap_err("start worker I/O")?;
        }
        Ok(pool)
    }

    /// Dispatch one terminal reply per job. Retire and reap a failed writer
    /// before letting the caller discard its staging directory.
    pub(super) fn run_jobs(
        mut self,
        mut jobs: impl Iterator<Item = usize>,
        mut accept: impl FnMut(usize, R) -> Result<()>,
        mut failed: impl FnMut(usize, eyre::Report, usize),
    ) -> Result<()> {
        let label = self.label;
        let mut active = 0;
        let mut live = self.workers.len();
        let mut retire = |worker: &mut Worker, index, error| {
            worker.terminate();
            worker.reap();
            live -= 1;
            failed(index, error, live);
        };
        let mut submit = |worker: &mut Worker| {
            let Some(index) = jobs.next() else {
                return Ok(false);
            };
            worker
                .dispatch
                .as_ref()
                .ok_or_else(|| (index, eyre!("{label} worker unavailable")))?
                .send(index)
                .map_err(|error| (index, eyre!("{label} worker dispatch failed: {error}")))?;
            worker.job = Some(Job {
                index,
                start: Instant::now(),
            });
            Ok(true)
        };
        for worker in &mut self.workers {
            match submit(worker) {
                Ok(sent) => active += usize::from(sent),
                Err((index, error)) => retire(worker, index, error),
            }
        }
        while active > 0 {
            let event = match self.wait(|_| true) {
                Ok(PoolEvent::Reply(event)) => event,
                Ok(PoolEvent::Stopped { slot, index }) => self.stopped(slot, index),
                Ok(PoolEvent::Idle) => continue,
                Err(error) => {
                    for worker in &mut self.workers {
                        if let Some(job) = worker.job.take() {
                            retire(
                                worker,
                                job.index,
                                eyre!("{label} worker disconnected: {error}"),
                            );
                        }
                    }
                    break;
                }
            };
            let worker = &mut self.workers[event.slot];
            // A stopped worker may have had a terminal frame in flight.
            if worker.job.is_none() && worker.dispatch.is_none() {
                continue;
            }
            let index = event.index;
            ensure!(
                worker.job.take().is_some_and(|job| job.index == index),
                "unexpected completion for {label} job {index}"
            );
            active -= 1;
            match event.reply.and_then(|reply| accept(index, reply)) {
                Ok(()) => match submit(worker) {
                    Ok(sent) => active += usize::from(sent),
                    Err((index, error)) => retire(worker, index, error),
                },
                Err(error) => retire(worker, index, error),
            }
        }
        Ok(())
    }
}

pub(super) enum PoolEvent<R> {
    Reply(Completion<R>),
    Stopped { slot: usize, index: usize },
    Idle,
}

impl<R> ProcessPool<R> {
    pub(super) fn stopped(&self, slot: usize, index: usize) -> Completion<R> {
        Completion {
            slot,
            index,
            end: Instant::now(),
            reply: Err(eyre!("{} worker stopped during job {index}", self.label)),
        }
    }

    // Jobs may be compute-bound for minutes. Check kernel stop state when
    // the event stream is quiet without imposing a computation deadline.
    pub(super) fn wait(&self, relevant: impl Fn(usize) -> bool) -> Result<PoolEvent<R>> {
        match self.complete.recv_timeout(Duration::from_secs(2)) {
            Ok(event) => Ok(PoolEvent::Reply(event)),
            Err(mpsc::RecvTimeoutError::Timeout) => {
                for (slot, worker) in self.workers.iter().enumerate() {
                    if let Some(job) = &worker.job {
                        if relevant(job.index) && worker.is_stopped() {
                            return Ok(PoolEvent::Stopped {
                                slot,
                                index: job.index,
                            });
                        }
                    }
                }
                Ok(PoolEvent::Idle)
            }
            Err(error) => Err(error.into()),
        }
    }

    pub(super) fn stop(&mut self) {
        for worker in &mut self.workers {
            worker.terminate();
        }
        for worker in &mut self.workers {
            worker.reap();
        }
    }
}

impl<R> Drop for ProcessPool<R> {
    fn drop(&mut self) {
        self.stop();
    }
}

pub(super) fn single_threaded() -> bool {
    fs::read_dir("/proc/self/task")
        .and_then(|tasks| tasks.collect::<io::Result<Vec<_>>>())
        .is_ok_and(|tasks| tasks.len() == 1)
}

pub(super) fn wait_for_coordinator_threads() -> bool {
    // Joined threads can briefly remain visible in /proc/self/task while
    // the kernel removes them. Never fork until they have disappeared.
    let start = Instant::now();
    loop {
        if single_threaded() {
            return true;
        }
        if start.elapsed() >= Duration::from_millis(50) {
            return false;
        }
        thread::sleep(Duration::from_millis(1));
    }
}

pub(super) fn private_memory_mib() -> Result<u64> {
    let rollup = fs::read_to_string("/proc/self/smaps_rollup")?;
    let private_kib = |name| -> Result<u64> {
        Ok(rollup
            .lines()
            .find_map(|line| line.strip_prefix(name))
            .and_then(|value| value.trim().strip_suffix(" kB"))
            .ok_or_eyre("missing private memory in /proc/self/smaps_rollup")?
            .parse()?)
    };
    Ok((private_kib("Private_Clean:")? + private_kib("Private_Dirty:")?).div_ceil(1024))
}

pub(super) fn memory_headroom_mib() -> Result<u64> {
    // Fixed admission budget for small integration fixtures.
    #[cfg(debug_assertions)]
    if let Ok(mib) = std::env::var("VLEAN_PLAN_TEST_HEADROOM_MIB") {
        return Ok(mib.parse()?);
    }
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
