use eyre::{ensure, eyre, Result, WrapErr};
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

pub(super) fn peak_rss_mib() -> u64 {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } == 0 {
        (usage.ru_maxrss as u64).div_ceil(1024)
    } else {
        0
    }
}

/// A diagnostic-only page shared with one exclusive recorder.
pub(super) struct SharedProgress(std::ptr::NonNull<Progress>);

#[derive(Default)]
pub(super) struct Progress {
    pub(super) rows: std::sync::atomic::AtomicUsize,
    pub(super) phase: std::sync::atomic::AtomicUsize,
    pub(super) scope_peaks: [std::sync::atomic::AtomicU64; 8],
}

// The mapping stays live through the worker's exit and contains only atomics.
unsafe impl Sync for SharedProgress {}

impl SharedProgress {
    pub(super) fn new() -> Result<Self> {
        let map = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                std::mem::size_of::<Progress>(),
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_SHARED | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if map == libc::MAP_FAILED {
            return Err(io::Error::last_os_error()).wrap_err("map recorder progress");
        }
        let ptr = std::ptr::NonNull::new(map.cast::<Progress>()).expect("non-null mapping");
        unsafe { ptr.as_ptr().write(Progress::default()) };
        Ok(Self(ptr))
    }

    pub(super) fn get(&self) -> &Progress {
        unsafe { self.0.as_ref() }
    }
}

impl Drop for SharedProgress {
    fn drop(&mut self) {
        unsafe { libc::munmap(self.0.as_ptr().cast(), std::mem::size_of::<Progress>()) };
    }
}

#[derive(Serialize, Deserialize)]
pub(super) struct Request {
    pub(super) index: usize,
    pub(super) units: Vec<usize>,
    pub(super) extended: bool,
    pub(super) isolate_outliers: bool,
    pub(super) whole_only: bool,
    #[cfg(debug_assertions)]
    pub(super) refill: bool,
}

impl Request {
    pub(super) fn new(index: usize, units: Vec<usize>) -> Self {
        Self {
            index,
            units,
            extended: false,
            isolate_outliers: false,
            whole_only: false,
            #[cfg(debug_assertions)]
            refill: false,
        }
    }
}

pub(super) trait IndexedReply: DeserializeOwned + Serialize + Send + 'static {
    fn index(&self) -> usize;
    fn retire_worker(&self) -> bool;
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
    if let Err(error) = socket.read_exact(&mut size) {
        return Err(if error.kind() == io::ErrorKind::UnexpectedEof {
            WorkerEof.into()
        } else {
            error.into()
        });
    }
    let mut frame = socket.take(u64::from_le_bytes(size));
    let value = T::deserialize(&mut serde_json::Deserializer::from_reader(&mut frame)).map_err(
        |error| {
            if error.is_eof() && frame.limit() != 0 {
                eyre::Report::from(WorkerEof)
            } else {
                error.into()
            }
        },
    )?;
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
    threads: usize,
    run: &mut (impl FnMut(Request) -> Result<R> + Send),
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
        rayon::ThreadPoolBuilder::new()
            .stack_size(super::PLANNER_STACK)
            .num_threads(threads)
            .use_current_thread()
            .build_global()?;
        let mut socket = BufReader::new(socket);
        #[cfg(debug_assertions)]
        let fault = std::env::var("VLEAN_PLAN_TEST_WORKER_FAULT").ok();
        while let Some(request) = receive::<Request>(&mut socket)? {
            #[cfg(debug_assertions)]
            if let Some((_, signal)) = fault.as_deref().and_then(|spec| {
                spec.split(',')
                    .filter_map(|item| item.rsplit_once(':'))
                    .find(|(job, _)| {
                        *job == format!("{_label}:{}", request.index)
                            || request.extended && *job == format!("extended:{}", request.index)
                            || *job == "refill:*" && _label == "batch" && request.refill
                    })
            }) {
                let signal = match signal {
                    "stop" => libc::SIGSTOP,
                    "kill" => libc::SIGKILL,
                    "oom" => {
                        // Only the lease fixture's small, swap-free scope
                        // can exercise an actual memcg kill. The increased
                        // limit lets the same request succeed on retry.
                        let scope = crate::pipeline::scope_directory()?;
                        let cap: u64 = std::fs::read_to_string(scope.join("memory.max"))?
                            .trim()
                            .parse()?;
                        eyre::ensure!(
                            std::fs::read_to_string(scope.join("memory.swap.max"))?.trim() == "0",
                            "recorder OOM fixture requires a swap-free scope"
                        );
                        if cap <= 128 << 20 {
                            let mut pages = vec![0u8; 160 << 20];
                            for page in pages.chunks_mut(4096) {
                                unsafe { std::ptr::write_volatile(page.as_mut_ptr(), 1) };
                            }
                            eyre::bail!("recorder exceeded the expected OOM fixture limit");
                        }
                        0
                    }
                    "gate" => {
                        let path = std::env::var_os("VLEAN_PLAN_TEST_WORKER_GATE")
                            .ok_or_else(|| eyre::eyre!("missing recorder test gate"))?;
                        let deadline = std::time::Instant::now() + Duration::from_secs(90);
                        while !std::path::Path::new(&path).try_exists()? {
                            eyre::ensure!(
                                std::time::Instant::now() < deadline,
                                "recorder test gate timed out"
                            );
                            std::thread::sleep(Duration::from_millis(25));
                        }
                        0
                    }
                    "malformed" => {
                        send(socket.get_ref(), &serde_json::json!({"unexpected": true}))?;
                        return Ok(());
                    }
                    _ => return Err(eyre!("unknown test worker signal")),
                };
                if signal != 0 {
                    unsafe { libc::raise(signal) };
                }
            }
            let reply = run(request)?;
            #[cfg(target_env = "gnu")]
            unsafe {
                // Freed certificates and traces must release their pages
                // between jobs in the shared planning memory scope.
                libc::malloc_trim(0);
            }
            send(socket.get_ref(), &reply)?;
            if reply.retire_worker() {
                // A failed recording may have left its source environment
                // inconsistent. Never run another request on that source.
                break;
            }
        }
        Ok(())
    })
}

pub(super) struct Job {
    pub(super) index: usize,
    pub(super) reserved_mib: u64,
    pub(super) extended_unit: Option<usize>,
}

#[derive(Debug)]
pub(super) struct WorkerEof;
impl std::fmt::Display for WorkerEof {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("worker exited without a reply")
    }
}
impl std::error::Error for WorkerEof {}

pub(super) struct Completion<R> {
    pub(super) slot: usize,
    pub(super) index: usize,
    pub(super) reply: Result<R>,
}

pub(super) struct Worker {
    pub(super) pid: Option<libc::pid_t>,
    pub(super) socket: UnixStream,
    pub(super) dispatch: Option<Sender<Request>>,
    pub(super) bridge: Option<JoinHandle<()>>,
    pub(super) job: Option<Job>,
    pub(super) retired: bool,
}

impl Worker {
    fn new(pid: libc::pid_t, socket: UnixStream) -> Self {
        Self {
            pid: Some(pid),
            socket,
            dispatch: None,
            bridge: None,
            job: None,
            retired: false,
        }
    }

    pub(super) fn bridge<R: IndexedReply>(
        &mut self,
        label: &'static str,
        slot: usize,
        complete: Sender<Completion<R>>,
    ) -> Result<()> {
        let (dispatch, tasks) = mpsc::channel::<Request>();
        let mut socket = BufReader::new(self.socket.try_clone()?);
        let worker = self
            .pid
            .map_or_else(|| format!("slot {slot}"), |pid| pid.to_string());
        self.bridge = Some(thread::Builder::new().spawn(move || {
            for request in tasks {
                let index = request.index;
                let mut exchange = || -> Result<()> {
                    send(socket.get_ref(), &request).wrap_err("sending request")?;
                    let reply: R = receive(&mut socket)?.ok_or(WorkerEof)?;
                    ensure!(
                        reply.index() == index,
                        "returned batch {} instead of {index}",
                        reply.index()
                    );
                    let _ = complete.send(Completion {
                        slot,
                        index,
                        reply: Ok(reply),
                    });
                    Ok(())
                };
                let exchange =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(&mut exchange))
                        .unwrap_or_else(|_| Err(eyre!("worker I/O bridge panicked")))
                        .wrap_err_with(|| format!("{label} worker {worker} failed job {index}"));
                if let Err(error) = exchange {
                    let _ = complete.send(Completion {
                        slot,
                        index,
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

    pub(super) fn try_reap_status(&mut self) -> Option<i32> {
        let pid = self.pid?;
        let mut status = 0;
        loop {
            let result = unsafe { libc::waitpid(pid, &mut status, libc::WNOHANG) };
            if result == pid {
                self.pid = None;
                return Some(status);
            }
            if result >= 0 || io::Error::last_os_error().kind() != io::ErrorKind::Interrupted {
                return None;
            }
        }
    }

    pub(super) fn reap(&mut self) -> Option<i32> {
        if let Some(bridge) = self.bridge.take() {
            let _ = bridge.join();
        }
        let pid = self.pid.take()?;
        let mut status = 0;
        loop {
            if unsafe { libc::waitpid(pid, &mut status, 0) } >= 0 {
                return Some(status);
            }
            if io::Error::last_os_error().kind() != io::ErrorKind::Interrupted {
                return None;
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
        threads: usize,
        mut run: impl FnMut(Request) -> Result<R> + Send,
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
                    unsafe {
                        libc::dup2(sink.as_raw_fd(), libc::STDERR_FILENO);
                        libc::dup2(sink.as_raw_fd(), libc::STDOUT_FILENO);
                    }
                }
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    serve(label, parent, child, threads, &mut run)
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

pub(crate) fn storage_headroom(path: &Path) -> Option<u64> {
    use std::{ffi::CString, os::unix::ffi::OsStrExt};
    let path = CString::new(path.as_os_str().as_bytes()).ok()?;
    let mut stat: libc::statvfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::statvfs(path.as_ptr(), &mut stat) } == 0 {
        Some(stat.f_bavail.saturating_mul(stat.f_frsize))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn truncated_recorder_frames_preserve_worker_exit_status() -> Result<()> {
        for bytes in [&[1][..], &[4, 0, 0, 0, 0, 0, 0, 0, b'{'][..]] {
            let (local, mut child) = UnixStream::pair()?;
            child.write_all(bytes)?;
            drop(child);
            let error = receive::<serde_json::Value>(&mut BufReader::new(local)).unwrap_err();
            assert!(error.is::<WorkerEof>(), "{error:#}");
        }
        Ok(())
    }
}
