use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde::{de::DeserializeOwned, Serialize};
use std::{
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    net::Shutdown,
    os::unix::net::UnixStream,
    path::Path,
    sync::mpsc::{self, Receiver, Sender},
    thread::{self, JoinHandle},
    time::Instant,
};

pub(super) trait IndexedReply: DeserializeOwned + Serialize + Send + 'static {
    fn index(&self) -> usize;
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

fn serve<R: Serialize>(
    parent: libc::pid_t,
    socket: UnixStream,
    run: &mut impl FnMut(usize) -> Result<R>,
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
        send(socket.get_ref(), &run(index)?)?;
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

pub(super) struct Job {
    pub(super) index: usize,
    pub(super) mib: u64,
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
                let exchange = || -> Result<R> {
                    send(socket.get_ref(), &index).wrap_err("sending request")?;
                    let reply: R =
                        receive(&mut socket)?.ok_or_eyre("worker exited without a reply")?;
                    ensure!(
                        reply.index() == index,
                        "returned unit {} instead of {index}",
                        reply.index()
                    );
                    Ok(reply)
                };
                let reply = std::panic::catch_unwind(std::panic::AssertUnwindSafe(exchange))
                    .unwrap_or_else(|_| Err(eyre!("worker I/O bridge panicked")))
                    .wrap_err_with(|| format!("{label} worker {worker} failed job {index}"));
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

    pub(super) fn signal(&self, signal: libc::c_int) {
        if let Some(pid) = self.pid {
            unsafe { libc::kill(pid, signal) };
        }
    }

    pub(super) fn terminate(&mut self) {
        self.signal(libc::SIGKILL);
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
    pub(super) workers: Vec<Worker>,
    pub(super) complete: Receiver<Completion<R>>,
}

impl<R: IndexedReply> ProcessPool<R> {
    pub(super) fn start(
        label: &'static str,
        count: usize,
        growth_mib: Option<u64>,
        mut run: impl FnMut(usize) -> Result<R>,
    ) -> Result<Self> {
        ensure!(single_threaded(), "cannot verify a single-threaded loader");
        // Retain wait statuses even when the launcher ignored SIGCHLD.
        if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_DFL) } == libc::SIG_ERR {
            return Err(io::Error::last_os_error()).wrap_err("enable worker reaping");
        }
        let (complete, receiver) = mpsc::channel();
        let mut pool = Self {
            workers: Vec::with_capacity(count),
            complete: receiver,
        };
        let parent = unsafe { libc::getpid() };
        for _ in 0..count {
            let (local, child) = UnixStream::pair().wrap_err("open worker sockets")?;
            // The standalone CLI owns the still single-threaded process.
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
                    serve(parent, child, &mut run, growth_mib)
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

impl<R> ProcessPool<R> {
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
