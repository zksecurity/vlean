use super::{
    checked_boundary, Budget, MeasuredBoundary, PhaseTimer, Selection, Source, Unit, Words, Work,
};
use eyre::{ensure, eyre, OptionExt, Result, WrapErr};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::{
    collections::{HashSet, VecDeque},
    fs,
    io::{self, BufRead, BufReader, Read, Write},
    iter::Peekable,
    net::Shutdown,
    os::unix::{net::UnixStream, process::ExitStatusExt},
    path::Path,
    process::ExitStatus,
    time::Duration,
    vec,
};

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
    fn wait(&mut self) -> io::Result<ExitStatus> {
        let pid = self.pid.expect("unreaped singleton worker");
        loop {
            let mut status = 0;
            let ret = unsafe { libc::waitpid(pid, &mut status, 0) };
            if ret == pid {
                self.pid = None;
                return Ok(ExitStatus::from_raw(status));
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
    candidates: Peekable<vec::IntoIter<(usize, u64)>>,
    replies: VecDeque<Reply>,
}

impl SingletonWorkers {
    pub(super) fn start(
        source: &mut Source,
        units: &[Unit],
        budget: Budget,
        selection: &Selection,
        base: &HashSet<Words>,
        count: usize,
        startup: &mut Duration,
    ) -> Result<Option<Self>> {
        let count = count.min(selection.first.unwrap_or(usize::MAX));
        if count <= 1 {
            return Ok(None);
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
            .map(|(index, unit)| (index, unit.work.mib()))
            .collect::<Vec<_>>();
        let headroom_mib = memory_headroom_mib()?;
        let count = count
            .min(candidates.len())
            .min((headroom_mib / Work::default().mib()) as usize);
        if count <= 1 {
            return Ok(None);
        }

        // The pinned kernel keygen is serial. Share its model with the children,
        // and check again after setup in case a dependency starts threads.
        let mut phase = PhaseTimer::start();
        if !single_threaded()? {
            return Ok(None);
        }
        source.costs(&mut phase);
        if !single_threaded()? {
            return Ok(None);
        }
        // Retain wait statuses even when the launcher ignored SIGCHLD.
        if unsafe { libc::signal(libc::SIGCHLD, libc::SIG_DFL) } == libc::SIG_ERR {
            return Err(io::Error::last_os_error()).wrap_err("enable singleton worker reaping");
        }
        source.env.store.separate_input_index();
        let mut this = Self {
            workers: Vec::with_capacity(count),
            candidates: candidates.into_iter().peekable(),
            replies: VecDeque::new(),
        };
        let parent = unsafe { libc::getpid() };
        for _ in 0..count {
            let (local, child) = match UnixStream::pair() {
                Ok(pair) => pair,
                Err(err) => {
                    eprintln!(
                        "singleton worker sockets unavailable. Using serial recording: {err}"
                    );
                    return Ok(None);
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
                    eprintln!("singleton worker: {err:#}");
                }
                unsafe { libc::_exit(i32::from(!matches!(result, Ok(Ok(()))))) };
            }
            if pid < 0 {
                let err = io::Error::last_os_error();
                eprintln!("singleton worker fork unavailable. Using serial recording: {err}");
                return Ok(None);
            }
            drop(child);
            this.workers.push(Worker {
                pid: Some(pid),
                socket: BufReader::new(local),
            });
        }
        *startup += phase.elapsed();
        Ok(Some(this))
    }

    pub(super) fn record(
        &mut self,
        index: usize,
        worker_elapsed: &mut Duration,
    ) -> Result<Result<MeasuredBoundary>> {
        while self.replies.front().is_some_and(|r| r.index < index) {
            self.replies.pop_front();
        }
        if self.replies.is_empty() {
            while self.candidates.peek().is_some_and(|&(i, _)| i < index) {
                self.candidates.next();
            }
            self.record_window(worker_elapsed)?;
        }
        let reply = self
            .replies
            .pop_front()
            .ok_or_eyre("missing singleton reply")?;
        ensure!(
            reply.index == index,
            "out-of-order singleton reply for unit {index}"
        );
        Ok(reply.boundary.map_err(eyre::Report::msg))
    }

    fn record_window(&mut self, worker_elapsed: &mut Duration) -> Result<()> {
        // Include private pages retained by previous windows and any growth
        // in the coordinator before reserving memory for the next attempts.
        let headroom_mib = memory_headroom_mib()?;
        let mut indices = Vec::with_capacity(self.workers.len());
        let mut reserved = 0u64;
        for worker in &self.workers {
            let Some(&(index, mib)) = self.candidates.peek() else {
                break;
            };
            // Drain this window before the coordinator can start an oversized cut.
            // A single candidate can use the same memory as on the serial path.
            if !indices.is_empty() && reserved.saturating_add(mib) > headroom_mib {
                break;
            }
            reserved = reserved.saturating_add(mib);
            self.candidates.next();
            let pid = worker.pid.expect("running singleton worker");
            send(worker.socket.get_ref(), &index)
                .wrap_err_with(|| format!("singleton worker {pid} failed sending unit {index}"))?;
            indices.push(index);
        }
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
            self.replies.push_back(reply);
        }
        Ok(())
    }

    pub(super) fn finish(mut self) -> Result<()> {
        for worker in &self.workers {
            let pid = worker.pid.expect("running singleton worker");
            worker
                .socket
                .get_ref()
                .shutdown(Shutdown::Write)
                .wrap_err_with(|| format!("shut down singleton worker {pid}"))?;
        }
        for worker in &mut self.workers {
            let pid = worker.pid.expect("unreaped singleton worker");
            let status = worker
                .wait()
                .wrap_err_with(|| format!("reap singleton worker {pid}"))?;
            ensure!(
                status.success(),
                "singleton worker {pid} exited with {status}"
            );
        }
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

fn single_threaded() -> io::Result<bool> {
    Ok(fs::read_dir("/proc/self/task")?
        .collect::<io::Result<Vec<_>>>()?
        .len()
        == 1)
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
