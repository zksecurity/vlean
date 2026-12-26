//! One CUDA process per device. The coordinator owns the plan, run lock,
//! admission budget and final recursion. Each device pulls the next available
//! direct witness and optionally produces its Link before requesting more.
mod wire;

use super::*;
use eyre::bail;
use std::{
    collections::HashSet,
    os::{
        fd::{AsFd, AsRawFd, OwnedFd},
        unix::net::UnixStream,
    },
    process::{Child, Command, ExitCode, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering::Relaxed},
        mpsc::{channel, sync_channel, Receiver, Sender},
        Arc, Mutex,
    },
    thread,
};

pub(crate) fn devices() -> Result<Option<Vec<String>>> {
    let count = match std::env::var("VLEAN_GPU_DEVICES") {
        Ok(v) => v.parse::<usize>().wrap_err("invalid VLEAN_GPU_DEVICES")?,
        Err(std::env::VarError::NotPresent) => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    ensure!((1..=64).contains(&count), "expected 1 to 64 devices");
    if let Some(value) = std::env::var_os("VLEAN_GPU_DEVICE_THREADS") {
        ensure!(
            value
                .to_str()
                .and_then(|v| v.parse::<std::num::NonZeroUsize>().ok())
                .is_some(),
            "VLEAN_GPU_DEVICE_THREADS must be a positive integer"
        );
    }
    let list = match std::env::var("CUDA_VISIBLE_DEVICES") {
        Ok(s) => s.split(',').take(count).map(str::to_owned).collect(),
        Err(std::env::VarError::NotPresent) => (0..count).map(|i| i.to_string()).collect(),
        Err(e) => return Err(e.into()),
    };
    validate(list, count).map(Some)
}
fn validate(list: Vec<String>, count: usize) -> Result<Vec<String>> {
    ensure!(
        list.len() == count
            && list
                .iter()
                .all(|d| d.parse::<u32>().is_ok_and(|i| i.to_string() == *d))
            && list.iter().collect::<HashSet<_>>().len() == count,
        "need {count} distinct visible numeric CUDA devices"
    );
    Ok(list)
}

struct Process {
    child: Child,
    socket: UnixStream,
}
impl Process {
    fn start(dir: &Path, device: &str) -> Result<Self> {
        let (socket, peer) = UnixStream::pair()?;
        let child = Command::new(std::env::current_exe()?)
            .arg(dir)
            .arg("--device-pipe")
            .env("CUDA_VISIBLE_DEVICES", device)
            .env(
                "RAYON_NUM_THREADS",
                std::env::var("VLEAN_GPU_DEVICE_THREADS")
                    .unwrap_or_else(|_| rayon::current_num_threads().to_string()),
            )
            .stdin(Stdio::from(OwnedFd::from(peer)))
            .spawn()?;
        Ok(Self { child, socket })
    }
    fn ack(&mut self, expected: u8) -> Result<()> {
        let mut ack = [0];
        self.socket.read_exact(&mut ack)?;
        ensure!(ack == [expected], "unexpected worker acknowledgement");
        Ok(())
    }
    fn finish(mut self) -> Result<()> {
        self.socket.write_all(&[0; 4])?;
        ensure!(self.child.wait()?.success(), "device worker failed");
        Ok(())
    }
}
impl Drop for Process {
    fn drop(&mut self) {
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

struct Task {
    index: usize,
    batch: Batch,
    rows: KernelInputs,
    release: Sender<()>,
}
struct Cancel<'a>(&'a AtomicBool);
impl Drop for Cancel<'_> {
    fn drop(&mut self) {
        self.0.store(true, Relaxed);
    }
}
type Queue = Arc<Mutex<Receiver<Task>>>;
fn serve(root: &Path, id: &str, queue: Queue, cancel: &AtomicBool) -> Result<usize> {
    let guard = Cancel(cancel);
    let mut device = Process::start(root, id)?;
    let mut count = 0;
    device.ack(b'R')?;
    loop {
        let Ok(task) = queue.lock().unwrap().recv() else {
            break;
        };
        let index = task.index;
        let start = Instant::now();
        let bytes = wire::bytes(&task.rows);
        wire::send(&mut device.socket, index, &task.batch, &task.rows)?;
        drop(task.rows);
        let sent = start.elapsed().as_secs_f64();
        device.ack(b'U')?;
        let uploaded = start.elapsed().as_secs_f64();
        let _ = task.release.send(());
        device.ack(b'D')?;
        count += 1;
        println!(
            "{}",
            json!({"event":"device_job","index":index,"device":id,"bytes":bytes,
            "send_seconds":sent,"through_upload_seconds":uploaded,"seconds":start.elapsed().as_secs_f64()})
        );
    }
    device.finish()?;
    std::mem::forget(guard);
    Ok(count)
}

// An outstanding transfer holds packed rows on both sides until upload.
// The acknowledgement returns its entire host reservation to the planner.
// Dropping a failed task disconnects its acknowledgement channel.
#[derive(Default)]
struct Transfers(VecDeque<(u64, Receiver<()>)>);
impl Transfers {
    fn fit(&mut self, limit: u64) -> Result<()> {
        while self.0.iter().map(|(size, _)| *size).sum::<u64>() > limit {
            self.0
                .pop_front()
                .unwrap()
                .1
                .recv()
                .wrap_err("GPU stopped before upload")?;
        }
        Ok(())
    }
}

pub(crate) fn stream(
    root: &Path,
    inputs: &crate::Stream,
    keys: &KernelKeys,
    devices: Vec<String>,
) -> Result<KernelRun> {
    ensure!(
        inputs.certificates == vlean_gpu_plan::Certificates::Direct,
        "device teams require direct lowering"
    );
    let start = Instant::now();
    let cancel = AtomicBool::new(false);
    let mut lock = None;
    let mut batches = Vec::new();
    let mut seen = HashSet::new();
    let mut transfers = Transfers::default();
    let mut blocked = 0.;
    let budget = inputs.budget.host_mib;
    let plan = thread::scope(|scope| -> Result<Plan> {
        let (send, recv) = sync_channel(0);
        let queue = Arc::new(Mutex::new(recv));
        let mut handles = vec![];
        // Drop the sender before the scope joins the workers, also on panic.
        for id in &devices {
            let (q, c) = (queue.clone(), &cancel);
            handles.push(thread::Builder::new().spawn_scoped(scope, move || {
                serve(root, id, q, c).wrap_err_with(|| format!("CUDA device {id}"))
            })?);
        }
        drop(queue);
        let result = vlean_gpu_plan::plan_stream_interruptible(
            &inputs.registry,
            &inputs.export,
            root,
            inputs.budget,
            inputs.certificates,
            |accepted| {
                let t = Instant::now();
                ensure!(!cancel.load(Relaxed), "GPU worker stopped");
                let index = accepted.index;
                let batch = accepted.batch;
                ensure!(
                    index == batches.len()
                        && accepted.kernel_key == vlean_hash::to_u32s(&keys.vk.pre_hash)
                        && accepted.budget == inputs.budget
                        && accepted.certificate.is_none(),
                    "unexpected direct batch"
                );
                ensure!(seen.insert(batch.key.clone()), "duplicate direct proof key");
                if index == 0 {
                    lock = Some(KernelRun::lock(root)?);
                    fs::create_dir(root.join("kernel"))?;
                    fs::create_dir(root.join("links"))?;
                }
                if let Some(previous) = &inputs.previous {
                    crate::reuse::import(previous, &Plan::kernel_proof(root, &batch))?;
                }
                let reservation = batch
                    .shape
                    .host_mib()
                    .saturating_add(wire::bytes(&accepted.measured).div_ceil(1 << 20));
                ensure!(
                    reservation <= budget,
                    "batch {index} plus transfer exceeds host budget"
                );
                transfers.fit(budget - reservation)?;
                let (release, recv) = channel();
                send.send(Task {
                    index,
                    batch: batch.clone(),
                    rows: accepted.measured,
                    release,
                })
                .map_err(|_| eyre!("all GPU workers stopped"))?;
                transfers.0.push_back((reservation, recv));
                transfers.fit(budget.saturating_sub(accepted.planning_mib))?;
                blocked += t.elapsed().as_secs_f64();
                batches.push(batch);
                Ok(())
            },
            &cancel,
        );
        drop(send);
        let mut done = 0;
        for h in handles {
            done += h
                .join()
                .map_err(|_| eyre!("device dispatcher panicked"))??;
        }
        let plan = result?;
        transfers.fit(0)?;
        ensure!(
            done == batches.len() && batches == plan.batches,
            "incomplete device jobs"
        );
        Ok(plan)
    })?;
    let run = KernelRun::load(root, lock.ok_or_else(|| eyre!("empty stream"))?, (0, 1))?;
    ensure!(
        run.plan.batches == plan.batches
            && run.plan.budget == plan.budget
            && run.plan.kernel_key == plan.kernel_key,
        "sealed GPU batches changed"
    );
    println!(
        "{}",
        json!({"event":"device_team","devices":devices,"batches":batches.len(),
        "dispatch_wait_seconds":blocked,"seconds":start.elapsed().as_secs_f64()})
    );
    Ok(run)
}

// The packed CUDA metadata is an internal representation. Never accept it
// from a file, a network listener or a separately launched command.
fn parent_socket() -> Result<UnixStream> {
    let socket = UnixStream::from(std::io::stdin().as_fd().try_clone_to_owned()?);
    let mut cred = libc::ucred {
        pid: 0,
        uid: 0,
        gid: 0,
    };
    let mut size = std::mem::size_of_val(&cred) as libc::socklen_t;
    // SAFETY: cred is a writable ucred, and size describes its full storage.
    let rc = unsafe {
        libc::getsockopt(
            socket.as_raw_fd(),
            libc::SOL_SOCKET,
            libc::SO_PEERCRED,
            (&mut cred as *mut libc::ucred).cast(),
            &mut size,
        )
    };
    // SAFETY: getppid has no preconditions.
    ensure!(
        rc == 0
            && cred.pid == unsafe { libc::getppid() }
            && cred.pid > 0
            && fs::read_link(format!("/proc/{}/exe", cred.pid))? == std::env::current_exe()?,
        "expected private device pipe"
    );
    // Terminate a writer with its coordinator, including on abrupt exit.
    // SAFETY: PR_SET_PDEATHSIG takes an integer signal number, no pointers.
    let rc = unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) };
    // SAFETY: getppid has no preconditions. Recheck after installing the signal.
    ensure!(
        rc == 0 && cred.pid == unsafe { libc::getppid() },
        "lost device coordinator"
    );
    Ok(socket)
}

fn child(dir: PathBuf) -> Result<()> {
    use crate::{Device, Generators, PeakRecorder, PoseidonTracer, RangeTracer};
    let mut socket = parent_socket()?;
    let recorder = PeakRecorder::default();
    let peak = recorder.0.clone();
    metrics::set_global_recorder(recorder).map_err(|e| eyre!("device metrics: {e}"))?;
    let keys = KernelKeys::new()?;
    let device = Device::new("kernel", keys.proving_key(), peak.clone())?;
    let programs = Programs::new(&keys.circuit, &keys.vk)?;
    let expander = crate::expansion::Expander::new(programs, &device.engine.device().device_ctx)?;
    let generators = Generators {
        poseidon: PoseidonTracer::new(None),
        ranges: RangeTracer::new(&keys.vk)?,
        vk: &keys.vk,
        expander: Some(&expander),
    };
    let mut links = if std::env::var("VLEAN_GPU_STREAM_LINKS").as_deref() == Ok("1") {
        let link = vlean_link::LinkKey::new(Arc::new(keys.pk.get_vk()))?;
        let vk = link.proving_key().get_vk();
        Some((link, vk, crate::recursion::Recursion::new(peak)))
    } else {
        None
    };
    socket.write_all(b"R")?;
    while let Some((index, b, inputs)) = wire::receive(&mut socket)? {
        let prepared = Prepared {
            traces: Witness::Device {
                inputs: Box::new(inputs),
                reference: None,
                shape: b.shape,
            },
            timings: JobTimings::default(),
        };
        let result = KernelRun::prove_batch(
            &dir,
            index,
            &b,
            &keys,
            Some(prepared),
            || bail!("missing direct witness"),
            |w, t| device.prove(index, w, t, &generators, || Ok(socket.write_all(b"U")?)),
        )?;
        if !result.created {
            socket.write_all(b"U")?;
        }
        if let Some((link, vk, prover)) = links.as_mut() {
            prove_link(&dir, index, &b, link, vk, prover, "stream_link")?;
        }
        socket.write_all(b"D")?;
    }
    Ok(())
}

pub(crate) fn child_main(dir: PathBuf) -> ExitCode {
    let result = thread::Builder::new()
        .stack_size(vlean_gpu_plan::STACK)
        .spawn(move || child(dir))
        .map_err(eyre::Report::from)
        .and_then(|t| {
            t.join()
                .unwrap_or_else(|_| Err(eyre!("device worker panicked")))
        });
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("device worker: {e:#}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_ambiguous_ordinals_and_missing_devices() {
        let list = |s: &str| s.split(',').map(str::to_owned).collect();
        for bad in ["0,0", "0,01", "0", "0,", "-1,2"] {
            assert!(validate(list(bad), 2).is_err());
        }
        assert_eq!(validate(list("3,1"), 2).unwrap(), ["3", "1"]);
    }

    #[test]
    fn upload_frees_only_its_own_reservation() {
        let mut pending = Transfers::default();
        let (a, recv) = channel();
        pending.0.push_back((3, recv));
        let (b, recv) = channel();
        pending.0.push_back((6, recv));
        a.send(()).unwrap();
        pending.fit(6).unwrap();
        assert_eq!(pending.0.len(), 1);
        drop(b);
        assert!(pending.fit(5).is_err());
    }
}
