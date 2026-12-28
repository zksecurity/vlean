//! Each CUDA process owns one device. The allocator initializes before main,
//! so the coordinator sets CUDA_VISIBLE_DEVICES before spawning each worker.
mod expansion;
mod interpolation;
mod kernel_trace;
mod range_trace;
#[cfg(feature = "cuda-recursion")]
mod recursion;
mod reuse;
mod run;

use eyre::{ensure, eyre, Result, WrapErr};
use kernel_trace::PoseidonTracer;
use metrics::{
    Counter, Gauge, GaugeFn, Histogram, Key, KeyName, Metadata, Recorder, SharedString, Unit,
};
use openvm_cuda_backend::{
    data_transporter::transport_matrix_h2d_row, BabyBearPoseidon2GpuEngine, GpuBackend,
};
use openvm_cuda_common::copy::MemCopyD2H;
use openvm_cuda_common::{
    memory_manager::{device_memory_used, MemTracker},
    stream::device_synchronize,
};
use openvm_stark_backend::prover::MatrixDimensions;
use openvm_stark_backend::{
    keygen::types::MultiStarkProvingKey,
    proof::Proof,
    prover::{
        AirProvingContext, DeviceDataTransporter, DeviceMultiStarkProvingKey, ProvingContext,
    },
    StarkEngine,
};
use range_trace::RangeTracer;
use run::Witness;
use run::{JobTimings, KernelKeys, KernelRun};
use serde_json::json;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        atomic::{AtomicU64, Ordering},
        mpsc::Sender,
        Arc,
    },
    time::Instant,
};
use vlean_circuit::{RANGE12_AIR, RANGE16_AIR, SC};
use vlean_gpu_witness::kernel::witness::compact::Programs;

struct Generators<'a> {
    poseidon: PoseidonTracer,
    ranges: RangeTracer,
    vk: &'a vlean_join::Vk,
    expander: Option<&'a expansion::Expander>,
}

/// The allocator publishes its peak only as a metric. Keep that gauge and drop everything else.
#[derive(Default)]
struct PeakRecorder(Arc<PhasePeaks>);

/// OpenVM resets the peak at phase boundaries. A final gauge reading alone
/// would report only the memory used since the last reset.
#[derive(Default)]
struct PhasePeaks(AtomicU64);

impl GaugeFn for PhasePeaks {
    fn increment(&self, _: f64) {}
    fn decrement(&self, _: f64) {}
    fn set(&self, bytes: f64) {
        self.0.fetch_max(bytes as u64, Ordering::Relaxed);
    }
}

impl Recorder for PeakRecorder {
    fn describe_counter(&self, _: KeyName, _: Option<Unit>, _: SharedString) {}
    fn describe_gauge(&self, _: KeyName, _: Option<Unit>, _: SharedString) {}
    fn describe_histogram(&self, _: KeyName, _: Option<Unit>, _: SharedString) {}
    fn register_counter(&self, _: &Key, _: &Metadata<'_>) -> Counter {
        Counter::noop()
    }
    fn register_gauge(&self, key: &Key, _: &Metadata<'_>) -> Gauge {
        if key.name() == "gpu_mem.local_peak_bytes" {
            Gauge::from_arc(self.0.clone())
        } else {
            Gauge::noop()
        }
    }
    fn register_histogram(&self, _: &Key, _: &Metadata<'_>) -> Histogram {
        Histogram::noop()
    }
}

/// One device with a proving key resident.
struct Device {
    engine: BabyBearPoseidon2GpuEngine,
    key: DeviceMultiStarkProvingKey<GpuBackend>,
    peak: Arc<PhasePeaks>,
}

impl Device {
    fn new(stage: &str, pk: &MultiStarkProvingKey<SC>, peak: Arc<PhasePeaks>) -> Result<Self> {
        let start = Instant::now();
        let engine = BabyBearPoseidon2GpuEngine::new(pk.params.clone());
        let engine_seconds = start.elapsed().as_secs_f64();
        let start = Instant::now();
        let key = engine.device().transport_pk_to_device(pk);
        device_synchronize()?;
        println!(
            "{}",
            json!({"event": "cuda_key", "stage": stage, "airs": pk.per_air.len(),
                "engine_seconds": engine_seconds,
                "transport_seconds": start.elapsed().as_secs_f64(),
                "device_used_bytes": device_memory_used(),
            })
        );
        Ok(Self { engine, key, peak })
    }

    fn generate(
        &self,
        index: usize,
        witness: Witness,
        generators: &Generators,
        public_values: &mut [Vec<vlean_hash::F>],
    ) -> Result<(ProvingContext<GpuBackend>, usize, usize)> {
        let range_airs = [RANGE16_AIR, RANGE12_AIR];
        let ctx = &self.engine.device().device_ctx;
        let vk = generators.vk;

        let (mut airs, requests, references) = match witness {
            Witness::Host(mut compact) => {
                let references = range_airs.map(|air| compact.traces[air].take());
                let mut airs = Vec::new();
                for (air, trace) in compact.traces.into_iter().enumerate() {
                    let Some(trace) = trace else { continue };
                    let matrix = transport_matrix_h2d_row(&trace.matrix, ctx)
                        .wrap_err_with(|| format!("upload trace of AIR {air}"))?;
                    public_values[air] = trace.public_values.clone();
                    airs.push((air, AirProvingContext::simple(matrix, trace.public_values)));
                }
                (airs, compact.poseidon, references)
            }
            Witness::Device {
                inputs,
                mut reference,
                shape,
            } => {
                let expander = generators
                    .expander
                    .ok_or_else(|| eyre!("missing CUDA expansion programs"))?;
                let start = Instant::now();
                let expanded = expander.expand(&inputs, ctx)?;
                let expand = start.elapsed().as_secs_f64();
                let (airs, requests) = expander.assign(expanded, vk, ctx)?;
                let assign = start.elapsed().as_secs_f64() - expand;
                let dims = inputs.dimensions(vk, requests.as_ref().map_or(0, |p| p.rows().len()));
                ensure!(
                    vlean_gpu_plan::Shape::from_dimensions(vk, dims.iter().copied()) == shape,
                    "device trace shape differs from GPU plan"
                );
                ensure!(
                    airs.len() == inputs.tables.len(),
                    "wrong number of expanded tables"
                );
                for ((air, context), table) in airs.iter().zip(&inputs.tables) {
                    ensure!(
                        *air == table.air
                            && context.common_main.height() == table.height
                            && context.common_main.width() == table.width
                            && context.public_values == table.public_values,
                        "expanded AIR {air} has the wrong dimensions or public values"
                    );
                    public_values[*air] = table.public_values.clone();
                    if let Some(expected) = &mut reference {
                        let host = expected.traces[*air]
                            .take()
                            .ok_or_else(|| eyre!("unexpected device AIR {air}"))?;
                        ensure!(
                            host.public_values == table.public_values
                                && host.matrix.width == table.width,
                            "AIR {air} reference metadata differs"
                        );
                        kernel_trace::compare(
                            &context.common_main.to_host_on(ctx)?,
                            &host.matrix.values,
                            table.width,
                        )
                        .wrap_err_with(|| format!("check expanded AIR {air}"))?;
                    }
                }
                let mut references = [None, None];
                if let Some(mut expected) = reference {
                    references = range_airs.map(|air| expected.traces[air].take());
                    ensure!(
                        expected.traces.iter().all(Option::is_none),
                        "missing device AIR"
                    );
                    ensure!(
                        requests.as_ref().map(|p| p.rows())
                            == expected.poseidon.as_ref().map(|p| p.rows()),
                        "device Poseidon requests differ"
                    );
                }
                println!(
                    "{}",
                    json!({"event":"device_witness","index":index,"tables":airs.len(),"expand_seconds":expand,"lookup_seconds":assign,"checked":references[0].is_some()})
                );
                (airs, requests, references)
            }
        };
        if let Some(requests) = &requests {
            let start = Instant::now();
            let matrix = generators.poseidon.trace(requests, ctx)?;
            device_synchronize()?;
            println!(
                "{}",
                json!({"event":"poseidon_trace","index":index,"rows":requests.rows().len(),
                    "height":requests.height(),"seconds":start.elapsed().as_secs_f64()})
            );
            airs.push((requests.air(), AirProvingContext::simple(matrix, vec![])));
        }
        let ctx = &self.engine.device().device_ctx;
        let start = Instant::now();
        let matrices = generators.ranges.trace(&airs, ctx)?;
        for ((air, matrix), reference) in range_airs.into_iter().zip(matrices).zip(references) {
            if let Some(trace) = reference {
                kernel_trace::compare(
                    &matrix.to_host_on(ctx)?,
                    &trace.matrix.values,
                    trace.matrix.width,
                )
                .wrap_err_with(|| format!("check range AIR {air}"))?;
            }
            airs.push((air, AirProvingContext::simple(matrix, vec![])));
        }
        // Range AIRs precede the other tables in the verifying key.
        airs.rotate_right(2);
        device_synchronize()?;
        println!(
            "{}",
            json!({"event":"range_trace","index":index,"seconds":start.elapsed().as_secs_f64()})
        );
        let cells: usize = airs
            .iter()
            .map(|(_, a)| a.common_main.width() * a.common_main.height())
            .sum();
        let active = airs.len();
        Ok((ProvingContext::new(airs), active, cells))
    }

    fn prove(
        &self,
        index: usize,
        witness: Witness,
        timings: &JobTimings,
        generators: &Generators,
        uploaded: impl FnOnce() -> Result<()>,
    ) -> Result<Proof<SC>> {
        self.peak.0.store(0, Ordering::Relaxed);
        let memory = MemTracker::start_and_reset_peak("kernel");
        let mut public_values = vec![vec![]; generators.vk.inner.per_air.len()];
        let (context, active, cells) = timings.measure("upload", || {
            self.generate(index, witness, generators, &mut public_values)
        })?;
        uploaded()?;
        memory.emit_metrics_with_label("kernel.upload");
        let proof = timings.measure("prove", || -> Result<_> {
            let proof = self
                .engine
                .prove(&self.key, context)
                .map_err(|e| eyre!("CUDA prover: {e:?}"))?;
            device_synchronize()?;
            Ok(proof)
        })?;
        memory.emit_metrics();
        println!(
            "{}",
            json!({"event": "cuda_kernel", "index": index, "active_airs": active, "cells": cells,
                "device_peak_bytes": self.peak.0.load(Ordering::Relaxed),
                "device_used_bytes": device_memory_used(),
            })
        );
        ensure!(
            proof.public_values == public_values,
            "the CUDA proof has different public values from its traces"
        );
        Ok(proof)
    }
}

struct Stream {
    stream_links: bool,
    certificates: vlean_gpu_plan::Certificates,
    previous: Option<PathBuf>,
    publication: Option<PathBuf>,
    registry: PathBuf,
    export: PathBuf,
    budget: vlean_gpu_plan::Budget,
}

/// With `VLEAN_GPU_EARLY_PUBLICATION=1`, a stream that publishes reads the export while K runs.
/// This takes host memory outside the planner's budget.
fn run(work: &Path, shard: (usize, usize), recursive: bool, stream: Option<Stream>) -> Result<()> {
    let early = match std::env::var("VLEAN_GPU_EARLY_PUBLICATION").as_deref() {
        Ok("0") | Err(std::env::VarError::NotPresent) => false,
        Ok("1") => true,
        _ => return Err(eyre!("VLEAN_GPU_EARLY_PUBLICATION must be 0 or 1")),
    };
    let stream = stream.as_ref();
    match stream {
        Some(Stream {
            publication: Some(output),
            export,
            ..
        }) if early => vlean_gpu_plan::publish_during_proving(work, export, output, |sealed| {
            prove(work, shard, recursive, stream, Some(sealed))
        }),
        _ => prove(work, shard, recursive, stream, None).map(drop),
    }
}

/// `sealed` is told when the plan of a stream is complete. Its owner then publishes.
fn prove(
    work: &Path,
    shard: (usize, usize),
    recursive: bool,
    stream: Option<&Stream>,
    sealed: Option<Sender<()>>,
) -> Result<KernelRun> {
    let start = Instant::now();
    let recorder = PeakRecorder::default();
    let peak = recorder.0.clone();
    metrics::set_global_recorder(recorder).map_err(|e| eyre!("install metrics recorder: {e}"))?;
    let run = stream
        .is_none()
        .then(|| KernelRun::open(work, shard))
        .transpose()?;
    let jobs = std::env::var("VLEAN_GPU_PREPARE_JOBS")
        .map_or(Ok(1), |s| s.parse::<usize>())
        .wrap_err("invalid VLEAN_GPU_PREPARE_JOBS")?;
    ensure!(jobs > 0, "VLEAN_GPU_PREPARE_JOBS must be positive");
    let check = std::env::var_os("VLEAN_CHECK_DEVICE_TRACE").is_some();
    let shard = format!("{}/{}", shard.0, shard.1);
    let open_seconds = start.elapsed().as_secs_f64();
    let keygen = Instant::now();
    let mut keys = KernelKeys::new()?;
    println!(
        "{}",
        json!({"event": "cuda_worker", "work_dir": work, "shard": shard,
            "batches": run.as_ref().map(KernelRun::batches), "assigned": run.as_ref().map(|r| r.assigned().len()),
            "persist_certificates":stream.as_ref().map(|s| s.certificates == vlean_gpu_plan::Certificates::Persist),
            "visible_devices": std::env::var("CUDA_VISIBLE_DEVICES").ok(),
            "threads": rayon::current_num_threads(), "prepare_jobs":if stream.is_some(){1}else{jobs}, "stream":stream.is_some(),
            "open_seconds": open_seconds, "keygen_seconds": keygen.elapsed().as_secs_f64(),
        })
    );
    #[cfg(feature = "cuda-recursion")]
    if let Some(inputs) = stream {
        if let Some(devices) = run::team::devices()? {
            ensure!(
                !check && std::env::var("VLEAN_GPU_EXPAND").map_or(true, |s| s == "1"),
                "device teams require expansion without a reference trace"
            );
            let run = run::team::stream(work, inputs, &keys, devices)?;
            return finish_stream(run, inputs, sealed, start, peak);
        }
    }
    let device = Device::new("kernel", keys.proving_key(), peak.clone())?;
    let ranges = RangeTracer::new(&keys.proving_key().get_vk())?;
    let tracer = PoseidonTracer::new(check.then(|| {
        (
            vlean_circuit::KernelCircuit::new(),
            keys.proving_key().get_vk(),
        )
    }));
    let expand = match std::env::var("VLEAN_GPU_EXPAND").as_deref() {
        Ok("0") => false,
        Ok("1") | Err(std::env::VarError::NotPresent) => true,
        _ => return Err(eyre!("VLEAN_GPU_EXPAND must be 0 or 1")),
    };
    ensure!(
        expand
            || !stream
                .as_ref()
                .is_some_and(|s| s.certificates == vlean_gpu_plan::Certificates::Direct),
        "direct lowering requires device trace expansion"
    );
    let expander = expand
        .then(|| {
            let programs = Programs::new(&vlean_circuit::KernelCircuit::new(), &keys.vk)?;
            expansion::Expander::new(programs, &device.engine.device().device_ctx)
        })
        .transpose()?;
    keys.programs = expander.as_ref().map(expansion::Expander::programs);
    let generators = Generators {
        poseidon: tracer,
        ranges,
        vk: &keys.vk,
        expander: expander.as_ref(),
    };
    let setup_seconds = start.elapsed().as_secs_f64();
    let run = if let Some(inputs) = stream {
        let run = KernelRun::stream(
            work,
            inputs,
            &keys,
            check,
            #[cfg(feature = "cuda-recursion")]
            peak.clone(),
            |index, traces, timings, uploaded| {
                device.prove(index, traces, timings, &generators, uploaded)
            },
        )?;
        drop(generators);
        drop(keys);
        drop((expander, device));
        return finish_stream(run, inputs, sealed, start, peak);
    } else {
        let run = run.expect("offline plan");
        let assigned = run.assigned();
        let (mut proved, mut reused) = (0, 0);
        let mut phases = BTreeMap::<_, f64>::new();
        let result: Result<()> = run.schedule(&keys, jobs, |index, prepared| {
            let batch = run.prove(index, &keys, prepared, |traces, timings| {
                device.prove(index, traces, timings, &generators, || Ok(()))
            })?;
            *(if batch.created {
                &mut proved
            } else {
                &mut reused
            }) += 1;
            for (name, seconds) in batch.phase_seconds {
                *phases.entry(name).or_default() += seconds;
            }
            Ok(())
        });
        println!(
            "{}",
            json!({"event": "cuda_run", "success": result.is_ok(), "shard": shard,
                "batches": run.batches(), "assigned": assigned.len(),
                "proved": proved, "reused": reused, "phase_seconds": phases,
                "setup_seconds": setup_seconds, "seconds": start.elapsed().as_secs_f64(),
            })
        );
        result?;
        run
    };
    if recursive {
        // Free the K keys on both sides before the recursive ones are built.
        drop(generators);
        drop(keys);
        drop((expander, device));
        prove_recursion(&run, peak)?;
    }
    Ok(run)
}

fn finish_stream(
    run: KernelRun,
    inputs: &Stream,
    sealed: Option<Sender<()>>,
    start: Instant,
    peak: Arc<PhasePeaks>,
) -> Result<KernelRun> {
    if let Some(sealed) = &sealed {
        // A publication thread that failed reports its error when it is joined.
        if sealed.send(()).is_err() {
            eprintln!("{}", json!({"event": "publication_thread_stopped"}));
        }
    }
    println!(
        "{}",
        json!({"event":"cuda_stream","success":true,"batches":run.batches(),"seconds":start.elapsed().as_secs_f64()})
    );
    if let (None, Some(output)) = (&sealed, &inputs.publication) {
        vlean_gpu_plan::publish_during_recursion(&run.root, &inputs.export, output, || {
            prove_recursion(&run, peak)
        })?;
    } else {
        prove_recursion(&run, peak)?;
    }
    Ok(run)
}

#[cfg(feature = "cuda-recursion")]
fn prove_recursion(run: &KernelRun, peak: Arc<PhasePeaks>) -> Result<()> {
    let start = Instant::now();
    let result = run.prove_recursion(&mut recursion::Recursion::new(peak));
    println!(
        "{}",
        json!({"event": "cuda_recursion_run", "success": result.is_ok(),
            "seconds": start.elapsed().as_secs_f64()})
    );
    result
}

#[cfg(not(feature = "cuda-recursion"))]
fn prove_recursion(_: &KernelRun, _: Arc<PhasePeaks>) -> Result<()> {
    unreachable!("main rejects --recursive in this build")
}

type Command = (PathBuf, (usize, usize), bool, Option<Stream>);

fn parse(args: &[std::ffi::OsString]) -> Result<Command> {
    let usage = concat!(
        "usage: vlean-cuda-worker WORK_DIR [--shard I/N | --recursive | ",
        "--stream REGISTRY EXPORT DEVICE_MIB HOST_MIB [--no-certificates] [--reuse OLD_DIR] [--publish OUTPUT]]"
    );
    let command = match args {
        [work, flag, registry, export, device, host, rest @ ..] if flag == "--stream" => {
            let (certificates, rest) = match rest {
                [flag, tail @ ..] if flag == "--no-certificates" => {
                    (vlean_gpu_plan::Certificates::Memory, tail)
                }
                _ => (vlean_gpu_plan::Certificates::Persist, rest),
            };
            let certificates = match std::env::var("VLEAN_GPU_DIRECT").as_deref() {
                Ok("1") => {
                    ensure!(
                        certificates == vlean_gpu_plan::Certificates::Memory,
                        "direct lowering requires --no-certificates"
                    );
                    vlean_gpu_plan::Certificates::Direct
                }
                Ok("0") | Err(std::env::VarError::NotPresent) => certificates,
                _ => return Err(eyre!("VLEAN_GPU_DIRECT must be 0 or 1")),
            };
            let stream_links = match std::env::var("VLEAN_GPU_STREAM_LINKS").as_deref() {
                Ok("0") | Err(std::env::VarError::NotPresent) => false,
                Ok("1") => true,
                _ => return Err(eyre!("VLEAN_GPU_STREAM_LINKS must be 0 or 1")),
            };
            let (publication, rest) = match rest {
                [head @ .., flag, path] if flag == "--publish" => {
                    let output = PathBuf::from(path);
                    ensure!(!output.try_exists()?, "publication already exists");
                    (Some(output), head)
                }
                _ => (None, rest),
            };
            let previous = match rest {
                [] => None,
                [flag, path] if flag == "--reuse" => {
                    let dir = PathBuf::from(path);
                    ensure!(dir.is_dir(), "missing previous GPU work directory {dir:?}");
                    Some(dir)
                }
                _ => return Err(eyre!(usage)),
            };
            let budget = vlean_gpu_plan::Budget {
                device_mib: device
                    .to_string_lossy()
                    .parse()
                    .wrap_err("invalid device budget")?,
                host_mib: host
                    .to_string_lossy()
                    .parse()
                    .wrap_err("invalid host budget")?,
            };
            budget.validate()?;
            (
                work.into(),
                (0, 1),
                true,
                Some(Stream {
                    stream_links,
                    certificates,
                    previous,
                    publication,
                    registry: registry.into(),
                    export: export.into(),
                    budget,
                }),
            )
        }
        [work] => (work.into(), (0, 1), false, None),
        [work, flag] if flag == "--recursive" => (work.into(), (0, 1), true, None),
        [work, flag, shard] if flag == "--shard" => (
            work.into(),
            KernelRun::parse_shard(&shard.to_string_lossy())?,
            false,
            None,
        ),
        _ => return Err(eyre!(usage)),
    };
    ensure!(
        !command.2 || cfg!(feature = "cuda-recursion"),
        "--recursive and --stream need a build with the cuda-recursion feature"
    );
    Ok(command)
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    #[cfg(feature = "cuda-recursion")]
    if let [work, flag] = &args[..] {
        if flag == "--device-pipe" {
            return run::team::child_main(work.into());
        }
    }
    let parsed = parse(&args);
    let (work, shard, recursive, stream) = match parsed {
        Ok(parsed) => parsed,
        Err(error) => {
            eprintln!("{error}");
            return 2.into();
        }
    };
    // Trace construction still walks kernel terms recursively.
    let result = std::thread::Builder::new()
        .stack_size(vlean_gpu_plan::STACK)
        .spawn(move || run(Path::new(&work), shard, recursive, stream))
        .wrap_err("start the proving thread")
        .and_then(|thread| {
            thread
                .join()
                .unwrap_or_else(|_| Err(eyre!("the proving thread panicked")))
        });
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error:#}");
            ExitCode::FAILURE
        }
    }
}
