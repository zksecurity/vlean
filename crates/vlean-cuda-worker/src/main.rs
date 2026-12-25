//! Execute a GPU plan on one device. The CUDA allocator initializes before
//! main, so set CUDA_VISIBLE_DEVICES before launching the worker.
mod kernel_trace;
mod range_trace;
#[cfg(feature = "cuda-recursion")]
mod recursion;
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
use openvm_stark_backend::{
    keygen::types::MultiStarkProvingKey,
    proof::Proof,
    prover::{
        AirProvingContext, DeviceDataTransporter, DeviceMultiStarkProvingKey, ProvingContext,
    },
    StarkEngine,
};
use range_trace::RangeTracer;
use run::{JobTimings, KernelKeys, KernelRun};
use serde_json::json;
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        atomic::{AtomicU64, Ordering},
        Arc,
    },
    time::Instant,
};
use vlean_circuit::{RANGE12_AIR, RANGE16_AIR, SC};
use vlean_gpu_witness::kernel::poseidon::CompactTraces;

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

    fn prove(
        &self,
        index: usize,
        compact: CompactTraces,
        timings: &JobTimings,
        tracer: &PoseidonTracer,
        ranges: &RangeTracer,
    ) -> Result<Proof<SC>> {
        self.peak.0.store(0, Ordering::Relaxed);
        let memory = MemTracker::start_and_reset_peak("kernel");
        let (active, cells) = compact
            .dimensions()
            .fold((0usize, 0usize), |(n, c), (_, h, w)| (n + 1, c + h * w));
        let mut traces = compact.traces;
        // The host computes the two reference matrices only in differential mode.
        let range_airs = [RANGE16_AIR, RANGE12_AIR];
        let references = range_airs.map(|air| traces[air].take());
        let public_values: Vec<_> = traces
            .iter()
            .map(|t| {
                t.as_ref()
                    .map_or_else(Vec::new, |t| t.public_values.clone())
            })
            .collect();

        let context = timings.measure("upload", || -> Result<_> {
            let mut airs = Vec::with_capacity(active);
            // Each host matrix is freed as soon as it is on the device.
            for (air, trace) in traces.into_iter().enumerate() {
                let Some(trace) = trace else { continue };
                let matrix =
                    transport_matrix_h2d_row(&trace.matrix, &self.engine.device().device_ctx)
                        .wrap_err_with(|| format!("upload trace of AIR {air}"))?;
                airs.push((air, AirProvingContext::simple(matrix, trace.public_values)));
            }
            if let Some(requests) = &compact.poseidon {
                let start = Instant::now();
                let matrix = tracer.trace(requests, &self.engine.device().device_ctx)?;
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
            let matrices = ranges.trace(&airs, ctx)?;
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
            Ok(ProvingContext::new(airs))
        })?;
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
    registry: PathBuf,
    export: PathBuf,
    budget: vlean_gpu_plan::Budget,
}

fn run(work: &Path, shard: (usize, usize), recursive: bool, stream: Option<Stream>) -> Result<()> {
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
    let keys = KernelKeys::new()?;
    println!(
        "{}",
        json!({"event": "cuda_worker", "work_dir": work, "shard": shard,
            "batches": run.as_ref().map(KernelRun::batches), "assigned": run.as_ref().map(|r| r.assigned().len()),
            "visible_devices": std::env::var("CUDA_VISIBLE_DEVICES").ok(),
            "threads": rayon::current_num_threads(), "prepare_jobs":if stream.is_some(){1}else{jobs}, "stream":stream.is_some(),
            "open_seconds": open_seconds, "keygen_seconds": keygen.elapsed().as_secs_f64(),
        })
    );
    let device = Device::new("kernel", keys.proving_key(), peak.clone())?;
    let ranges = RangeTracer::new(&keys.proving_key().get_vk())?;
    let tracer = PoseidonTracer::new(check.then(|| {
        (
            vlean_circuit::KernelCircuit::new(),
            keys.proving_key().get_vk(),
        )
    }));
    let setup_seconds = start.elapsed().as_secs_f64();
    let run = if let Some(inputs) = stream {
        let run = KernelRun::stream(work, &inputs, &keys, check, |index, traces, timings| {
            device.prove(index, traces, timings, &tracer, &ranges)
        })?;
        println!(
            "{}",
            json!({"event":"cuda_stream","success":true,"batches":run.batches(),"seconds":start.elapsed().as_secs_f64()})
        );
        run
    } else {
        let run = run.expect("offline plan");
        let assigned = run.assigned();
        let (mut proved, mut reused) = (0, 0);
        let mut phases = BTreeMap::<_, f64>::new();
        let result: Result<()> = run.schedule(&keys, jobs, |index, prepared| {
            let batch = run.prove(index, &keys, prepared, |traces, timings| {
                device.prove(index, traces, timings, &tracer, &ranges)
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
        drop((device, keys, tracer, ranges));
        prove_recursion(&run, peak)?;
    }
    Ok(())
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

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let parsed = (|| -> Result<_> {
        match args.as_slice() {
        [work, flag, registry, export, device, host] if flag=="--stream" => {
            ensure!(cfg!(feature="cuda-recursion"),"--stream needs the cuda-recursion feature");
            let budget=vlean_gpu_plan::Budget {
                device_mib:device.to_string_lossy().parse().wrap_err("invalid device budget")?,
                host_mib:host.to_string_lossy().parse().wrap_err("invalid host budget")?,
            };
            budget.validate()?;
            Ok((work.clone(),(0,1),true,Some(Stream{registry:registry.into(),export:export.into(),budget})))
        }
        [work] => Ok((work.clone(), (0, 1), false,None)),
        [work, flag] if flag == "--recursive" => {
            if cfg!(feature = "cuda-recursion") {
                Ok((work.clone(), (0, 1), true,None))
            } else {
                Err(eyre!(
                    "--recursive needs a build with the cuda-recursion feature"
                ))
            }
        }
        [work, flag, shard] if flag == "--shard" => {
            KernelRun::parse_shard(&shard.to_string_lossy())
                .map(|shard| (work.clone(), shard, false,None))
        }
        _ => Err(eyre!(
            "usage: vlean-cuda-worker WORK_DIR [--shard I/N | --recursive | --stream REGISTRY EXPORT DEVICE_MIB HOST_MIB]"
        )),
    }
    })();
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
