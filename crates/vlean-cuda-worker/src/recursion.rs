//! Link and join proofs on the device. The recursive verifier generates its own traces there and
//! the boundary rows are uploaded.
use crate::run::JobTimings;
use crate::{Device, PhasePeaks};
use eyre::{ensure, eyre, Result, WrapErr};
use openvm_cpu_backend::CpuBackend;
use openvm_cuda_backend::{data_transporter::transport_matrix_h2d_row, GpuBackend};
use openvm_cuda_common::{
    memory_manager::{device_memory_used, MemTracker},
    stream::{device_synchronize, GpuDeviceCtx},
};
use openvm_recursion_circuit::system::VerifierTraceGen;
use openvm_stark_backend::{
    proof::Proof,
    prover::{AirProvingContext, CommittedTraceData, MatrixDimensions, ProvingContext},
    StarkEngine,
};
use serde_json::json;
use std::{
    sync::{atomic::Ordering, Arc},
    time::Instant,
};
use vlean_circuit::SC;
use vlean_gpu_witness::{join, link, Boundary, Mode, RecursionDevice};
use vlean_hash::Digest;
use vlean_join::{JoinKey, Vk};
use vlean_link::{LinkKey, SubCircuit};

type Cache = CommittedTraceData<GpuBackend>;

impl RecursionDevice for Device {
    type Backend = GpuBackend;
    type Ctx = GpuDeviceCtx;

    fn ctx(&self) -> &GpuDeviceCtx {
        &self.engine.device().device_ctx
    }

    fn upload(
        &self,
        trace: AirProvingContext<CpuBackend<SC>>,
    ) -> Result<AirProvingContext<GpuBackend>> {
        ensure!(trace.cached_mains.is_empty(), "cached boundary trace");
        let matrix = transport_matrix_h2d_row(&trace.common_main, self.ctx())
            .wrap_err("upload boundary trace")?;
        Ok(AirProvingContext::simple(matrix, trace.public_values))
    }
}

/// One proving key on the device, with every child key committed for it so far.
struct Layer {
    device: Device,
    pre_hash: Digest,
    /// By the layer flag of the child.
    caches: [Option<Cache>; 3],
}

impl Layer {
    /// The child key committed on the device. It has to match the commitment that the CPU pins.
    fn cache(
        device: &Device,
        slot: &mut Option<Cache>,
        sub: &SubCircuit,
        vk: &Vk,
        pin: impl FnOnce() -> Result<Digest>,
    ) -> Result<Cache> {
        if let Some(cache) = slot {
            return Ok(cache.clone());
        }
        let cache = VerifierTraceGen::<GpuBackend, SC, GpuDeviceCtx>::commit_child_vk(
            sub,
            &device.engine,
            vk,
        );
        device_synchronize()?;
        ensure!(
            cache.commitment == pin()?,
            "the CUDA commitment to the child key differs from its pin"
        );
        Ok(slot.insert(cache).clone())
    }
}

/// Every recursive key goes to the device on first use and stays there.
pub struct Recursion {
    peak: Arc<PhasePeaks>,
    /// Link, then the joins by their flag.
    layers: [Option<Layer>; 3],
}

impl Recursion {
    pub fn new(peak: Arc<PhasePeaks>) -> Self {
        Self {
            peak,
            layers: [None, None, None],
        }
    }

    fn prove(
        &mut self,
        flag: usize,
        index: usize,
        pk: &openvm_stark_backend::keygen::types::MultiStarkProvingKey<SC>,
        timings: &JobTimings,
        trace: impl FnOnce(&Device, &mut [Option<Cache>; 3]) -> Result<ProvingContext<GpuBackend>>,
    ) -> Result<Proof<SC>> {
        let stage = ["link", "join_first", "join_recursive"][flag];
        let slot = &mut self.layers[flag];
        if slot.is_none() {
            *slot = Some(Layer {
                device: timings
                    .measure("device_key", || Device::new(stage, pk, self.peak.clone()))?,
                pre_hash: pk.vk_pre_hash,
                caches: [None, None, None],
            });
        }
        let layer = slot.as_mut().expect("the layer was just filled");
        ensure!(
            layer.pre_hash == pk.vk_pre_hash,
            "another {stage} key is resident"
        );
        let Layer { device, caches, .. } = layer;

        self.peak.0.store(0, Ordering::Relaxed);
        let memory = MemTracker::start_and_reset_peak("recursion");
        let start = Instant::now();
        let context = timings.measure("trace", || -> Result<_> {
            let context = trace(device, caches)?;
            device_synchronize()?;
            Ok(context)
        })?;
        let trace_seconds = start.elapsed().as_secs_f64();
        memory.emit_metrics_with_label("recursion.trace");
        let active = context.per_trace.len();
        let cells: usize = context
            .per_trace
            .iter()
            .map(|(_, t)| t.common_main.height() * t.common_main.width())
            .sum();
        let start = Instant::now();
        let proof = timings.measure("prove", || -> Result<_> {
            let proof = device
                .engine
                .prove(&device.key, context)
                .map_err(|e| eyre!("CUDA {stage} prover: {e:?}"))?;
            device_synchronize()?;
            Ok(proof)
        })?;
        memory.emit_metrics();
        println!(
            "{}",
            json!({"event": "cuda_recursion", "stage": stage, "index": index,
                "active_airs": active, "cells": cells,
                "trace_seconds": trace_seconds, "prove_seconds": start.elapsed().as_secs_f64(),
                "device_peak_bytes": self.peak.0.load(Ordering::Relaxed),
                "device_used_bytes": device_memory_used(),
            })
        );
        Ok(proof)
    }
}

impl Recursion {
    pub(super) fn link(
        &mut self,
        index: usize,
        key: &LinkKey,
        child: &Proof<SC>,
        boundary: &Boundary<'_>,
        timings: &JobTimings,
    ) -> Result<Proof<SC>> {
        let tables = timings.measure("boundary_trace", || link::traces(boundary))?;
        self.prove(0, index, key.proving_key(), timings, |device, caches| {
            let cache = Layer::cache(device, &mut caches[0], key.sub(), key.kernel(), || {
                Ok(key.kernel_pin().cached_commit)
            })?;
            link::proving_ctx_from_traces(key, device, &cache, child, tables)
        })
    }

    pub(super) fn join(
        &mut self,
        index: usize,
        key: &JoinKey,
        children: &[Proof<SC>],
        mode: Mode<'_>,
        timings: &JobTimings,
    ) -> Result<Proof<SC>> {
        let pk = key.proving_key();
        self.prove(key.flag().into(), index, pk, timings, |device, caches| {
            let cache = |flag: u32| {
                let slot = &mut caches[flag as usize];
                Layer::cache(device, slot, key.sub(), key.child_vk(flag)?, || {
                    Ok(key.child_pin(flag)?.cached_commit)
                })
            };
            join::proving_ctx_on(key, device, cache, children, mode)
        })
    }
}
