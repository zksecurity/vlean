//! What a kernel proof costs, and whether the device and the host can take it.
use crate::Shape;
use eyre::{ensure, Result};
use openvm_stark_backend::{
    keygen::types::MultiStarkVerifyingKey,
    memory_metering::{ProvingMemoryConfig, ProvingMemoryCounts},
    StarkEngine,
};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde::{Deserialize, Serialize};
use std::fmt;
use vlean_cert::Certificate;
use vlean_circuit::{Engine, KernelCircuit, SC};
use vlean_gpu_witness::kernel::witness::compact::{self, KernelInputs, LookupBounds, Programs};

/// Reserve for the resident proving key, the driver and pool fragmentation.
const DEVICE_RESERVE_MIB: u64 = 2048;
/// Reserve for keys, lookup maps and the process itself.
const HOST_RESERVE_MIB: u64 = 2048;
/// Host bytes for each padded trace cell while a worker prepares and proves a batch. Large batches
/// peak at 9 to 11 bytes. The rest covers a second copy of the traces (4 bytes) for differential
/// checks, and variation between batches.
const HOST_CELL_BYTES: u64 = 18;
/// Host bytes for each padded trace cell while a batch is planned: the best cut, a candidate that
/// may not fit, its copies and the replay. Offline planning peaks at 9 to 12 bytes for each cell of
/// the largest accepted batch.
const PLANNING_CELL_BYTES: u64 = 14;
/// Without a replay thread holding a second certificate, the 39,326-declaration
/// stream peaked at 38,453 MiB for a largest batch of 4.99 billion cells.
/// Budget twelve bytes per cell even when the measured peak was about eight.
const FAST_PLANNING_CELL_BYTES: u64 = 12;
/// Padded cells for each interaction slot, to predict the device memory of unmeasured batches.
/// Large batches have 4.1 to 4.7.
const CELLS_PER_SLOT: u64 = 4;
/// Permutations left for the boundary in the link circuit, whose tables have 2^21 rows.
const LINK_HASHES: u64 = 1 << 20;

#[derive(Clone, Copy, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Budget {
    pub device_mib: u64,
    pub host_mib: u64,
}

fn mib(cells: u64, bytes: u64) -> u64 {
    cells.saturating_mul(bytes).div_ceil(1 << 20)
}

impl Shape {
    /// Estimated host reservation to prepare and prove one batch, including the fixed overhead.
    /// The reservations of batches that overlap add up. Planning at the same time is not included,
    /// see [`crate::AcceptedBatch::planning_mib`].
    pub fn host_mib(self) -> u64 {
        HOST_RESERVE_MIB + mib(self.padded_cells, HOST_CELL_BYTES)
    }
}

impl Budget {
    pub fn validate(self) -> Result<()> {
        ensure!(
            self.device_mib > DEVICE_RESERVE_MIB && self.host_mib > HOST_RESERVE_MIB,
            "expected more than {DEVICE_RESERVE_MIB} MiB of device memory and \
             {HOST_RESERVE_MIB} MiB of host memory"
        );
        Ok(())
    }
}

/// How much of each limit one batch uses. A batch fits when no value is above 1. The memory
/// values leave the fixed reserves out, so that they grow with the traces.
#[derive(Clone, Copy, Debug, Serialize)]
pub struct Load {
    pub device_mib: u64,
    pub host_mib: u64,
    pub device: f64,
    pub host: f64,
    pub interactions: f64,
    pub height: f64,
    pub link: f64,
}

impl Load {
    /// The load of a batch that no certificate can hold.
    pub fn oversize() -> Self {
        Self {
            device_mib: 0,
            host_mib: 0,
            device: 0.0,
            host: 0.0,
            interactions: 0.0,
            height: 2.0,
            link: 0.0,
        }
    }
    pub fn max(&self) -> f64 {
        [
            self.device,
            self.host,
            self.interactions,
            self.height,
            self.link,
        ]
        .into_iter()
        .fold(0.0, f64::max)
    }
    pub fn fits(&self) -> bool {
        self.max() <= 1.0
    }
}

impl fmt::Display for Load {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} MiB of device memory ({:.0}% of its budget), {} MiB of host memory ({:.0}%), \
             {:.0}% of the interaction bound, {:.0}% of the trace height, {:.0}% of the link hashes",
            self.device_mib,
            100.0 * self.device,
            self.host_mib,
            100.0 * self.host,
            100.0 * self.interactions,
            100.0 * self.height,
            100.0 * self.link
        )
    }
}

/// Measures certificates against the production kernel key.
pub struct Kernel {
    pub(crate) circuit: KernelCircuit,
    vk: MultiStarkVerifyingKey<SC>,
    memory: ProvingMemoryConfig,
    /// The most [`Self::link_hashes`] of a batch.
    pub(crate) link_limit: u64,
    /// Extra levels inside the initial subtree, if any.
    pub(crate) initial_depth: u64,
}

impl Kernel {
    pub fn new() -> Self {
        let params = app_params_with_100_bits_security(24);
        let save_memory = params.log_blowup == 1;
        let circuit = KernelCircuit::new();
        let engine = Engine::new(params);
        let (_, vk) = circuit.keygen(&engine);
        // The CUDA backend's default caching.
        let memory =
            ProvingMemoryConfig::from_protocol_config(engine.config(), false, false, save_memory);
        Self {
            circuit,
            vk,
            memory,
            link_limit: LINK_HASHES,
            initial_depth: 0,
        }
    }

    pub fn programs(&self) -> Result<Programs> {
        Programs::new(&self.circuit, &self.vk)
    }

    pub(crate) fn rule_air(&self, name: &str) -> Option<usize> {
        self.circuit.locate(name).map(|(air, _)| air)
    }

    pub fn vk(&self) -> &MultiStarkVerifyingKey<SC> {
        &self.vk
    }

    /// The device estimate charges every column for its rotation, because the shape does not
    /// say which AIRs read the next row.
    fn device_mib(&self, shape: Shape) -> u64 {
        let counts = ProvingMemoryCounts::new(
            shape.padded_cells as usize,
            0,
            shape.interaction_slots as usize,
            0,
        );
        DEVICE_RESERVE_MIB + (self.memory.estimate(counts).total as u64).div_ceil(1 << 20)
    }

    /// The padded cells that fill the memory budgets.
    pub(crate) fn capacity(&self, budget: Budget) -> u64 {
        let (mut low, mut high) = (0, u64::MAX >> 16);
        while low < high {
            let middle = low + (high - low).div_ceil(2);
            let shape = Shape {
                padded_cells: middle,
                gkr_leaves: 0,
                interaction_slots: middle / CELLS_PER_SLOT,
            };
            if self.device_mib(shape) <= budget.device_mib && shape.host_mib() <= budget.host_mib {
                low = middle;
            } else {
                high = middle - 1;
            }
        }
        low
    }

    /// Rows that fill the memory budgets if a row costs no more than `cells` padded cells.
    pub fn rows(&self, budget: Budget, cells: u64) -> u64 {
        (self.capacity(budget) / cells).max(1)
    }

    /// Host memory for planning the next batch while a worker holds the last one.
    pub(crate) fn lane_mib(&self, budget: Budget, fast: bool) -> u64 {
        let bytes = if fast {
            FAST_PLANNING_CELL_BYTES
        } else {
            PLANNING_CELL_BYTES
        };
        mib(self.capacity(budget), bytes)
    }

    /// The least host budget for planning two partitions at the same time while the consumer holds
    /// no batch. With that much the device limits the batches, so a tighter host budget does not
    /// lower it.
    pub(crate) fn two_lanes_mib(&self, budget: Budget, fast: bool) -> u64 {
        self.lanes_mib(budget, fast, 2)
    }

    pub(crate) fn lanes_mib(&self, budget: Budget, fast: bool, jobs: usize) -> u64 {
        let host_mib = u64::MAX;
        HOST_RESERVE_MIB + jobs as u64 * self.lane_mib(Budget { host_mib, ..budget }, fast)
    }

    /// The exact padded shape of the traces, and what they use of every limit. `published` is
    /// the number of declarations below which the imports are opened.
    pub fn measure(
        &self,
        programs: &Programs,
        certificate: Certificate,
        budget: Budget,
        published: usize,
    ) -> Result<(Shape, Load, KernelInputs)> {
        let counts = (certificate.imports.len(), certificate.exports.len());
        let (dims, measured) = compact::measure(&self.circuit, programs, certificate, &self.vk)?;
        let hashes = self.link_hashes(published, counts.0, counts.1);
        let (shape, load) = self.assess(programs, &dims, &measured, budget, hashes)?;
        Ok((shape, load, measured))
    }

    pub(crate) fn link_hashes(&self, published: usize, imports: usize, exports: usize) -> u64 {
        // A level of an import path is hashed in two halves. An export is hashed as a core,
        // a leaf and two tree nodes.
        let depth = self.initial_depth + 2 + u64::from(usize::BITS - published.leading_zeros());
        8 * exports as u64 + 2 * depth * imports as u64
    }

    pub(crate) fn assess(
        &self,
        programs: &Programs,
        dims: &[(usize, usize, usize)],
        measured: &KernelInputs,
        budget: Budget,
        hashes: u64,
    ) -> Result<(Shape, Load)> {
        let params = &self.vk.inner.params;
        let height_limit = 1usize << (params.l_skip + params.n_stack);
        let height = dims.iter().map(|&(_, height, _)| height).max().unwrap_or(0);
        let shape = Shape::from_dimensions(&self.vk, dims.iter().copied());
        // Expansion scratch is released before proving. Charge the larger peak.
        let bounds = LookupBounds::new(programs, &measured.spans)?;
        let witness_mib = DEVICE_RESERVE_MIB
            + (shape.padded_cells * 4 + measured.scratch_bytes(&bounds)?).div_ceil(1 << 20);
        let device_mib = self.device_mib(shape).max(witness_mib);
        let host_mib = shape.host_mib();
        // The verifier requires each sum to stay strictly below its threshold.
        let interactions = self
            .vk
            .inner
            .trace_height_constraints
            .iter()
            .map(|constraint| {
                let sum: u64 = dims
                    .iter()
                    .map(|&(air, height, _)| {
                        height.max(1 << params.l_skip) as u64
                            * u64::from(constraint.coefficients[air])
                    })
                    .sum();
                (sum + 1) as f64 / f64::from(constraint.threshold)
            })
            .fold(
                (bounds.lookups + 1) as f64 / LookupBounds::LIMIT as f64,
                f64::max,
            );
        let used = |need: u64, budget: u64, reserve: u64| {
            (need - reserve) as f64 / (budget - reserve) as f64
        };
        let load = Load {
            device_mib,
            host_mib,
            device: used(device_mib, budget.device_mib, DEVICE_RESERVE_MIB),
            host: used(host_mib, budget.host_mib, HOST_RESERVE_MIB),
            interactions,
            height: height as f64 / height_limit as f64,
            link: hashes as f64 / self.link_limit as f64,
        };
        Ok((shape, load))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Padded cells and peak resident bytes of recorded worker runs, one large batch at a time.
    const SERIAL: [(u64, u64); 3] = [
        (1_258_291_382, 14_012_828 << 10),
        (1_282_697_364, 14_218_568 << 10),
        (1_486_117_392, 14_351_780 << 10),
    ];

    fn shape(padded_cells: u64) -> Shape {
        Shape {
            padded_cells,
            gkr_leaves: 0,
            interaction_slots: 0,
        }
    }

    #[test]
    fn the_host_reservation_covers_recorded_peaks() {
        for (cells, peak) in SERIAL {
            // A second copy of the traces for differential checks.
            let checked = (peak + 4 * cells) >> 20;
            assert!(shape(cells).host_mib() > checked + checked / 10);
        }
        // Two preparations that overlap.
        let pair = shape(722_211_322).host_mib() + shape(708_222_094).host_mib();
        assert!(pair > 2 * (12_328_712 >> 10));
    }

    #[test]
    fn planning_is_reserved_apart_from_the_budget() {
        let kernel = Kernel::new();
        let budget = |device_mib, host_mib| Budget {
            device_mib,
            host_mib,
        };
        // The recorded stream, whose peak includes planning.
        let large = budget(29_696, 46_080);
        let planning = kernel.lane_mib(large, false);
        assert!(shape(1_305_686_030).host_mib() + planning > (20_690_556 >> 10) * 3 / 2);
        // The device limit binds, so more host memory changes nothing.
        assert_eq!(planning, kernel.lane_mib(budget(29_696, 92_160), false));
        assert!(planning > kernel.lane_mib(budget(29_696, 16_384), false));
        // The least host budget for two lanes is the same whatever the host budget was.
        let two = kernel.two_lanes_mib(large, false);
        assert_eq!(two, kernel.two_lanes_mib(budget(29_696, 16_384), false));
        assert_eq!(kernel.lane_mib(budget(29_696, two), false), planning);
        let wide = budget(86_016, 109_568);
        assert!(kernel.lane_mib(wide, true) > 38_453 * 3 / 2);
        assert!(kernel.lane_mib(wide, true) < kernel.lane_mib(wide, false));
        let pair = budget(61_440, 109_568);
        assert!(kernel.two_lanes_mib(pair, true) <= pair.host_mib);
        assert!(kernel.two_lanes_mib(pair, true) < kernel.two_lanes_mib(pair, false));
        // The prediction stays within both budgets.
        let cells = kernel.capacity(large);
        assert!(shape(cells).host_mib() <= large.host_mib);
        assert!(cells > SERIAL[2].0);
    }
}
