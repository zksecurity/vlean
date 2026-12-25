use super::*;
use eyre::{eyre, WrapErr};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fs::File,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    time::Instant,
};
use vlean_import::Import;
use vlean_record::{members, Recorder};
use vlean_trace::env::Declaration;

mod batches;
pub(crate) use batches::{streaming_planner_floor, typical_recording_mib};
mod cut_jobs;
mod fork_workers;
mod lower;
mod packing;

#[derive(Debug)]
pub(crate) struct BudgetLimit(pub(crate) String);
impl std::fmt::Display for BudgetLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for BudgetLimit {}

/// A K trace the proof system cannot take at any memory budget (`Budget::INTERACTION_BOUND`).
#[derive(Debug)]
pub(crate) struct ProofLimit(pub(crate) String);
impl std::fmt::Display for ProofLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for ProofLimit {}

#[derive(Debug)]
struct UncoveredDeclaration(String);

impl std::fmt::Display for UncoveredDeclaration {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for UncoveredDeclaration {}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Budget {
    pub rows: u64,
    pub memory_mib: u64,
    /// Device budget for offline K proofs. The host only prepares traces in this mode.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cuda_mib: Option<u64>,
}
impl Budget {
    #[cfg(test)]
    pub(crate) fn mib(self, rows: u64, expressions: u64) -> u64 {
        Work::new(rows, expressions).mib()
    }
    /// Working-set reserve for K, including its padded traces and prover scratch.
    pub(crate) fn padded_mib(cells: u64) -> u64 {
        1700u64.saturating_add(cells.saturating_mul(112).div_ceil(1 << 20))
    }
    /// Keep the release prover's conservative LogUp GKR allowance of 156 bytes per
    /// leaf for fractions, layers and folds, plus a GiB for traces and the process.
    /// The local prover consumes its input and can release layers earlier.
    /// Nested public groups carry every member's interactions in each row
    /// and can reach large leaf counts with few rows and cells.
    pub(crate) fn gkr_mib(leaves: u64) -> u64 {
        if leaves == 0 {
            0
        } else {
            1024u64.saturating_add(leaves.saturating_mul(156).div_ceil(1 << 20))
        }
    }
    /// The LogUp interaction bound of the production parameters: `max_interaction_count`, the
    /// order of BabyBear (`openvm-stark-sdk` `config/log_up_params.rs:24`). Keygen makes it the
    /// verifying key's trace-height constraint: the sum over AIRs of the interaction count times
    /// the height raised to `2^l_skip` must stay below it (`stark-backend` `keygen/mod.rs:174-177`).
    /// The verifier rejects a proof at or above it (`verifier/mod.rs:111-122`,
    /// `TraceHeightsTooLarge`); the prover does not check, so such a K would spend its whole
    /// proving memory and then fail verification.
    pub(crate) const INTERACTION_BOUND: u64 = 2_013_265_921;
    /// The interaction slots of `shape`, or for a shape recorded before they were measured a
    /// lower bound from its GKR leaves (`leaves = (slots + 1).next_power_of_two()`).
    pub(crate) fn interaction_slots(shape: crate::cut::KernelShape) -> u64 {
        if shape.interaction_slots != 0 {
            shape.interaction_slots
        } else {
            shape.gkr_leaves / 2
        }
    }
    /// The estimated K memory of a measured shape: its padded cells' reserve or its GKR floor.
    pub(crate) fn shape_mib(shape: crate::cut::KernelShape) -> u64 {
        Self::padded_mib(shape.padded_cells).max(Self::gkr_mib(shape.gkr_leaves))
    }
    /// Initial host estimate for a serial batch with device proving. The
    /// 196M-cell Init job used 3.7 GiB of RSS. Reserve 28 bytes per cell
    /// plus 2 GiB for certificate decoding, maps, keys and runtime overhead.
    fn trace_mib(cells: u64) -> u64 {
        2048u64.saturating_add(cells.saturating_mul(28).div_ceil(1 << 20))
    }

    pub(crate) fn batch_mib(self, cells: u64) -> u64 {
        if self.cuda_mib.is_some() {
            Self::trace_mib(cells)
        } else {
            Self::padded_mib(cells)
        }
    }

    /// Use the pinned CUDA backend's default cache and zerocheck settings.
    /// The plan lacks per-AIR rotation and scratch counts. Charge every
    /// column for rotations and use the backend's full temporary allowance.
    fn device_mib(shape: crate::cut::KernelShape) -> u64 {
        use openvm_stark_backend::{
            memory_metering::{ProvingMemoryConfig, ProvingMemoryCounts},
            StarkEngine,
        };
        use openvm_stark_sdk::config::app_params_with_100_bits_security;
        static MODEL: std::sync::OnceLock<ProvingMemoryConfig> = std::sync::OnceLock::new();
        let model = MODEL.get_or_init(|| {
            let params = app_params_with_100_bits_security(24);
            let save = params.log_blowup == 1;
            let engine = vlean_circuit::Engine::new(params);
            ProvingMemoryConfig::from_protocol_config(engine.config(), false, false, save)
        });
        let counts = ProvingMemoryCounts::new(
            shape.padded_cells as usize,
            0,
            Self::interaction_slots(shape) as usize,
            0,
        );
        // Includes a reserve for the resident key, driver and pool fragmentation.
        2048 + (model.estimate(counts).total as u64).div_ceil(1 << 20)
    }

    /// Check a measured K shape: first the interaction bound, which no budget lifts
    /// (`ProofLimit`), then its estimated memory, padded cells and GKR floor (`BudgetLimit`).
    pub(crate) fn check_shape(self, shape: crate::cut::KernelShape) -> Result<()> {
        let slots = Self::interaction_slots(shape);
        if slots >= Self::INTERACTION_BOUND {
            return Err(ProofLimit(format!(
                "K trace has {slots} LogUp interaction slots, at or above the proof system's bound \
                 of {}: it cannot be proved as one K at any --memory-mib",
                Self::INTERACTION_BOUND
            ))
            .into());
        }
        if let Some(device) = self.cuda_mib {
            let host = Self::trace_mib(shape.padded_cells);
            if host > self.memory_mib {
                return Err(BudgetLimit(format!(
                    "K trace needs an estimated {host} MiB of host RAM within a {} MiB budget",
                    self.memory_mib
                ))
                .into());
            }
            let estimate = Self::device_mib(shape);
            if estimate > device {
                return Err(BudgetLimit(format!("K proving needs an estimated {estimate} MiB of device memory within a {device} MiB CUDA budget")).into());
            }
            return Ok(());
        }
        let reserve = Self::shape_mib(shape);
        if reserve > self.memory_mib {
            return Err(BudgetLimit(format!(
                "K trace has {} padded cells and {} GKR leaves and needs an estimated {reserve} MiB \
                 within a {} MiB budget",
                shape.padded_cells, shape.gkr_leaves, self.memory_mib
            ))
            .into());
        }
        Ok(())
    }
    pub(crate) fn check_padded(self, cells: u64) -> Result<()> {
        let reserve = Self::padded_mib(cells);
        if reserve > self.memory_mib {
            return Err(BudgetLimit(format!("K trace has {cells} padded cells and needs an estimated {reserve} MiB within a {} MiB budget", self.memory_mib)).into());
        }
        Ok(())
    }

    pub fn validate(self) -> Result<()> {
        ensure!(
            self.rows > 0 && self.memory_mib > 0,
            "invalid proving budget"
        );
        if let Some(device) = self.cuda_mib {
            ensure!(
                device > 2048 && self.memory_mib > 2048,
                "offline CUDA proving requires more than 2048 MiB each of host and device memory"
            );
        }
        let minimum = Work::default().mib();
        ensure!(
            self.memory_mib >= minimum,
            "minimum K memory budget is {minimum} MiB (1700 MiB plus a planning reserve of 1,000,000 cells at 112 bytes each); split pieces use their measured padded cell counts"
        );
        let meminfo = std::fs::read_to_string("/proc/meminfo")?;
        let total_kib = meminfo
            .lines()
            .find_map(|line| line.strip_prefix("MemTotal:"))
            .and_then(|value| value.trim().strip_suffix(" kB"))
            .ok_or_else(|| eyre!("missing host MemTotal"))?
            .parse::<u64>()?;
        ensure!(
            self.memory_mib <= total_kib / 1024,
            "budget {} MiB exceeds machine memory {} MiB",
            self.memory_mib,
            total_kib / 1024
        );
        Ok(())
    }
    /// Cap the live recorder even when the requested rows exceed the memory fit.
    pub(crate) fn recording_limit(self) -> u64 {
        let mut low = 0;
        let mut high = self.rows.min(1 << 24);
        while low < high {
            let mid = low + (high - low).div_ceil(2);
            if Work::new(mid, 0).fits(self) {
                low = mid;
            } else {
                high = mid - 1;
            }
        }
        low
    }

    pub(crate) fn batch_recording_limit(self, units: usize) -> u64 {
        let limit = self.recording_limit();
        if units == 1 {
            limit.max(1 << 20)
        } else {
            limit
        }
    }
}

#[derive(Clone, Copy, Default, Serialize, Deserialize)]
struct Work {
    rows: u64,
    expressions: u64,
}

impl Work {
    fn new(rows: u64, expressions: u64) -> Self {
        Self { rows, expressions }
    }

    fn plus(self, other: Self) -> Self {
        Self::new(
            self.rows.saturating_add(other.rows),
            self.expressions.saturating_add(other.expressions),
        )
    }

    fn cells(self) -> u64 {
        // Calibrated against the mixed Init traces in DESIGN.md section 10.15.
        1_000_000u64
            .saturating_add(self.rows.saturating_mul(160))
            .saturating_add(self.expressions.saturating_mul(256))
    }

    fn mib(self) -> u64 {
        Budget::padded_mib(self.cells())
    }

    fn fits(self, budget: Budget) -> bool {
        self.rows <= budget.rows
            && match budget.cuda_mib {
                Some(device) => Budget::trace_mib(self.cells()) <= budget.memory_mib.min(device),
                None => self.mib() <= budget.memory_mib,
            }
    }
}

#[derive(Clone, Copy, PartialEq)]
pub enum Mode {
    Strict,
    Assume,
}
#[derive(Deserialize)]
pub struct Record {
    pub index: Option<usize>,
    pub name: String,
    pub members: Vec<String>,
    pub class: String,
    pub rule_rows: Option<u64>,
    #[serde(default)]
    pub store_rows: Option<StoreRows>,
}

#[derive(Deserialize)]
pub struct StoreRows {
    pub expressions: u64,
}
/// Indexed scan records distinguish hierarchical names with the same display spelling.
/// Handwritten unindexed measurements apply to a uniquely named admission unit.
#[derive(Default)]
pub struct Coverage {
    units: HashMap<String, HashMap<Option<usize>, Record>>,
}
impl Coverage {
    /// Incorporate one scan observation. A capped retry preserves an existing success.
    pub fn insert(&mut self, record: Record) {
        let records = self.units.entry(record.name.clone()).or_default();
        if record.class == "resource-limit"
            && records.get(&record.index).is_some_and(|r| r.class == "ok")
        {
            return;
        }
        records.insert(record.index, record);
    }
    fn get(&self, name: &str, index: usize, unique: bool) -> Option<&Record> {
        let records = self.units.get(name)?;
        records
            .get(&Some(index))
            .or_else(|| unique.then(|| records.get(&None)).flatten())
    }
    pub fn fail(&mut self, name: &str) -> Result<()> {
        let records = self.units.get_mut(name).ok_or_eyre("unknown failed unit")?;
        for r in records.values_mut() {
            r.class = "failed proving job".into();
        }
        Ok(())
    }
}
pub fn records(paths: &[PathBuf]) -> Result<Coverage> {
    let mut out = Coverage::default();
    for p in paths {
        for l in BufReader::new(File::open(p)?).lines() {
            out.insert(serde_json::from_str(&l?)?);
        }
    }
    Ok(out)
}
struct Unit {
    index: usize,
    entries: Vec<Entry>,
    cores: Vec<Words>,
    deps: Vec<Words>,
    work: Work,
    reason: Option<String>,
}
const PLANNER_STACK: usize = 128 << 20;

fn on_planner_stack<T: Send>(run: impl FnOnce() -> Result<T> + Send) -> Result<T> {
    try_on_planner_stack(run)
        .unwrap_or_else(|error| panic!("cannot start planner stack thread: {error}"))
}

fn try_on_planner_stack<T: Send>(run: impl FnOnce() -> T + Send) -> io::Result<T> {
    std::thread::scope(|scope| {
        Ok(std::thread::Builder::new()
            .stack_size(PLANNER_STACK)
            .spawn_scoped(scope, run)?
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    })
}

pub(crate) struct Source {
    present: HashSet<Words>,
    cores: Vec<Words>,
    meta: Import,
    recorder: Recorder,
    registry: Option<vlean_record::Registry>,
    costs: Option<crate::cut::KernelCosts>,
}
impl Source {
    #[cfg(test)]
    pub(crate) fn unit_count(&self) -> usize {
        self.recorder.declarations().len()
    }
    pub fn new(path: &Path) -> Result<Self> {
        let (recorder, metadata) = Recorder::load(File::open(path)?)?;
        Ok(Self {
            present: HashSet::new(),
            cores: metadata.cores,
            meta: metadata.import,
            recorder,
            registry: None,
            costs: None,
        })
    }
    /// Reopen the pinned graph only when a planned certificate needs repair.
    pub(crate) fn restore_registry(&mut self, run: &Path) -> Result<()> {
        if self.registry.is_none() {
            if let Some((path, checksum)) = crate::workflow::recorded_graph(run)? {
                self.registry = Some(packing::open(&path, Some(checksum), self)?);
            }
        }
        Ok(())
    }

    // A small rule/store count can still generate a large structural trace.
    fn costs(&mut self) -> &crate::cut::KernelCosts {
        self.costs.get_or_insert_with(crate::cut::KernelCosts::new)
    }

    /// K permits a subset of its admissions as exports. A planned unit
    /// always publishes all its public members, including auxiliary recursors.
    pub fn check_exports(
        &self,
        indices: &[usize],
        actual: impl IntoIterator<Item = Words>,
    ) -> Result<()> {
        let mut actual = actual.into_iter();
        for &index in indices {
            let d = self
                .recorder
                .declarations()
                .get(index)
                .ok_or_eyre("unit index outside export")?;
            for member in members(d) {
                let &id = self
                    .meta
                    .by_name
                    .get(&member.name)
                    .ok_or_eyre("unaddressed public member")?;
                if self.present.contains(&self.cores[id as usize]) {
                    continue;
                }
                ensure!(
                    actual.next() == Some(self.cores[id as usize]),
                    "export differs from whole admission units"
                );
            }
        }
        ensure!(actual.next().is_none(), "unexpected extra export");
        Ok(())
    }
    #[cfg(test)]
    pub fn check_planned_exports(&self, plan: &Plan, i: usize) -> Result<()> {
        let batch = plan.batches.get(i).ok_or_eyre("missing batch")?;
        let entries = plan
            .manifest
            .batches
            .get(plan.logical_index(i))
            .ok_or_eyre("missing manifest batch")?;
        let exports = entries
            .iter()
            .map(|e| Ok(h::to_u32s(&e.core()?)))
            .collect::<Result<Vec<_>>>()?;
        self.check_exports(&batch.indices, exports)
    }
    pub(crate) fn set_initial(&mut self, cores: impl IntoIterator<Item = Words>) {
        self.present = cores.into_iter().collect();
    }
    #[cfg(test)]
    pub fn emit(&mut self, indices: &[usize], max_rows: u64) -> Result<vlean_cert::Certificate> {
        // Keep the recorder entry frame identical across planner callers.
        // Emission is serial: it must not borrow the caller's Rayon pool
        // while the caller is joining this thread.
        self.emit_recording(indices, Some(max_rows), None)
    }

    pub(crate) fn emit_recording(
        &mut self,
        indices: &[usize],
        max_rows: Option<u64>,
        progress: Option<&std::sync::atomic::AtomicUsize>,
    ) -> Result<vlean_cert::Certificate> {
        self.emit_recording_with_usage(indices, max_rows, progress, &mut None)
    }

    fn emit_recording_with_usage(
        &mut self,
        indices: &[usize],
        max_rows: Option<u64>,
        progress: Option<&std::sync::atomic::AtomicUsize>,
        unit_usage: &mut Option<(usize, u64)>,
    ) -> Result<vlean_cert::Certificate> {
        let max_rows = max_rows.map(usize::try_from).transpose()?;
        on_planner_stack(|| self.emit_on_stack(indices, max_rows, progress, unit_usage))
    }

    fn native_refusal(&mut self, index: usize) -> Result<Option<String>> {
        on_planner_stack(|| {
            if let Err(error) = self.recorder.native(index, false) {
                let class = if self.recorder.native(index, true).is_ok() {
                    "uncovered: theorem-unfolding"
                } else {
                    "kernel-reject: native-rejection"
                };
                return Ok(Some(format!("{class}: {error}")));
            }
            Ok(None)
        })
    }

    #[inline(never)]
    fn emit_on_stack(
        &mut self,
        indices: &[usize],
        max_rows: Option<usize>,
        progress: Option<&std::sync::atomic::AtomicUsize>,
        unit_usage: &mut Option<(usize, u64)>,
    ) -> Result<vlean_cert::Certificate> {
        let mut cert = if let Some(registry) = &mut self.registry {
            lower::assemble(registry, indices, max_rows, progress)?
        } else {
            let result = self.recorder.try_plan(indices, max_rows, progress);
            result.map_err(|failure| {
                *unit_usage = failure
                    .unit_usage
                    .map(|(position, rows)| (indices[position], rows as u64));
                if failure.row_limit_hit {
                    BudgetLimit(format!(
                        "recording exceeds {} rule rows",
                        max_rows.expect("bounded recording")
                    ))
                    .into()
                } else {
                    eyre!(failure.error)
                }
            })?
        };
        if !self.present.is_empty() {
            let public = indices
                .iter()
                .flat_map(|&i| members(&self.recorder.declarations()[i]))
                .map(|c| self.cores[self.meta.by_name[&c.name] as usize])
                .collect::<Vec<_>>();
            ensure!(
                cert.boundary.is_none() && cert.exports.len() == public.len(),
                "unexpected admission boundary"
            );
            cert.exports = cert
                .exports
                .into_iter()
                .zip(public)
                .filter_map(|(slot, core)| (!self.present.contains(&core)).then_some(slot))
                .collect();
        }
        Ok(cert)
    }
}

fn unresolved_cycles(meta: &Import) -> HashMap<u32, u32> {
    // The importer records the first unresolved edge for each skipped unit.
    // Follow those edges, including references to individual block members.
    let mut edges = HashMap::new();
    let unresolved: HashMap<_, _> = meta.skipped.unresolved.iter().copied().collect();
    for (members, _) in &meta.skipped.units {
        if let Some(&dep) = unresolved.get(&members[0]).filter(|&&dep| dep != 0) {
            edges.extend(members.iter().map(|&member| (member, dep)));
        }
    }
    let mut visited = HashSet::new();
    let mut cycles = HashMap::new();
    for &(_, start) in &meta.skipped.unresolved {
        let mut path = Vec::new();
        let mut at = start;
        while let Some(&next) = edges.get(&at) {
            if !visited.insert(at) {
                if let Some(i) = path.iter().position(|&member| member == at) {
                    cycles.extend(path[i..].iter().map(|&member| (member, at)));
                }
                break;
            }
            path.push(at);
            at = next;
        }
    }
    cycles
}

fn importer_entry(meta: &Import, i: usize) -> Entry {
    let d = &meta.decls[i];
    let mut axioms = meta.axiom_sets[d.axioms as usize]
        .iter()
        .map(|&j| h::to_u32s(&meta.decls[j as usize].address))
        .collect::<Vec<_>>();
    axioms.sort_unstable();
    Entry {
        name: meta.name_string(d.name),
        address: h::to_u32s(&d.address),
        info: h::to_u32s(&d.info),
        axioms,
    }
}

fn units(src: &Source, records: &Coverage) -> Result<Vec<Unit>> {
    let names = |d: &Declaration| src.meta.name_string(members(d)[0].name);
    let mut counts = HashMap::new();
    for d in src.recorder.declarations() {
        *counts.entry(names(d)).or_insert(0usize) += 1;
    }
    src.recorder
        .declarations()
        .iter()
        .enumerate()
        .map(|(index, declaration)| {
            let ids: Vec<_> = members(declaration)
                .iter()
                .map(|c| src.meta.by_name[&c.name] as usize)
                .collect();
            let entries: Vec<_> = ids.iter().map(|&i| importer_entry(&src.meta, i)).collect();
            let cores: Vec<_> = ids.iter().map(|&i| src.cores[i]).collect();
            let deps: BTreeSet<_> = ids
                .iter()
                .flat_map(|&i| &src.meta.decls[i].deps)
                .map(|&i| src.cores[i as usize])
                .filter(|core| !cores.contains(core))
                .collect();
            let decl = &src.meta.decls[ids[0]];
            let size = decl
                .block
                .map_or(decl.size, |b| src.meta.blocks[b as usize].size);
            let name = &entries[0].name;
            let reason = if records.units.is_empty() {
                None
            } else {
                let rec = records
                    .get(name, index, counts.get(name) == Some(&1))
                    .ok_or_else(|| eyre!("missing measurement for unit {index} {name:?}"))?;
                ensure!(
                    rec.members.iter().eq(entries.iter().map(|x| &x.name)),
                    "measurement members differ for unit {index} {name:?}"
                );
                if rec.class == "ok" {
                    ensure!(
                        rec.rule_rows.is_some_and(|rows| rows > 0),
                        "missing row count for unit {index} {name:?}"
                    );
                    ensure!(
                        rec.store_rows.is_some(),
                        "missing store row count for unit {index} {name:?}"
                    );
                    None
                } else {
                    Some(rec.class.clone())
                }
            };
            let rows = size.saturating_mul(34).max(1);
            Ok(Unit {
                index,
                entries,
                cores,
                deps: deps.into_iter().collect(),
                work: Work::new(rows, rows.div_ceil(2)),
                reason,
            })
        })
        .collect()
}

pub(crate) fn core(c: &vlean_refcheck::Core) -> Words {
    h::to_u32s(&h::core(
        &h::from_u32s(c.address),
        &h::from_u32s(c.info),
        &h::from_u32s(c.axioms),
    ))
}

type MeasuredBoundary = (Vec<Words>, Work);

pub fn plan(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
) -> Result<Plan> {
    plan_selected(input, records, budget, mode, base, &Selection::default())
}

#[derive(Default)]
pub struct Selection {
    /// Maximum padded height of either optional Rearrange table.
    pub prune_rows: Option<usize>,
    pub isolated: HashSet<usize>,
    pub failed: HashMap<usize, String>,
    pub record_rows: Option<u64>,
    pub names: HashSet<String>,
    pub first: Option<usize>,
    /// A graph recorded from the same export. Use the nodes for grouping
    /// and for certificate assembly, then replay against the requested cores.
    pub registry: Option<PathBuf>,
    /// The expected checksum of the registry, if it was chosen earlier.
    pub registry_checksum: Option<[u8; 32]>,
    /// Groups to propose in place of the packed ones, in any order.
    #[cfg(test)]
    pub(crate) proposal: Option<Vec<Vec<usize>>>,
}

pub fn plan_selected(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
) -> Result<Plan> {
    Ok(plan_selected_timed(input, records, budget, mode, base, selection)?.0)
}

pub use batches::PlanTimings;

pub fn plan_selected_timed(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
) -> Result<(Plan, PlanTimings)> {
    let (plan, timings, _) =
        batches::plan(input, records, budget, mode, base, selection, None, None)?;
    Ok((plan, timings))
}

/// Plan and publish artifacts under the run directory's exclusive lock.
///
/// # Safety
///
/// With a worker limit, the caller must own the process and keep it
/// single-threaded until the workers have forked.
#[allow(clippy::too_many_arguments)]
pub unsafe fn plan_selected_in(
    input: &Path,
    run: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    workers: Option<WorkerLimit>,
) -> Result<(Plan, PlanTimings)> {
    let _lock = pipeline::lock_run(run)?;
    unsafe { plan_selected_locked(input, run, records, budget, mode, base, selection, workers) }
}

// The caller holds the run lock and satisfies the fork preconditions of plan_selected_in.
#[allow(clippy::too_many_arguments)]
pub(crate) unsafe fn plan_selected_locked(
    input: &Path,
    run: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    workers: Option<WorkerLimit>,
) -> Result<(Plan, PlanTimings)> {
    let candidates = pipeline::Candidates::new(run)?;
    candidates.note_failure(candidates.begin_recording());
    let (plan, mut timings, writer) = batches::plan(
        input,
        records,
        budget,
        mode,
        base,
        selection,
        workers,
        Some((run, &candidates)),
    )?;
    if mode == Mode::Strict && !plan.assumed.is_empty() {
        candidates.report_failure();
        eyre::bail!("strict plan introduced assumptions");
    }
    let start = Instant::now();
    let saved = pipeline::save_with_batches(run, &plan, writer.clone());
    let saved = if let Some(error) = saved
        .as_ref()
        .err()
        // Streaming readers may still own job descriptors or certificate
        // temporaries. Only the supervisor can prune after it drains them.
        .filter(|error| {
            std::env::var_os("VLEAN_STREAM_PLAN").is_none() && pipeline::storage_exhausted(error)
        }) {
        eprintln!("plan publication ran out of storage: {error:#}");
        let cleared = candidates.discard_unpublished(run, writer.as_ref());
        pipeline::save_with_batches(run, &plan, writer).wrap_err_with(|| match cleared {
            Ok(()) => "retry plan publication after storage exhaustion".into(),
            Err(error) => format!(
                "retry plan publication after failing to prune unpublished certificates: {error:#}"
            ),
        })
    } else {
        saved
    };
    candidates.report_failure();
    let stored = saved?;
    if let Err(error) = candidates.prune_recordings() {
        eprintln!("cannot prune obsolete recording checkpoints: {error:#}");
    }
    if std::env::var_os("VLEAN_STREAM_PLAN").is_none() {
        match pipeline::prune_certificates(&stored, run) {
            Ok(certificates) => timings.certificates = Some(certificates),
            Err(error) => eprintln!("cannot prune unreferenced certificates: {error:#}"),
        }
    }
    timings.output_write = start.elapsed();
    Ok((plan, timings))
}

#[derive(Clone, Copy)]
pub struct WorkerLimit {
    pub requested: usize,
}

impl WorkerLimit {
    /// Read the scoped planning worker's requested parallelism.
    pub fn from_env() -> Result<Self> {
        let requested = match std::env::var("VLEAN_PLAN_WORKERS") {
            Ok(value) => value
                .parse::<std::num::NonZeroUsize>()
                .map_err(|_| eyre!("VLEAN_PLAN_WORKERS must be a positive integer"))?
                .get(),
            Err(std::env::VarError::NotPresent) => {
                std::thread::available_parallelism().map_or(1, |count| count.get())
            }
            Err(_) => return Err(eyre!("VLEAN_PLAN_WORKERS must be a positive integer")),
        };
        Ok(Self { requested })
    }

    /// The fork supervisor itself needs room for stack frames outside recording.
    pub fn supervisor_stack_is_usable(self) -> bool {
        let mut limit = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        let usable = (unsafe { libc::getrlimit(libc::RLIMIT_STACK, &mut limit) }) == 0
            && limit.rlim_cur >= 1 << 20;
        if !usable {
            self.report(1, "insufficient main-thread stack for the fork supervisor");
        }
        usable
    }

    fn bounded_count(self, jobs: usize, reserve: Option<u64>, job_reason: &str) -> (usize, String) {
        let cores = std::thread::available_parallelism().map_or(1, usize::from);
        let count = jobs.min(self.requested).min(cores);
        if count <= 1 {
            return (count, job_reason.into());
        }
        let Some(reserve) = reserve else {
            return (0, "cannot measure private export memory".into());
        };
        match fork_workers::memory_headroom_mib() {
            Ok(headroom) => {
                let slots = (headroom / reserve) as usize;
                if slots < count {
                    (
                        slots,
                        format!("available memory ({reserve} MiB per worker)"),
                    )
                } else {
                    (count, job_reason.into())
                }
            }
            Err(error) => (0, format!("cannot read memory headroom: {error}")),
        }
    }

    pub fn report(self, used: usize, reason: &str) {
        self.report_for("selection", used, reason);
    }

    pub(crate) fn report_for(self, phase: &str, used: usize, reason: &str) {
        let _ = writeln!(
            io::stderr().lock(),
            "{phase} workers requested {}, using {used}: {reason}",
            self.requested
        );
    }
}

pub fn estimate_plan(plan: &Plan) -> Result<serde_json::Value> {
    let mut stats = plan.statistics()?;
    // Sequential eight-thread Init worker measurements.
    let rows = plan.batches.iter().map(|b| b.rows as f64).sum::<f64>();
    let planning = 16.8 + 0.000055 * rows;
    let certificates = 15.7 * plan.batches.len() as f64 + 0.000017 * rows;
    let mut kernels = 0.0;
    let mut links = 0.0;
    for b in &plan.batches {
        let variable_mib = b.estimate_mib.saturating_sub(Budget::padded_mib(0));
        // One 2^24-cell common stack column at the 112-byte working-set rate.
        let columns = variable_mib.div_ceil(1792);
        let path_rows: usize = b.imports.iter().map(|o| o.path.len() + 1).sum();
        kernels += 34.5 + 0.0030 * variable_mib as f64;
        links += 30.0 + 1.15 * columns.saturating_sub(1) as f64 + 0.00014 * path_rows as f64;
    }
    let mut joins = 0.0;
    for n in plan.nodes.iter().filter(|n| n.batch.is_none()) {
        joins += match (n.layer, n.children.len()) {
            (1, 1) => 33.4,
            (1, _) => 49.4,
            (_, 1) => 18.6,
            _ if plan.nodes[n.children[0]].layer == 1 => 29.2,
            _ => 29.3,
        };
    }
    let final_check = if plan.batches.is_empty() { 0.0 } else { 10.1 };
    let jobs = 2 * plan.batches.len() + plan.nodes.len();
    let launch = 0.12 * jobs as f64;
    let proving = kernels + links + joins;
    let pipeline = certificates + proving + final_check + launch;
    stats["total_proving_seconds"] = serde_json::json!(proving);
    stats["total_pipeline_seconds"] = serde_json::json!(pipeline);
    stats["total_wall_seconds"] = serde_json::json!(planning + pipeline);
    stats["timing_model_threads"] = serde_json::json!(8);
    stats["stage_seconds"] = serde_json::json!({
        "planning": planning, "certificate": certificates, "kernel": kernels,
        "link": links, "join": joins, "final": final_check, "worker_launch": launch
    });
    Ok(serde_json::json!({"estimates":stats}))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn offline_fit_checks_host_device_and_interactions_independently() {
        let budget = Budget { rows: 1<<24, memory_mib: 28_672, cuda_mib: Some(29_696) };
        let shape = crate::cut::KernelShape { padded_cells:384_340_000, interaction_slots:89_200_000, gkr_leaves:1<<27 };
        assert!(budget.check_shape(shape).is_ok());
        assert!(Budget{cuda_mib:None, ..budget}.check_shape(shape).is_err());
        assert!(Budget{cuda_mib:Some(4096), ..budget}.check_shape(shape).is_err());
        assert!(Budget{memory_mib:4096, ..budget}.check_shape(shape).is_err());
        let oversized = crate::cut::KernelShape{interaction_slots: Budget::INTERACTION_BOUND, ..shape};
        assert!(budget.check_shape(oversized).unwrap_err().is::<ProofLimit>());
    }

    #[test]
    fn memory_budget_covers_observed_padding_residual() {
        let budget = Budget {
            cuda_mib: None,
            rows: 700_826,
            memory_mib: 10_240,
        };
        assert!(budget.mib(437_979, 218_990) >= 8357);
        assert!(!Work::new(700_826, 0).fits(budget));
        assert!(Work::new(250_000, 126_029).fits(budget));
        assert!(!Work::new(250_000, 400_000).fits(budget));
        assert!(Budget {
            memory_mib: u64::MAX,
            ..budget
        }
        .validate()
        .is_err());
    }

    #[test]
    fn coverage_distinguishes_unit_positions_with_the_same_display_name() -> Result<()> {
        let mut coverage = Coverage::default();
        for (index, rows) in [(Some(1), 3), (Some(7), 9), (None, 6)] {
            coverage.insert(Record {
                index,
                name: "A.B".into(),
                members: vec!["A.B".into()],
                class: "ok".into(),
                rule_rows: Some(rows),
                store_rows: Some(StoreRows { expressions: rows }),
            });
        }
        assert_eq!(coverage.get("A.B", 1, false).unwrap().rule_rows, Some(3));
        assert_eq!(coverage.get("A.B", 7, false).unwrap().rule_rows, Some(9));
        assert!(coverage.get("A.B", 2, false).is_none());
        assert_eq!(coverage.get("A.B", 2, true).unwrap().rule_rows, Some(6));
        Ok(())
    }
    #[test]
    fn a_nested_block_over_budget_is_excluded_with_its_refusal() -> Result<()> {
        let src =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
        // Below every runner's memory: `Budget::validate` refuses a budget above the host's.
        let budget = Budget {
            cuda_mib: None,
            rows: 100,
            memory_mib: 2048,
        };
        let selection = Selection {
            names: HashSet::from(["Rose".into()]),
            ..Default::default()
        };
        let plan = plan_selected(
            &src,
            &Coverage::default(),
            budget,
            Mode::Assume,
            None,
            &selection,
        )?;
        let rose = plan
            .inventory
            .excluded
            .iter()
            .find(|e| e.unit == "Rose")
            .expect("Rose is refused");
        assert!(
            rose.reason.starts_with("Rose cannot be cut: it needs ")
                && rose.reason.contains(" rule rows and an estimated ")
                && rose.reason.contains(" MiB of K memory ")
                && rose
                    .reason
                    .contains("within a budget of 100 rows / 2048 MiB; plan with --rows ")
                && rose.reason.contains(" --memory-mib "),
            "{}",
            rose.reason
        );
        Ok(())
    }
    #[test]
    fn selection_uses_only_required_premises() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let src = dir.join("../../tests/lean/PhaseA.ndjson");
        let records = records(&[dir.join("tests/data/phase-a.ndjson")])?;
        let budget = Budget {
            cuda_mib: None,
            rows: 80,
            memory_mib: 2048,
        };
        let selection = Selection {
            first: Some(1),
            ..Default::default()
        };
        let first = plan_selected(&src, &records, budget, Mode::Strict, None, &selection)?;
        assert_eq!(first.batches[0].indices, [0]);
        assert_eq!(first.batches.len(), 1);
        let selection = Selection {
            names: HashSet::from(["useAxiom".into()]),
            ..Default::default()
        };
        let selected = plan_selected(&src, &records, budget, Mode::Assume, None, &selection)?;
        let imports: HashSet<_> = selected.batches[0].imports.iter().map(|i| i.core).collect();
        let before = &selected.manifest.subtrees[0].tree;
        let assumed: HashSet<_> = before
            .iter()
            .filter_map(|t| {
                if let Token::Entry(e) = t {
                    Some(h::to_u32s(&e.core().unwrap()))
                } else {
                    None
                }
            })
            .collect();
        assert_eq!(assumed, imports);
        assert_eq!(selected.assumed.len(), imports.len());
        assert!(!selected.excluded.is_empty());
        let stats = estimate_plan(&selected)?;
        assert_eq!(stats["estimates"]["covered"], 1);
        Ok(())
    }
    #[test]
    fn invalid_measurements_abort_selection() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let src = dir.join("../../tests/lean/PhaseA.ndjson");
        let budget = Budget {
            cuda_mib: None,
            rows: 80,
            memory_mib: 2048,
        };
        for reason in [
            "missing measurement",
            "measurement members differ",
            "missing row count",
            "missing store row count",
        ] {
            let mut coverage = records(&[dir.join("tests/data/phase-a.ndjson")])?;
            let unit = coverage.units.get_mut("baseProof").unwrap();
            let record = unit.get_mut(&None).unwrap();
            match reason {
                "measurement members differ" => record.members.clear(),
                "missing row count" => record.rule_rows = None,
                "missing store row count" => record.store_rows = None,
                _ => unit.clear(),
            }
            let error = plan(&src, &coverage, budget, Mode::Strict, None)
                .err()
                .unwrap();
            assert!(
                error.to_string().contains(reason) && error.to_string().contains("baseProof"),
                "{error}"
            );
        }
        Ok(())
    }
    #[test]
    fn strict_propagates_failure_and_assume_preserves_dependents() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let src = dir.join("../../tests/lean/PhaseA.ndjson");
        let mut r = records(&[dir.join("tests/data/phase-a.ndjson")])?;
        r.fail("baseProof")?;
        let budget = Budget {
            cuda_mib: None,
            rows: 80,
            memory_mib: 2048,
        };
        let strict = plan(&src, &r, budget, Mode::Strict, None)?;
        assert!(strict
            .excluded
            .iter()
            .any(|e| e.name == "useAxiom" && e.reason.starts_with("dependency: ")));
        assert!(strict.assumed.is_empty());
        let assumed = plan(&src, &r, budget, Mode::Assume, None)?;
        assert_eq!(assumed.assumed.len(), 1);
        assert_eq!(assumed.assumed[0].name, "baseProof");
        assert!(assumed.excluded.is_empty());
        assert!(assumed
            .manifest
            .batches
            .iter()
            .flatten()
            .any(|e| e.name == "useAxiom"));
        let initial = assumed.manifest.before_root;
        assert_eq!(assumed.batches[0].anchor, initial);
        assert!(assumed.batches[0].append);
        let delta = plan(
            &src,
            &records(&[dir.join("tests/data/phase-a.ndjson")])?,
            budget,
            Mode::Strict,
            Some(&strict.manifest),
        )?;
        assert_eq!(delta.manifest.before_root, strict.manifest.after_root);
        assert_eq!(delta.manifest.batches.iter().flatten().count(), 2);
        assert!(delta.batches[0].append);
        Ok(())
    }
}

#[cfg(test)]
mod mixed_tests;
