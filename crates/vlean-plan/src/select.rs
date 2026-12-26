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
use vlean_trace::{
    certificate::{self, Boundary},
    env::{self, ConstInfo, Declaration, Env},
};

mod batches;
pub(crate) use batches::{streaming_planner_floor, typical_recording_mib};
pub(crate) use fork_workers::storage_headroom;
mod cut_jobs;
mod fork_workers;

#[derive(Debug)]
pub(crate) struct BudgetLimit(pub(crate) String);

impl std::fmt::Display for BudgetLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for BudgetLimit {}

#[derive(Debug)]
struct AdmissionRowLimit {
    unit: usize,
    rows: u64,
}

impl std::fmt::Display for AdmissionRowLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "admission {} exceeded {} live rule rows",
            self.unit, self.rows
        )
    }
}

impl std::error::Error for AdmissionRowLimit {}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Budget {
    pub rows: u64,
    pub memory_mib: u64,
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
    // The production verifier checks log_height <= l_skip + n_stack for each AIR.
    pub(crate) const MAX_AIR_LOG_HEIGHT: usize = 24;
    pub(crate) const MAX_AIR_HEIGHT: u64 = 1 << Self::MAX_AIR_LOG_HEIGHT;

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
        if shape.max_air_height > Self::MAX_AIR_HEIGHT {
            return Err(ProofLimit(format!(
                "K AIR height {} exceeds the verifier limit of {}",
                shape.max_air_height,
                Self::MAX_AIR_HEIGHT
            ))
            .into());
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

    fn validate_options(self) -> Result<()> {
        ensure!(
            self.rows > 0 && self.memory_mib > 0,
            "invalid proving budget"
        );
        let minimum = Work::default().mib();
        ensure!(
            self.memory_mib >= minimum,
            "minimum K memory budget is {minimum} MiB (1700 MiB plus a planning reserve of 1,000,000 cells at 112 bytes each); split pieces use their measured padded cell counts"
        );
        Ok(())
    }

    pub fn validate(self) -> Result<()> {
        self.validate_options()?;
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
            if Work::new(mid, 0).mib() <= self.memory_mib {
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

/// Versioned layout options. Equal ordinary and ceiling budgets retain the
/// original layout and descriptor format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LayoutPolicy {
    version: u32,
    pub(crate) ordinary: Budget,
}

impl LayoutPolicy {
    const VERSION: u32 = 1;

    pub fn new(
        ceiling: Budget,
        ordinary_rows: Option<u64>,
        ordinary_memory_mib: Option<u64>,
    ) -> Result<Option<Self>> {
        ceiling.validate()?;
        let ordinary = Budget {
            rows: ordinary_rows.unwrap_or(ceiling.rows),
            memory_mib: ordinary_memory_mib.unwrap_or(ceiling.memory_mib),
        };
        if ordinary == ceiling {
            return Ok(None);
        }
        let policy = Self {
            version: Self::VERSION,
            ordinary,
        };
        policy.validate(ceiling)?;
        Ok(Some(policy))
    }

    pub(crate) fn validate(self, ceiling: Budget) -> Result<()> {
        self.ordinary.validate_options()?;
        ensure!(
            self.version == Self::VERSION,
            "unsupported layout policy version"
        );
        ensure!(
            self.ordinary != ceiling
                && self.ordinary.rows <= ceiling.rows
                && self.ordinary.memory_mib <= ceiling.memory_mib,
            "ordinary budget must fit within the --rows and --memory-mib ceilings"
        );
        Ok(())
    }

    pub(crate) fn ordinary(policy: Option<Self>, ceiling: Budget) -> Budget {
        policy.map_or(ceiling, |p| p.ordinary)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum LayoutTier {
    Ordinary,
    Intermediate,
    Ceiling,
}

impl LayoutTier {
    pub(crate) fn budget(self, ceiling: Budget, policy: Option<LayoutPolicy>) -> Budget {
        let ordinary = LayoutPolicy::ordinary(policy, ceiling);
        match self {
            Self::Ordinary => ordinary,
            Self::Intermediate => Budget {
                rows: 2_000_000u64.clamp(ordinary.rows, ceiling.rows),
                memory_mib: 65_536u64.clamp(ordinary.memory_mib, ceiling.memory_mib),
            },
            Self::Ceiling => ceiling,
        }
    }
}

/// Determine the smallest eligible budget from a single measured recording.
/// A failed group must be regrouped. A failed singleton can be cut if its
/// declaration supports cutting and its checked witness is available.
pub(crate) fn choose_layout(
    units: usize,
    is_piece: bool,
    rows: u64,
    shape: crate::cut::KernelShape,
    ceiling: Budget,
    policy: Option<LayoutPolicy>,
) -> Result<LayoutTier> {
    let check = |budget: Budget| -> Result<()> {
        budget.check_shape(shape)?;
        if rows > budget.rows {
            return Err(BudgetLimit(format!(
                "certificate needs {rows} rows within a {}-row budget",
                budget.rows
            ))
            .into());
        }
        Ok(())
    };
    let ordinary = LayoutTier::Ordinary.budget(ceiling, policy);
    let error = match check(ordinary) {
        Ok(()) => return Ok(LayoutTier::Ordinary),
        Err(error) => error,
    };
    if policy.is_none() || is_piece || units != 1 || error.is::<ProofLimit>() {
        return Err(error);
    }
    if shape.padded_cells == 0
        || shape.interaction_slots == 0
        || shape
            .interaction_slots
            .checked_add(1)
            .and_then(u64::checked_next_power_of_two)
            != Some(shape.gkr_leaves)
    {
        return Err(
            BudgetLimit("whole admission requires a complete measured K shape".into()).into(),
        );
    }
    let intermediate = LayoutTier::Intermediate.budget(ceiling, policy);
    if intermediate != ordinary && intermediate != ceiling && check(intermediate).is_ok() {
        return Ok(LayoutTier::Intermediate);
    }
    check(ceiling)?;
    Ok(LayoutTier::Ceiling)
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

    fn mib(self) -> u64 {
        // Calibrated against the mixed Init traces in DESIGN.md section 10.15.
        let cells = 1_000_000u64
            .saturating_add(self.rows.saturating_mul(160))
            .saturating_add(self.expressions.saturating_mul(256));
        Budget::padded_mib(cells)
    }

    fn fits(self, budget: Budget) -> bool {
        self.rows <= budget.rows && self.mib() <= budget.memory_mib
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
fn members(d: &Declaration) -> Vec<&ConstInfo> {
    match d {
        Declaration::Simple(c) => vec![c],
        Declaration::Inductive { types, ctors, recs } => {
            types.iter().chain(ctors).chain(recs).collect()
        }
    }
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
    env: Env,
    next: usize,
    decls: Vec<Declaration>,
    boundary: Boundary,
    costs: Option<crate::cut::KernelCosts>,
}
impl Source {
    #[cfg(test)]
    pub(crate) fn unit_count(&self) -> usize {
        self.decls.len()
    }
    pub fn new(path: &Path) -> Result<Self> {
        let (mut env, mut decls, mut s) =
            env::load_with_import(BufReader::new(File::open(path)?)).map_err(eyre::Report::msg)?;
        let cores = (0..s.decls.len())
            .map(|i| h::to_u32s(&s.core(i as u32)))
            .collect();
        let mut meta = Import::new();
        meta.skipped = std::mem::take(&mut s.skipped);
        meta.decls = std::mem::take(&mut s.decls);
        meta.names = std::mem::take(&mut s.names);
        meta.by_name = std::mem::take(&mut s.by_name);
        meta.axiom_sets = std::mem::take(&mut s.axiom_sets);
        meta.blocks = std::mem::take(&mut s.blocks);
        drop(s);
        decls.retain(|d| {
            members(d)
                .iter()
                .all(|c| meta.by_name.contains_key(&c.name))
        });
        let boundary = Boundary::from_export(&env, &decls, &mut meta)?;
        env.store.separate_input_index();
        ensure!(
            env.consts.is_empty(),
            "expected export with empty initial environment"
        );
        Ok(Self {
            present: HashSet::new(),
            next: 0,
            cores,
            meta,
            env,
            decls,
            boundary,
            costs: None,
        })
    }
    // A small rule/store count can still generate a large structural trace.
    fn costs(&mut self) -> &crate::cut::KernelCosts {
        self.costs.get_or_insert_with(crate::cut::KernelCosts::new)
    }

    fn prefix(&mut self, index: usize) {
        if self.next > index {
            for d in &self.decls[index..self.next] {
                for c in members(d) {
                    self.env.consts.remove(&c.name);
                }
            }
        } else {
            for d in &self.decls[self.next..index] {
                for c in members(d) {
                    self.env.add(c.clone());
                }
            }
        }
        self.env.quot_initialized = self.env.quot_package_present();
        self.next = index;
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
                .decls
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
        self.emit_recording_with_usage(indices, max_rows, None, progress, &mut None)
    }

    fn emit_recording_with_usage(
        &mut self,
        indices: &[usize],
        max_rows: Option<u64>,
        unit_rows: Option<u64>,
        progress: Option<&std::sync::atomic::AtomicUsize>,
        unit_usage: &mut Option<(usize, u64)>,
    ) -> Result<vlean_cert::Certificate> {
        let max_rows = max_rows.map(usize::try_from).transpose()?;
        let unit_rows = unit_rows.map(usize::try_from).transpose()?;
        on_planner_stack(|| self.emit_on_stack(indices, max_rows, unit_rows, progress, unit_usage))
    }

    fn native_refusal(&mut self, index: usize) -> Result<Option<String>> {
        on_planner_stack(|| {
            self.prefix(index);
            let d = &self.decls[index];
            if let Err(error) = vlean_coverage::check_native(&mut self.env, d, false) {
                let class = if vlean_coverage::check_native(&mut self.env, d, true).is_ok() {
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
        unit_rows: Option<usize>,
        progress: Option<&std::sync::atomic::AtomicUsize>,
        unit_usage: &mut Option<(usize, u64)>,
    ) -> Result<vlean_cert::Certificate> {
        let last = *indices.iter().max().ok_or_eyre("empty admission batch")?;
        ensure!(last < self.decls.len(), "unit index outside export");
        ensure!(
            indices.iter().collect::<HashSet<_>>().len() == indices.len(),
            "duplicate unit index"
        );
        // Install the external interfaces once. Withhold every selected unit,
        // including those earlier in export order, until its admission succeeds.
        self.prefix(last + 1);
        let units: Vec<_> = indices.iter().map(|&i| &self.decls[i]).collect();
        for d in &units {
            for c in members(d) {
                self.env.consts.remove(&c.name);
            }
        }
        self.env.quot_initialized = self.env.quot_package_present();
        let result = certificate::emit_batch_with_unit_limit(
            &mut self.env,
            &mut self.boundary,
            units.iter().copied(),
            max_rows,
            unit_rows,
            progress,
        );
        for d in units {
            for c in members(d) {
                self.env.add(c.clone());
            }
        }
        let mut cert = result.map_err(|failure| {
            *unit_usage = failure
                .unit_usage
                .map(|(position, rows)| (indices[position], rows as u64));
            if failure.unit_limit_hit {
                let (unit, rows) = unit_usage.expect("capped admission usage");
                AdmissionRowLimit { unit, rows }.into()
            } else if failure.row_limit_hit {
                BudgetLimit(format!(
                    "recording exceeds {} rule rows",
                    max_rows.expect("bounded recording")
                ))
                .into()
            } else {
                eyre!(failure.error)
            }
        })?;
        if !self.present.is_empty() {
            let public = indices
                .iter()
                .flat_map(|&i| members(&self.decls[i]))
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
    for d in &src.decls {
        *counts.entry(names(d)).or_insert(0usize) += 1;
    }
    src.decls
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
    pub layout: Option<LayoutPolicy>,
    /// Maximum padded height of either optional Rearrange table.
    pub prune_rows: Option<usize>,
    pub isolated: HashSet<usize>,
    pub failed: HashMap<usize, String>,
    pub record_rows: Option<u64>,
    pub names: HashSet<String>,
    pub first: Option<usize>,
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
    let (plan, timings, _) = batches::plan(
        input, records, budget, mode, base, selection, None, None, None,
    )?;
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
    unsafe {
        plan_selected_locked(
            input, run, records, budget, mode, base, selection, workers, None,
        )
    }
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
    machine_mib: Option<u64>,
) -> Result<(Plan, PlanTimings)> {
    let candidates = pipeline::Candidates::new(run)?;
    if selection.layout.is_some() {
        candidates.begin_recording()?;
    } else {
        candidates.note_failure(candidates.begin_recording());
    }
    let (plan, mut timings, writer) = batches::plan(
        input,
        records,
        budget,
        mode,
        base,
        selection,
        workers,
        Some((run, &candidates)),
        machine_mib,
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
    fn memory_budget_covers_observed_padding_residual() {
        let budget = Budget {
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
