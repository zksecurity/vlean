use super::*;
use eyre::{eyre, WrapErr};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fs::File,
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};
use vlean_import::Import;
use vlean_trace::{
    certificate::{self, Boundary},
    env::{self, ConstInfo, Declaration, Env},
};

mod cut_jobs;
pub use cut_jobs::{CutQueueStats, CutTiming};
mod fork_workers;
mod packing_chunks;
pub use packing_chunks::PackingChunkTiming;
mod singleton_certificates;
mod singleton_workers;
pub use singleton_workers::SingletonQueueStats;
use singleton_workers::{recording_mib, CutReply, SingletonWorkers, WorkerFailure};

#[derive(Debug)]
pub(crate) struct BudgetLimit(pub(crate) String);
impl std::fmt::Display for BudgetLimit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl std::error::Error for BudgetLimit {}

fn declaration_refusal(error: &eyre::Report) -> bool {
    // Recording already checked this declaration. Only identified unsupported
    // rules may fail again during emission; an emitter invariant aborts the run.
    error.is::<BudgetLimit>()
        || error.is::<UncoveredDeclaration>()
        || error
            .downcast_ref::<vlean_trace::tc::KernelError>()
            .is_some_and(|e| e.refusal().uncovered())
}

// Preserve the serial distinction between expected refusals and internal errors
// across the worker wire. Other failures use the transport's serial retry path.
#[derive(Deserialize, Serialize)]
enum WorkerRefusal {
    Budget(String),
    Uncovered(String),
}

impl WorkerRefusal {
    fn from_report(error: eyre::Report) -> Result<Self> {
        if error.is::<BudgetLimit>() {
            Ok(Self::Budget(format!("{error:#}")))
        } else if declaration_refusal(&error) {
            Ok(Self::Uncovered(format!("{error:#}")))
        } else {
            Err(error)
        }
    }

    fn into_report(self) -> eyre::Report {
        match self {
            Self::Budget(message) => BudgetLimit(message).into(),
            Self::Uncovered(message) => UncoveredDeclaration(message).into(),
        }
    }
}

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
            if Work::new(mid, 0).mib() <= self.memory_mib {
                low = mid;
            } else {
                high = mid - 1;
            }
        }
        low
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

    fn largest(self, other: Self) -> Self {
        Self::new(
            self.rows.max(other.rows),
            self.expressions.max(other.expressions),
        )
    }

    // The first proposal reserves the largest singleton in full and assumes that packing
    // shares a quarter of the remaining singleton work.
    fn proposed(self, reserve: Self) -> Self {
        Self::new(
            self.rows - (self.rows - reserve.rows) / 4,
            self.expressions - (self.expressions - reserve.expressions) / 4,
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

// Keep coordinator trace workers scoped so another process pool can fork
// after packing and ordered replay.
fn on_planner_pool<T: Send>(run: impl FnOnce() -> Result<T> + Send) -> Result<T> {
    rayon::ThreadPoolBuilder::new()
        .stack_size(PLANNER_STACK)
        .build_scoped(|thread| thread.run(), |pool| pool.install(run))?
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
    cost_model_setup: Duration,
    prefix_time: Duration,
}
impl Source {
    #[cfg(test)]
    pub(crate) fn unit_count(&self) -> usize {
        self.decls.len()
    }
    pub fn new(path: &Path) -> Result<Self> {
        let (env, mut decls, mut s) =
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
            cost_model_setup: Duration::ZERO,
            prefix_time: Duration::ZERO,
        })
    }
    // A small rule/store count can still generate a large structural trace.
    fn costs(&mut self, phase: &mut PhaseTimer) -> &crate::cut::KernelCosts {
        self.costs.get_or_insert_with(|| {
            phase.exclude(|| {
                let start = Instant::now();
                let costs = crate::cut::KernelCosts::new();
                self.cost_model_setup += start.elapsed();
                costs
            })
        })
    }
    fn prefix(&mut self, index: usize) {
        let start = Instant::now();
        if self.next > index {
            self.env.consts.clear();
            self.env.quot_initialized = false;
            self.next = 0
        }
        for d in &self.decls[self.next..index] {
            for c in members(d) {
                self.env.add(c.clone())
            }
        }
        self.next = index;
        self.prefix_time += start.elapsed();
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
    pub fn use_initial(&mut self, manifest: &Manifest) -> Result<()> {
        let mut arena = Arena::default();
        arena.before(manifest)?;
        self.present = arena.entries.keys().map(h::to_u32s).collect();
        Ok(())
    }

    pub fn emit(&mut self, indices: &[usize], max_rows: u64) -> Result<vlean_cert::Certificate> {
        // Keep the recorder entry frame identical across planner callers.
        // Emission is serial: it must not borrow the caller's Rayon pool
        // while the caller is joining this thread.
        on_planner_stack(|| self.emit_on_stack(indices, max_rows))
    }

    #[inline(never)]
    fn emit_on_stack(
        &mut self,
        indices: &[usize],
        max_rows: u64,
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
        let result = certificate::emit_batch(
            &mut self.env,
            &mut self.boundary,
            units.iter().copied(),
            usize::try_from(max_rows.min(1 << 24))?,
        );
        for d in units {
            for c in members(d) {
                self.env.add(c.clone());
            }
        }
        let mut cert = result.map_err(|(e, hit)| {
            if hit {
                BudgetLimit(format!("recording exceeds {max_rows} rule rows")).into()
            } else {
                eyre!(e)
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

// Coverage indices count all declaration records except unsafe/partial definitions,
// as in the scan loader. No term arena or certificate boundary is needed for estimates.
fn estimate_units(path: &Path, records: &Coverage, budget: Budget) -> Result<Vec<Unit>> {
    let mut meta = Import::new();
    let mut groups = Vec::new();
    for line in BufReader::new(File::open(path)?).lines() {
        let line = line?;
        let Some(row) = meta.decode_next(&line)? else {
            continue;
        };
        meta.parsed_line(row.clone(), &line)?;
        let names = if let Some(d) = row.axiom {
            vec![d.name]
        } else if let Some(d) = row.def {
            if d.safety != "safe" {
                continue;
            }
            vec![d.name]
        } else if let Some(d) = row.thm {
            vec![d.name]
        } else if let Some(d) = row.opaque {
            vec![d.name]
        } else if let Some(d) = row.quot {
            vec![d.name]
        } else if let Some(d) = row.inductive {
            d.types
                .iter()
                .map(|x| x.name)
                .chain(d.ctors.iter().map(|x| x.name))
                .chain(d.recs.iter().map(|x| x.name))
                .collect()
        } else {
            continue;
        };
        groups.push(names);
    }
    ensure!(
        meta.skipped.unresolved.is_empty(),
        "unresolved declaration address"
    );
    let cores = (0..meta.decls.len())
        .map(|i| h::to_u32s(&meta.core(i as u32)))
        .collect::<Vec<_>>();
    units(&meta, &cores, &groups, records, budget)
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

fn units(
    s: &Import,
    cores: &[Words],
    groups: &[Vec<u32>],
    records: &Coverage,
    budget: Budget,
) -> Result<Vec<Unit>> {
    let indices = s
        .decls
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name, i))
        .collect::<HashMap<_, _>>();

    let mut units = vec![];
    let mut counts = HashMap::new();
    for d in groups {
        if let Some(c) = d.first() {
            *counts.entry(s.name_string(*c)).or_insert(0usize) += 1;
        }
    }
    for (index, d) in groups.iter().enumerate() {
        let mut entries = vec![];
        let mut deps = BTreeSet::new();
        let mut ids = vec![];
        for c in d {
            let Some(&i) = indices.get(c) else {
                continue;
            };
            let d = &s.decls[i];
            entries.push(importer_entry(s, i));
            deps.extend(d.deps.iter().map(|&j| cores[j as usize]));
            ids.push(cores[i]);
        }
        if entries.is_empty() {
            continue;
        }
        for id in &ids {
            deps.remove(id);
        }
        let name = &entries[0].name;
        let rec = records
            .get(name, index, counts.get(name) == Some(&1))
            .ok_or_else(|| eyre!("missing measurement for unit {index} {name:?}"))?;
        ensure!(
            rec.members.iter().eq(entries.iter().map(|x| &x.name)),
            "measurement members differ for unit {index} {name:?}"
        );
        let rows = rec.rule_rows.unwrap_or(0);
        let expressions = rec.store_rows.as_ref().map(|s| s.expressions);
        if rec.class == "ok" {
            ensure!(rows > 0, "missing row count for unit {index} {name:?}");
            ensure!(
                expressions.is_some(),
                "missing store row count for unit {index} {name:?}"
            );
        }
        let work = Work::new(rows, expressions.unwrap_or(0));
        let reason = match rec.class.as_str() {
            class if class != "ok" => Some(class.into()),
            _ if work.rows > budget.rows => Some(format!(
                "row budget exceeded: {} > {}",
                work.rows, budget.rows
            )),
            _ if work.mib() > budget.memory_mib => Some(format!(
                "memory budget exceeded: {} > {} MiB",
                work.mib(),
                budget.memory_mib
            )),
            _ => None,
        };
        units.push(Unit {
            index,
            entries,
            cores: ids,
            deps: deps.into_iter().collect(),
            work,
            reason,
        });
    }
    Ok(units)
}
pub(crate) fn core(c: &vlean_refcheck::Core) -> Words {
    h::to_u32s(&h::core(
        &h::from_u32s(c.address),
        &h::from_u32s(c.info),
        &h::from_u32s(c.axioms),
    ))
}

// Unit indices follow export order. A newly ready unit can have an in-batch
// dependency even when the last provider to become available lies elsewhere.
type GroupProbe<'a> = dyn FnMut(&[usize], usize) -> Result<Work> + 'a;

fn pack(
    units: &[Unit],
    selected: &[usize],
    budget: Budget,
    mut measure: Option<&mut GroupProbe<'_>>,
    mut diagnostics: Option<&mut Vec<String>>,
) -> Result<Vec<Vec<usize>>> {
    let mut report = |message: String| {
        if let Some(log) = diagnostics.as_mut() {
            log.push(message);
        } else {
            eprintln!("{message}");
        }
    };
    let providers: HashMap<_, _> = selected
        .iter()
        .flat_map(|&i| units[i].cores.iter().map(move |&c| (c, i)))
        .collect();
    let mut users = vec![Vec::new(); units.len()];
    let mut pending = vec![0; units.len()];
    let mut ready = BTreeSet::new();
    for &i in selected {
        let deps: BTreeSet<_> = units[i]
            .deps
            .iter()
            .filter_map(|c| providers.get(c).copied())
            .collect();
        pending[i] = deps.len();
        if deps.is_empty() {
            ready.insert(i);
        }
        for d in deps {
            users[d].push(i);
        }
    }
    let mut batches = Vec::new();
    let mut assigned = 0;
    while !ready.is_empty() {
        let mut batch = Vec::new();
        let mut base = Work::default();
        let mut additions = Work::default();
        let mut largest = Work::default();
        let mut preferred = BTreeSet::new();
        let mut confirmed = 0;
        loop {
            let fits = |&i: &usize| {
                let total = additions.plus(units[i].work);
                if measure.is_none() {
                    return total.fits(budget);
                }
                let reserve = if confirmed == 0 {
                    largest.largest(units[i].work)
                } else {
                    Work::default()
                };
                base.plus(total.proposed(reserve)).fits(budget)
            };
            let next = preferred
                .iter()
                .copied()
                .find(fits)
                .or_else(|| ready.iter().copied().find(fits));
            let Some(i) = next else {
                if batch.len() == confirmed {
                    break;
                }
                let Some(probe) = measure.as_deref_mut() else {
                    break;
                };
                match probe(&batch, confirmed) {
                    Ok(actual) if !ready.is_empty() && confirmed == 0 => {
                        // Use actual packed work for the base of one measured refill.
                        base = actual;
                        additions = Work::default();
                        largest = Work::default();
                        confirmed = batch.len();
                        continue;
                    }
                    Err(error) => {
                        if batch.len() == 1 || !declaration_refusal(&error) {
                            return Err(error);
                        }
                        // Try one shorter prefix before giving up the available space.
                        // Any unchecked half still passes through the final replay.
                        let mut split = if confirmed == 0 {
                            batch.len() / 2
                        } else {
                            confirmed
                        };
                        let shorter = if confirmed == 0 {
                            batch.len() - batch.len().div_ceil(4)
                        } else {
                            confirmed + (batch.len() - confirmed) / 2
                        };
                        report(format!(
                            "rejected packed trial of {} units: {error:#}",
                            batch.len()
                        ));
                        if shorter > split {
                            match probe(&batch[..shorter], confirmed) {
                                Ok(_) => split = shorter,
                                Err(err) if !declaration_refusal(&err) => return Err(err),
                                Err(err) => report(format!(
                                    "rejected shorter trial of {shorter} units: {err:#}"
                                )),
                            }
                        }
                        let tail = batch.split_off(split);
                        assigned += split;
                        batches.push(std::mem::replace(&mut batch, tail));
                        base = Work::default();
                        additions = Work::default();
                        largest = Work::default();
                        for &i in &batch {
                            additions = additions.plus(units[i].work);
                            largest = largest.largest(units[i].work);
                        }
                        confirmed = 0;
                        continue;
                    }
                    _ => break,
                }
            };
            ready.remove(&i);
            preferred.remove(&i);
            batch.push(i);
            additions = additions.plus(units[i].work);
            largest = largest.largest(units[i].work);
            for &u in &users[i] {
                pending[u] -= 1;
                if pending[u] == 0 {
                    ready.insert(u);
                    preferred.insert(u);
                }
            }
        }
        ensure!(
            !batch.is_empty(),
            "ready unit exceeds its individual budget"
        );
        assigned += batch.len();
        batches.push(batch);
    }
    ensure!(
        assigned == selected.len(),
        "cycle between indivisible admission units"
    );
    Ok(batches)
}

// Visit accepted groups in dependency order. On failure, retry each half
// before visiting the next group; a successful prefix becomes available to
// the remaining work immediately.
fn replay_groups(
    mut groups: Vec<Vec<usize>>,
    mut visit: impl FnMut(&[usize]) -> Result<()>,
) -> Result<()> {
    groups.reverse();
    while let Some(mut group) = groups.pop() {
        if let Err(err) = visit(&group) {
            if group.len() == 1 || !declaration_refusal(&err) {
                return Err(err);
            }
            eprintln!("bisecting {} units: {err:#}", group.len());
            let second = group.split_off(group.len() / 2);
            groups.push(second);
            groups.push(group);
        }
    }
    Ok(())
}

type MeasuredBoundary = (Vec<Words>, Work);

#[cfg(test)]
thread_local! {
    static REJECT_STAGED_BOUNDARY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn check_replay_imports(
    imports: &[Words],
    before: &HashSet<Words>,
    staged: Option<(&pipeline::Candidates, &Path)>,
) -> Result<()> {
    if imports.iter().all(|core| before.contains(core)) {
        #[cfg(test)]
        if let Some((candidates, dir)) = staged.filter(|_| REJECT_STAGED_BOUNDARY.replace(false)) {
            candidates.note_failure(pipeline::Candidates::discard(dir));
            return Err(BudgetLimit("injected staged batch budget refusal".into()).into());
        }
        return Ok(());
    }
    if let Some((candidates, dir)) = staged {
        candidates.note_failure(pipeline::Candidates::discard(dir));
    }
    eyre::bail!("unavailable external import")
}

struct RecordedBoundary {
    measured: MeasuredBoundary,
    padded: u64,
    certificate: vlean_cert::Certificate,
}

fn checked_boundary(
    source: &mut Source,
    units: &[Unit],
    group: &[usize],
    budget: Budget,
    phase: &mut PhaseTimer,
) -> Result<MeasuredBoundary> {
    Ok(measure_boundary(source, units, group, budget, phase)?.measured)
}

fn measure_boundary(
    source: &mut Source,
    units: &[Unit],
    group: &[usize],
    budget: Budget,
    phase: &mut PhaseTimer,
) -> Result<RecordedBoundary> {
    let (measured, certificate) = record_boundary(source, units, group, budget)?;
    let padded = source.costs(phase).measure(&certificate)?.padded_cells;
    budget.check_padded(padded)?;
    Ok(RecordedBoundary {
        measured,
        padded,
        certificate,
    })
}

fn record_boundary(
    source: &mut Source,
    units: &[Unit],
    group: &[usize],
    budget: Budget,
) -> Result<(MeasuredBoundary, vlean_cert::Certificate)> {
    let indices: Vec<_> = group.iter().map(|&i| units[i].index).collect();
    let cert = source.emit(&indices, budget.recording_limit())?;
    let checked = vlean_refcheck::check(&cert)?;
    source.check_exports(&indices, checked.exports.iter().map(core))?;
    let work = Work::new(
        cert.rules.len() as u64,
        cert.stores.expressions.rows.len() as u64,
    );
    if !work.fits(budget) {
        return Err(BudgetLimit(format!(
            "certificate needs {} rows and {} MiB; budget {} rows and {} MiB",
            work.rows,
            work.mib(),
            budget.rows,
            budget.memory_mib
        ))
        .into());
    }
    Ok(((checked.imports.iter().map(core).collect(), work), cert))
}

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
    /// Cumulative singleton rows per chunk. Zero keeps each range between oversized units intact.
    pub chunk_rows: Option<u64>,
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

/// Wall-clock phase timings and summed worker time for planning.
#[derive(Debug, Default, Serialize, Deserialize)]
pub struct PlanTimings {
    /// Loading the export and building unit metadata.
    pub export_load: Duration,
    /// Wall time spent recording singletons, including dispatch and collection.
    pub singleton_recording: Duration,
    /// Sum of child recording durations, including speculative attempts.
    pub singleton_worker_recording: Duration,
    pub singleton_queue: SingletonQueueStats,
    /// Preparing the export for copy-on-write and starting worker processes.
    pub singleton_worker_startup: Duration,
    /// Initializing the kernel trace cost model.
    pub cost_model_setup: Duration,
    /// Greedy packing, including speculative probes and ordered batch replay.
    pub packing: Duration,
    pub ordered_replay: Duration,
    pub replay_rerecordings: usize,
    #[serde(default)]
    pub singleton_rerecordings: usize,
    #[serde(default)]
    pub singleton_rerecording: Duration,
    #[serde(default)]
    pub singleton_worker_rerecordings: usize,
    #[serde(default)]
    pub singleton_worker_rerecording_cpu: Duration,
    #[serde(default)]
    pub singleton_certificate_wall: Duration,
    pub packing_chunks: Vec<PackingChunkTiming>,
    pub packing_workers: usize,
    /// Chunks completed by the coordinator after falling back from the packing pool.
    #[serde(default)]
    pub packing_coordinator_retries: usize,
    /// Coordinator wall time checking, waiting for, or running cuts.
    pub oversized_cuts: Duration,
    #[serde(default)]
    pub cut_queue: CutQueueStats,
    /// Assembling the tree and openings and refining the plan with cut pieces.
    pub assembly: Duration,
    #[serde(default)]
    pub output_write: Duration,
    #[serde(default)]
    pub certificates: Option<pipeline::CertificateTimings>,
}

impl PlanTimings {
    pub fn report_to_stderr(&self) {
        let queue = &self.singleton_queue;
        let cuts = &self.cut_queue;
        eprintln!(
            "{}",
            serde_json::json!({
                "event": "plan_timing",
                "seconds": {
                    "export_load": self.export_load.as_secs_f64(),
                    "singleton_recording": self.singleton_recording.as_secs_f64(),
                    "singleton_worker_startup": self.singleton_worker_startup.as_secs_f64(),
                    "cost_model_setup": self.cost_model_setup.as_secs_f64(),
                    "packing": self.packing.as_secs_f64(),
                    "oversized_cuts": self.oversized_cuts.as_secs_f64(),
                    "assembly": self.assembly.as_secs_f64(),
                    "output_write": self.output_write.as_secs_f64(),
                },
                "ordinary_certificates": self.certificates.as_ref().map(|certificates| serde_json::json!({
                    "kept": certificates.kept,
                    "missing": certificates.missing,
                    "bytes": certificates.bytes,
                    "writing_seconds": certificates.writing.as_secs_f64(),
                })),
                "singleton_certificates": {
                    "coordinator_recordings": self.singleton_rerecordings,
                    "coordinator_seconds": self.singleton_rerecording.as_secs_f64(),
                    "worker_recordings": self.singleton_worker_rerecordings,
                    "worker_cpu_seconds": self.singleton_worker_rerecording_cpu.as_secs_f64(),
                    "wall_seconds": self.singleton_certificate_wall.as_secs_f64(),
                },
                "worker_seconds": {
                    "singleton_recording": queue.usage.cpu.as_secs_f64(),
                    "oversized_cuts": cuts.usage.cpu.as_secs_f64(),
                },
                "worker_elapsed_seconds": {
                    "singleton_recording": self.singleton_worker_recording.as_secs_f64(),
                    "oversized_cuts": cuts.recording.as_secs_f64(),
                },
                "packing_chunks": {
                    "workers": self.packing_workers,
                    "coordinator_retries": self.packing_coordinator_retries,
                    "ordered_replay_seconds": self.ordered_replay.as_secs_f64(),
                    "chunks": self.packing_chunks.iter().map(|chunk| serde_json::json!({
                        "units": chunk.units,
                        "singleton_rows": chunk.singleton_rows,
                        "pre_replay_batches": chunk.batches,
                        "seconds": chunk.elapsed.as_secs_f64(),
                    })).collect::<Vec<_>>(),
                    "replay_rerecordings": self.replay_rerecordings,
                    "singleton_rerecordings": self.singleton_rerecordings,
                    "singleton_rerecording_seconds": self.singleton_rerecording.as_secs_f64(),
                },
                "oversized_cut_queue": {
                    "dispatched": cuts.dispatched,
                    "distant_dispatched": cuts.distant_dispatched,
                    "used": cuts.used,
                    "discarded": cuts.discarded,
                    "discarded_faults": cuts.discarded_faults,
                    "cancelled": cuts.cancelled,
                    "max_in_flight": cuts.max_in_flight,
                    "serial_retries": cuts.serial_retries,
                    "busy_seconds": cuts.busy.as_secs_f64(),
                    "cuts": cuts.cuts.iter().map(|cut| serde_json::json!({
                        "unit": cut.unit,
                        "seconds": cut.elapsed.as_secs_f64(),
                        "worker": cut.worker,
                        "terminal_used": cut.used,
                    })).collect::<Vec<_>>(),
                },
                "singleton_queue": {
                    "workers": queue.workers,
                    "dispatched": queue.dispatched,
                    "collected": queue.collected,
                    "used": queue.used,
                    "discarded": queue.discarded,
                    "discarded_faults": queue.discarded_faults,
                    "cancelled": queue.cancelled,
                    "max_in_flight": queue.max_in_flight,
                    "coordinator_recordings": queue.coordinator_recordings,
                    "serial_retries": queue.serial_retries,
                    "busy_seconds": queue.busy.as_secs_f64(),
                    "wall_seconds": queue.wall.as_secs_f64(),
                    "lookahead_idle_seconds": queue.lookahead_idle.as_secs_f64(),
                    "prefix_seconds": queue.prefix_time.as_secs_f64(),
                    "minor_faults": queue.usage.minor_faults,
                    "major_faults": queue.usage.major_faults,
                },
            })
        );
    }
}

pub fn plan_selected_timed(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
) -> Result<(Plan, PlanTimings)> {
    select(
        input,
        records,
        budget,
        mode,
        base,
        selection,
        Planning::Serial,
        None,
    )
}

#[derive(Debug)]
struct NoSelectionWorkers;

impl std::fmt::Display for NoSelectionWorkers {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("no selection pool started")
    }
}

impl std::error::Error for NoSelectionWorkers {}

/// Plan with copy-on-write recording, cut and packing workers.
///
/// # Safety
///
/// The caller must own the process and keep it single-threaded until workers
/// have forked.
pub unsafe fn plan_selected_forked(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    workers: WorkerLimit,
) -> Result<(Plan, PlanTimings)> {
    select_forked(input, records, budget, mode, base, selection, workers, None)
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
    let staging = candidates.discard_packing();
    let cache = staging.is_ok().then_some(&candidates);
    candidates.note_failure(staging);
    let result = if let Some(workers) = workers {
        select_forked(
            input, records, budget, mode, base, selection, workers, cache,
        )
    } else {
        select(
            input,
            records,
            budget,
            mode,
            base,
            selection,
            Planning::Serial,
            cache,
        )
    };
    let (plan, mut timings) = result.inspect_err(|_| {
        candidates.note_failure(candidates.discard_packing());
        candidates.report_failure();
    })?;
    if mode == Mode::Strict && !plan.assumed.is_empty() {
        candidates.report_failure();
        eyre::bail!("strict plan introduced assumptions");
    }
    let start = Instant::now();
    let saved = pipeline::save_locked(run, &plan);
    let saved = if let Some(error) = saved
        .as_ref()
        .err()
        .filter(|error| pipeline::storage_exhausted(error))
    {
        eprintln!("plan publication ran out of storage: {error:#}");
        let cleared = candidates.discard_unpublished(run);
        pipeline::save_locked(run, &plan).wrap_err_with(|| match cleared {
            Ok(()) => "retry plan publication after storage exhaustion".into(),
            Err(error) => format!(
                "retry plan publication after failing to prune unpublished certificates: {error:#}"
            ),
        })
    } else {
        saved
    };
    candidates.report_failure();
    saved?;
    match pipeline::prune_certificates(&plan, run) {
        Ok(certificates) => timings.certificates = Some(certificates),
        Err(error) => eprintln!("cannot prune unreferenced certificates: {error:#}"),
    }
    timings.output_write = start.elapsed();
    Ok((plan, timings))
}

#[allow(clippy::too_many_arguments)]
fn select_forked(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    workers: WorkerLimit,
    candidates: Option<&pipeline::Candidates>,
) -> Result<(Plan, PlanTimings)> {
    let serial = || {
        if let Some(candidates) = candidates {
            candidates.note_failure(candidates.discard_packing());
        }
        on_planner_stack(|| {
            select(
                input,
                records,
                budget,
                mode,
                base,
                selection,
                Planning::Serial,
                candidates,
            )
        })
    };
    let planned = select(
        input,
        records,
        budget,
        mode,
        base,
        selection,
        Planning::Fork(workers),
        candidates,
    );
    if let Err(error) = &planned {
        if error.is::<NoSelectionWorkers>() {
            return serial();
        }
        if let Some(failure) = error.downcast_ref::<WorkerFailure>() {
            workers.report(1, &format!("{error:#}. Retrying on the serial stack"));
            let (plan, mut timings) = serial()?;
            timings.singleton_queue = failure.1;
            timings.singleton_queue.serial_retries = 1;
            timings.singleton_worker_recording = failure.1.recording;
            let mut interrupted_cuts = failure.2.clone();
            interrupted_cuts.cuts.append(&mut timings.cut_queue.cuts);
            timings.cut_queue = interrupted_cuts;
            timings.cut_queue.cuts.sort_by_key(|cut| cut.unit);
            return Ok((plan, timings));
        }
    }
    planned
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
        let count = jobs.min(self.requested);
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

#[derive(Clone, Copy)]
enum Planning {
    Estimate,
    Serial,
    Fork(WorkerLimit),
}

/// Only statistics leave estimate mode. No certificate or executable plan is published.
pub fn estimate(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
) -> Result<serde_json::Value> {
    let (plan, _) = select(
        input,
        records,
        budget,
        mode,
        base,
        selection,
        Planning::Estimate,
        None,
    )?;
    let mut estimate = estimate_plan(&plan)?;
    estimate["estimates"]["batch_work"] = "sum of singleton records".into();
    Ok(estimate)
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
    let jobs = 2 * plan.batches.len() + plan.nodes.len() + usize::from(!plan.batches.is_empty());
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

struct PhaseTimer {
    start: Instant,
    elapsed: Duration,
}

impl PhaseTimer {
    fn start() -> Self {
        Self {
            start: Instant::now(),
            elapsed: Duration::ZERO,
        }
    }

    fn elapsed(&self) -> Duration {
        self.elapsed + self.start.elapsed()
    }

    fn exclude<T>(&mut self, f: impl FnOnce() -> T) -> T {
        self.elapsed = self.elapsed();
        let result = f();
        self.start = Instant::now();
        result
    }
}

fn measure_elapsed<T>(elapsed: &mut Duration, f: impl FnOnce(&mut PhaseTimer) -> T) -> T {
    let mut timer = PhaseTimer::start();
    let result = f(&mut timer);
    *elapsed += timer.elapsed();
    result
}

fn measure_elapsed_cut<T>(
    phase: &mut PhaseTimer,
    unit: usize,
    timings: &mut Vec<CutTiming>,
    run: impl FnOnce(&mut PhaseTimer) -> T,
) -> T {
    let start = phase.elapsed();
    let result = run(phase);
    timings.push(CutTiming {
        unit,
        elapsed: phase.elapsed().saturating_sub(start),
        worker: false,
        used: true,
    });
    result
}

#[allow(clippy::too_many_arguments)]
fn select(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    planning: Planning,
    candidates: Option<&pipeline::Candidates>,
) -> Result<(Plan, PlanTimings)> {
    budget.validate()?;
    let load_start = Instant::now();
    let private_before = matches!(planning, Planning::Fork(_))
        .then(|| fork_workers::private_memory_mib().ok())
        .flatten();
    let mut source = match planning {
        Planning::Fork(_) => Some(on_planner_stack(|| Source::new(input))?),
        Planning::Serial => Some(Source::new(input)?),
        Planning::Estimate => None,
    };
    let mut units = match &source {
        Some(s) => {
            let groups = s
                .decls
                .iter()
                .map(|d| members(d).iter().map(|c| c.name).collect())
                .collect::<Vec<_>>();
            units(&s.meta, &s.cores, &groups, records, budget)?
        }
        None => estimate_units(input, records, budget)?,
    };
    let export_private_mib = private_before.and_then(|before| {
        fork_workers::private_memory_mib()
            .ok()
            .map(|after| after.saturating_sub(before))
    });
    let export_load = load_start.elapsed();
    let mut singleton_recording = Duration::ZERO;
    let mut oversized_cuts = Duration::ZERO;
    let mut inline_cuts = Vec::new();
    let names: HashSet<_> = units
        .iter()
        .flat_map(|u| u.entries.iter().map(|e| &e.name))
        .collect();
    ensure!(
        selection.names.iter().all(|n| names.contains(n)),
        "unknown selected name"
    );
    ensure!(
        selection.first.is_none() || selection.names.is_empty(),
        "select names or first units"
    );
    let mut a = Arena::default();
    if let Some(m) = base {
        a.read(m)?;
    }
    let basecores = a.entries.keys().map(h::to_u32s).collect::<HashSet<_>>();
    drop(a);
    if let Some(src) = &mut source {
        src.present = basecores.clone();
    }
    let names_by_core: HashMap<_, _> = units
        .iter()
        .flat_map(|u| {
            u.cores
                .iter()
                .copied()
                .zip(u.entries.iter().map(|e| e.name.clone()))
        })
        .collect();
    let missing_dependency = |imports: &[Words], available: &HashSet<Words>| {
        imports.iter().find(|c| !available.contains(*c)).map(|c| {
            format!(
                "dependency: {}",
                names_by_core
                    .get(c)
                    .cloned()
                    .unwrap_or_else(|| format!("{c:?}"))
            )
        })
    };
    let mut inventory = Inventory::default();
    if let Some(src) = &source {
        let cycles = unresolved_cycles(&src.meta);
        for (names, reason) in &src.meta.skipped.units {
            let members: Vec<_> = names.iter().map(|n| src.meta.name_string(*n)).collect();
            inventory.excluded.push(Exclusion {
                unit: members[0].clone(),
                members,
                reason: match cycles.get(&names[0]) {
                    Some(member) => format!(
                        "cyclic declaration address at {:?}",
                        src.meta.name_string(*member)
                    ),
                    _ => reason.clone(),
                },
            });
        }
    }
    let mut available = basecores.clone();
    let mut excluded = Vec::new();
    let mut assumptions = Vec::new();
    let mut selected = Vec::new();
    let mut singletons = HashMap::new();
    let mut splits = std::collections::BTreeMap::new();
    let mut singleton_worker_startup = Duration::ZERO;
    let mut workers = if let (Planning::Fork(limit), Some(src)) = (planning, &mut source) {
        Some(
            SingletonWorkers::start(
                src,
                &units,
                budget,
                selection,
                &basecores,
                limit,
                export_private_mib.unwrap_or(0),
                &mut singleton_worker_startup,
            )
            .ok_or(NoSelectionWorkers)?,
        )
    } else {
        None
    };
    let mut singleton_rows = 0u64;
    let mut progress = crate::timing::Progress::new("selection");
    let mut select_units = || -> Result<()> {
        // Select on the original export prefix. Its dependencies are earlier Lean
        // declarations; single-unit replay exposes the additional kernel imports.
        for i in 0..units.len() {
            if candidates.is_some() {
                progress.update(i, units.len(), singleton_rows);
            }
            if let Some(workers) = &mut workers {
                let speculate = selection.first.is_none_or(|first| selected.len() < first);
                measure_elapsed(&mut singleton_recording, |_| {
                    workers.advance(i, &units, speculate)
                });
            }
            let u = &units[i];
            if u.cores.iter().all(|c| basecores.contains(c)) {
                inventory.skipped.push(u.entries[0].name.clone());
                continue;
            }
            let outside = selection.first.is_some_and(|n| selected.len() >= n)
                || (!selection.names.is_empty()
                    && !u.entries.iter().any(|e| selection.names.contains(&e.name)));
            let may_split = source
                .as_ref()
                .is_some_and(|src| cut_jobs::may_split(u, src));
            let mut reason =
                u.reason
                    .clone()
                    .filter(|r| !(may_split && cut_jobs::can_retry(r, selection)))
                    .or_else(|| {
                        selection.failed.get(&u.index).map(|reason| {
                            format!("reproducible singleton K proof failure: {reason}")
                        })
                    })
                    .or_else(|| outside.then(|| "outside selection".into()))
                    .or_else(|| {
                        (mode == Mode::Strict)
                            .then(|| missing_dependency(&u.deps, &available))
                            .flatten()
                    });
            if reason.is_none() {
                if let Some(src) = &mut source {
                    let measured = measure_elapsed(&mut singleton_recording, |phase| {
                        if let Some(pool) = &mut workers {
                            if let Some(reply) = pool.record(i, &units)? {
                                return Ok(reply);
                            }
                            pool.reserve_for_coordinator(
                                recording_mib(u.work, budget.recording_limit()),
                                false,
                            );
                        }
                        Ok::<_, eyre::Report>(checked_boundary(src, &units, &[i], budget, phase))
                    })?;
                    let measured = measured.or_else(|error| {
                        if !may_split || !error.is::<BudgetLimit>() {
                            return Err(error);
                        }
                        measure_elapsed(&mut oversized_cuts, |phase| {
                            let limit = cut_jobs::row_limit(selection);
                            let mut exclusive = false;
                            if let Some(pool) = &mut workers {
                                let replied = pool.cut(i, &units, &available).and_then(|reply| {
                                    Ok(match reply {
                                        Some(CutReply::MissingImports(boundary)) => Some(Ok(boundary)),
                                        Some(CutReply::Rejected(error)) => Some(Err(error.into_report())),
                                        Some(CutReply::Finished(boundary, pieces)) => {
                                            let pieces = cut_jobs::checked_pieces(src, u, budget, pieces)?;
                                            splits.insert(u.index, pieces);
                                            Some(Ok(boundary))
                                        }
                                        None => None,
                                    })
                                });
                                match replied {
                                    Ok(Some(outcome)) => return outcome,
                                    Ok(None) => {}
                                    Err(error) => {
                                        if let Planning::Fork(workers) = planning {
                                            workers.report_for("cut", 1, &format!(
                                                "unit {}: {error:#}. Retrying the cut in the coordinator",
                                                u.index,
                                            ));
                                        }
                                        pool.note_cut_retry();
                                    }
                                }
                                exclusive = pool.reserve_for_coordinator(
                                    cut_jobs::cut_mib(u.work, limit, budget), true);
                            }
                            let mut run = || measure_elapsed_cut(phase, u.index, &mut inline_cuts, |phase| {
                                let prepared = cut_jobs::PreparedCut::record(src, u, limit)?;
                                if prepared.boundary.0.iter().all(|c| available.contains(c)) {
                                    splits.insert(u.index, prepared.split(src, u, budget, phase)?);
                                }
                                Ok(prepared.boundary)
                            });
                            if exclusive {
                                // A sole cut gets the same Rayon width as a serial plan.
                                rayon::ThreadPoolBuilder::new()
                                    .stack_size(PLANNER_STACK)
                                    .build_scoped(|thread| thread.run(), |pool| pool.install(&mut run))
                                    .unwrap_or_else(|error| {
                                        eprintln!("cannot start exclusive cut Rayon pool: {error}");
                                        run()
                                    })
                            } else {
                                run()
                            }
                        })
                    });
                    match measured {
                        Ok((imports, _)) if imports.iter().any(|c| !available.contains(c)) => {
                            reason = missing_dependency(&imports, &available);
                        }
                        Ok((imports, work)) => {
                            let u = &mut units[i];
                            u.deps.extend_from_slice(&imports);
                            u.deps.sort_unstable();
                            u.deps.dedup();
                            u.work = work;
                            singletons.insert(i, (imports, work));
                        }
                        Err(e) if declaration_refusal(&e) => {
                            reason = Some(format!("certificate: {e:#}"))
                        }
                        Err(e) => {
                            return Err(e).wrap_err_with(|| {
                                format!("planning declaration {:?}", u.entries[0].name)
                            })
                        }
                    }
                }
            }
            let u = &units[i];
            if let Some(reason) = reason {
                inventory.excluded.push(Exclusion {
                    unit: u.entries[0].name.clone(),
                    members: u.entries.iter().map(|e| e.name.clone()).collect(),
                    reason: reason.clone(),
                });
                for (e, c) in u.entries.iter().zip(&u.cores) {
                    if basecores.contains(c) {
                        continue;
                    }
                    if mode == Mode::Assume {
                        assumptions.push((e.clone(), reason.clone()));
                        available.insert(*c);
                    } else {
                        excluded.push(Refusal {
                            name: e.name.clone(),
                            address: Some(e.address),
                            reason: reason.clone(),
                        });
                    }
                }
            } else {
                inventory.covered.push(u.entries[0].name.clone());
                selected.push(i);
                singleton_rows += u.work.rows;
                available.extend(&u.cores);
            }
        }
        if candidates.is_some() {
            progress.update(units.len(), units.len(), singleton_rows);
        }
        Ok(())
    };
    if let Planning::Fork(limit) = planning {
        // Native trace measurement and cuts may use Rayon. Keep its threads
        // scoped to selection so the main thread can safely fork packing jobs.
        let result = rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .stack_size(128 << 20)
            .build_scoped(
                |thread| thread.run(),
                |pool| pool.install(&mut select_units),
            );
        match result {
            Ok(result) => result?,
            Err(error) => {
                limit.report_for(
                    "selection",
                    1,
                    &format!("cannot isolate coordinator trace threads: {error}"),
                );
                on_planner_stack(select_units)?;
            }
        }
    } else {
        select_units()?;
    }
    let (singleton_queue, mut cut_queue) =
        workers.take().map_or_else(Default::default, |mut pool| {
            measure_elapsed(&mut singleton_recording, |_| pool.stop())
        });
    cut_queue.cuts.extend(inline_cuts);
    cut_queue.cuts.sort_by_key(|cut| cut.unit);
    let mut packing_timer = PhaseTimer::start();
    let chunk_rows = selection
        .chunk_rows
        .unwrap_or_else(|| budget.rows.saturating_mul(11));
    let (chunks, used_chunk_limit) = packing_chunks::chunks(
        &selected,
        &units,
        chunk_rows,
        |i| splits.contains_key(&units[i].index),
        |i| source.is_some() && selection.isolated.contains(&units[i].index),
    );
    let packing_limit = match planning {
        Planning::Fork(limit) => Some(limit),
        _ => None,
    };
    let mut replay_base = basecores.clone();
    for (entry, _) in &assumptions {
        replay_base.insert(h::to_u32s(&entry.core()?));
    }
    let packing_chunks::Packing {
        groups,
        mut measured,
        timings: packing_chunks,
        workers: packing_workers,
        coordinator_retries: packing_coordinator_retries,
    } = packing_chunks::pack_selected(
        source.as_mut(),
        &units,
        &chunks,
        &singletons,
        budget,
        packing_limit,
        export_private_mib,
        replay_base.clone(),
        candidates,
    )?;
    let finish = || -> Result<_> {
        let replay_start = Instant::now();
        let mut replay_rerecordings = 0;
        let mut singleton_jobs = Vec::new();
        let mut before = replay_base;
        let mut needed = HashSet::new();
        let mut chosen = Vec::new();
        replay_groups(groups, |g| {
            let outputs: Vec<_> = g
                .iter()
                .flat_map(|&i| units[i].cores.iter().copied())
                .collect();
            let (boundary, staged) = measured.remove(g).unzip();
            let staged = staged.flatten();
            let mut recorded = None;
            let result: Result<MeasuredBoundary> = (|| {
                let (imports, work) = if let Some(boundary) = boundary {
                    boundary
                } else if let Some(src) = &mut source {
                    if let [i] = g {
                        singletons.remove(i).ok_or_eyre("missing replayed unit")?
                    } else {
                        replay_rerecordings += 1;
                        let replay = measure_boundary(src, &units, g, budget, &mut packing_timer)?;
                        recorded = Some(replay.certificate);
                        replay.measured
                    }
                } else {
                    let internal: HashSet<_> = outputs.iter().copied().collect();
                    let imports: BTreeSet<_> = g
                        .iter()
                        .flat_map(|&i| units[i].deps.iter().copied())
                        .filter(|c| !internal.contains(c))
                        .collect();
                    (
                        imports.into_iter().collect(),
                        g.iter()
                            .fold(Work::default(), |acc, &i| acc.plus(units[i].work)),
                    )
                };
                check_replay_imports(&imports, &before, candidates.zip(staged.as_deref()))?;
                Ok((imports, work))
            })();
            let (imports, work) = result
                .wrap_err_with(|| format!("batch starting with {}", units[g[0]].entries[0].name))?;
            if let Some(candidates) = candidates {
                candidates.note_failure((|| {
                    let key = pipeline::certificate_key(
                        imports.iter().copied(),
                        outputs.iter().copied(),
                    )?;
                    if let Some(dir) = staged {
                        candidates.publish(&dir, &key)?;
                    } else if candidates.writes_enabled() {
                        if let Some(cert) = recorded {
                            candidates.write(&key, &cert);
                        } else if let [i] = g {
                            if !splits.contains_key(&units[*i].index) {
                                singleton_jobs.push(singleton_certificates::Job {
                                    index: *i,
                                    key,
                                    imports: imports.clone(),
                                });
                            }
                        }
                    }
                    Ok(())
                })());
            }
            needed.extend(imports.iter().copied());
            before.extend(outputs);
            chosen.push(Selected {
                indices: g.iter().map(|&i| units[i].index).collect(),
                units: g
                    .iter()
                    .map(|&i| units[i].entries[0].name.clone())
                    .collect(),
                entries: g
                    .iter()
                    .flat_map(|&i| units[i].cores.iter().zip(&units[i].entries))
                    .filter(|(core, _)| !basecores.contains(*core))
                    .map(|(_, entry)| entry.clone())
                    .collect(),
                imports,
                rows: work.rows,
                estimate_mib: work.mib(),
            });
            Ok(())
        })?;
        let ordered_replay = replay_start.elapsed();
        let packing = packing_timer.elapsed();
        let assembly_start = Instant::now();
        let mut retained = Vec::new();
        for (e, reason) in assumptions {
            if needed.remove(&h::to_u32s(&e.core()?)) {
                retained.push((e, reason));
            } else {
                excluded.push(Refusal {
                    name: e.name,
                    address: Some(e.address),
                    reason,
                });
            }
        }
        let mut logical = assemble(budget, base, retained, excluded, chosen, vec![])
            .wrap_err("place ordered batches")?;
        logical.inventory = inventory;
        let mut plan =
            crate::pieces::refine(logical, splits, selection.prune_rows.unwrap_or(1 << 19))?;
        plan.chunk_rows = used_chunk_limit.then_some(chunk_rows);
        let timings = PlanTimings {
            export_load,
            singleton_recording,
            singleton_worker_recording: singleton_queue.recording,
            singleton_queue,
            singleton_worker_startup,
            cost_model_setup: source
                .as_ref()
                .map_or(Duration::ZERO, |src| src.cost_model_setup),
            packing,
            ordered_replay,
            replay_rerecordings,
            singleton_rerecordings: 0,
            singleton_rerecording: Duration::ZERO,
            singleton_worker_rerecordings: 0,
            singleton_worker_rerecording_cpu: Duration::ZERO,
            singleton_certificate_wall: Duration::ZERO,
            packing_chunks,
            packing_workers,
            packing_coordinator_retries,
            oversized_cuts,
            cut_queue,
            assembly: assembly_start.elapsed(),
            output_write: Duration::ZERO,
            certificates: Default::default(),
        };
        Ok((plan, timings, singleton_jobs))
    };
    let (plan, mut timings, singleton_jobs) = if matches!(planning, Planning::Fork(_)) {
        on_planner_pool(finish)?
    } else {
        finish()?
    };
    if let (Some(source), Some(candidates)) = (source.as_mut(), candidates) {
        let start = Instant::now();
        let recorded = singleton_certificates::record(
            source,
            &units,
            budget,
            candidates,
            &singleton_jobs,
            packing_limit.map(|limit| (limit, export_private_mib)),
        );
        timings.singleton_certificate_wall = start.elapsed();
        timings.singleton_rerecordings = recorded.coordinator_recordings;
        timings.singleton_rerecording = recorded.coordinator_time;
        timings.singleton_worker_rerecordings = recorded.worker_recordings;
        timings.singleton_worker_rerecording_cpu = recorded.worker_cpu;
    }
    Ok((plan, timings))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn internal_replay_failure_aborts_without_bisecting() {
        let mut calls = 0;
        let err = replay_groups(vec![vec![1, 2, 3]], |_| {
            calls += 1;
            eyre::bail!("reassembled declaration changed its triple")
        })
        .unwrap_err();
        assert!(!declaration_refusal(&err));
        let emitter_error = eyre!(vlean_trace::tc::KernelError::operational(
            "missing source parameter scope".into()
        ));
        assert!(!declaration_refusal(&emitter_error));
        assert_eq!(calls, 1);
    }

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
    fn greedy_uses_ready_dependencies_and_fills_remaining_space() -> Result<()> {
        // 0 depends on 3. Of 1 and 2, both ready, 1 is earlier. Once 1
        // is packed its user 4 takes priority over independent unit 2.
        // 2 cannot fit the remaining space, but 3 can, releasing 0.
        let specs: &[(u64, &[usize])] = &[(2, &[3]), (3, &[]), (8, &[]), (2, &[]), (4, &[1])];
        let word = |i: usize| [i as u32; 8];
        let mut units: Vec<_> = specs
            .iter()
            .enumerate()
            .map(|(i, &(rows, deps))| Unit {
                index: i,
                entries: vec![],
                cores: vec![word(i)],
                deps: deps.iter().map(|&d| word(d)).collect(),
                work: Work::new(rows, 0),
                reason: None,
            })
            .collect();
        let budget = Budget {
            rows: 10,
            memory_mib: 2048,
        };
        let selected: Vec<_> = (0..units.len()).collect();
        let expected = vec![vec![1, 4, 3], vec![0, 2]];
        for indices in [&selected[..], &[4, 3, 2, 1, 0][..]] {
            assert_eq!(pack(&units, indices, budget, None, None)?, expected);
        }
        units[3].deps.push(word(0));
        assert!(pack(&units, &selected, budget, None, None)
            .unwrap_err()
            .to_string()
            .contains("cycle"));
        Ok(())
    }
    #[test]
    fn measured_refill_keeps_the_checked_prefix_when_an_extension_exceeds_memory() -> Result<()> {
        let units: Vec<_> = (0..8)
            .map(|index| Unit {
                index,
                entries: vec![],
                cores: vec![[index as u32; 8]],
                deps: vec![],
                work: Work::new(4, 0),
                reason: None,
            })
            .collect();
        let ordered: Vec<_> = (0..units.len()).collect();
        let budget = Budget {
            rows: 10,
            memory_mib: 2048,
        };
        let mut rejected = 0;
        let groups = pack(
            &units,
            &ordered,
            budget,
            Some(&mut |group, _| {
                let work = Work::new(2, if group.len() >= 5 { 16000 } else { 0 });
                if !work.fits(budget) {
                    rejected += 1;
                    return Err(BudgetLimit("over memory budget".into()).into());
                }
                Ok(work)
            }),
            None,
        )?;
        assert!(rejected > 0);
        assert_eq!(groups, [vec![0, 1, 2, 3], vec![4, 5, 6, 7]]);
        Ok(())
    }

    #[test]
    fn a_failed_first_proposal_is_split_once_and_refills_end_at_a_checked_group() -> Result<()> {
        let units: Vec<_> = (0..10)
            .map(|index| Unit {
                index,
                entries: vec![],
                cores: vec![[index as u32; 8]],
                deps: vec![],
                work: Work::new(4, 0),
                reason: None,
            })
            .collect();
        let budget = Budget {
            rows: 10,
            memory_mib: 2048,
        };
        let mut failed = 0;
        let groups = pack(
            &units,
            &(0..10).collect::<Vec<_>>(),
            budget,
            Some(&mut |group, _| {
                if group == [0, 1, 2] {
                    failed += 1;
                    return Err(BudgetLimit("packed row cap".into()).into());
                }
                Ok(Work::new(7, 0))
            }),
            None,
        )?;
        assert_eq!(failed, 1);
        assert_eq!(groups, [vec![0, 1], vec![2, 3, 4, 5], vec![6, 7, 8, 9]]);
        Ok(())
    }

    #[test]
    fn failed_replay_bisects_in_admission_order_and_keeps_neighbouring_groups() -> Result<()> {
        let mut accepted = Vec::new();
        let mut available = HashSet::new();
        replay_groups(vec![vec![4, 0, 3, 1], vec![2, 5, 6]], |group| {
            // Units 4 and 0 fit individually but fail together. The second
            // half imports 0, and the neighbouring group imports 1.
            if group.contains(&4) && group.contains(&0) {
                return Err(BudgetLimit("packed replay over budget".into()).into());
            }
            if group[0] == 3 {
                assert!(available.contains(&0));
            }
            if group[0] == 2 {
                assert!(available.contains(&1));
            }
            for &unit in group {
                assert!(available.insert(unit), "unit accepted twice");
            }
            accepted.push(group.to_vec());
            Ok(())
        })?;
        assert_eq!(accepted, [vec![4], vec![0], vec![3, 1], vec![2, 5, 6]]);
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
        let stats = estimate(&src, &records, budget, Mode::Assume, None, &selection)?;
        let stats = &stats["estimates"];
        assert_eq!(stats["covered"], 1);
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
