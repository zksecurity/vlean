use super::*;
use eyre::{eyre, WrapErr};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    fs::File,
    io::{BufRead, BufReader},
    path::{Path, PathBuf},
};
use vlean_import::Import;
use vlean_trace::{
    certificate::{self, Boundary},
    env::{self, ConstInfo, Declaration, Env},
};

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
        || error
            .downcast_ref::<vlean_trace::tc::KernelError>()
            .is_some_and(|e| e.refusal().uncovered())
}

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

#[derive(Clone, Copy, Default)]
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
        let read = || File::open(path).map(BufReader::new);
        let mut s = Import::new();
        s.read(read()?)?;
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
        let (env, mut decls) = env::load(read()?).map_err(eyre::Report::msg)?;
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
        })
    }
    // A small rule/store count can still generate a large structural trace.
    fn costs(&mut self) -> &crate::cut::KernelCosts {
        self.costs.get_or_insert_with(crate::cut::KernelCosts::new)
    }
    fn prefix(&mut self, index: usize) {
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
        if line.trim().is_empty() {
            continue;
        }
        meta.line(&line)?;
        let row = vlean_import::parse_line(&line)?;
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
) -> Result<Vec<Vec<usize>>> {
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
                        eprintln!("rejected packed trial of {} units: {error:#}", batch.len());
                        if shorter > split {
                            match probe(&batch[..shorter], confirmed) {
                                Ok(_) => split = shorter,
                                Err(err) if !declaration_refusal(&err) => return Err(err),
                                Err(err) => {
                                    eprintln!("rejected shorter trial of {shorter} units: {err:#}")
                                }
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

// A bisected half may start at the same unit as a previously measured parent.
fn replay_boundary(
    measured: &mut HashMap<Vec<usize>, MeasuredBoundary>,
    group: &[usize],
    replay: impl FnOnce() -> Result<MeasuredBoundary>,
) -> Result<MeasuredBoundary> {
    measured.remove(group).map_or_else(replay, Ok)
}

fn checked_boundary(
    source: &mut Source,
    units: &[Unit],
    group: &[usize],
    budget: Budget,
) -> Result<MeasuredBoundary> {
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
    budget.check_padded(source.costs().measure(&cert)?.padded_cells)?;
    Ok((checked.imports.iter().map(core).collect(), work))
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
    select(input, records, budget, mode, base, selection, false)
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
    let plan = select(input, records, budget, mode, base, selection, true)?;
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

fn select(
    input: &Path,
    records: &Coverage,
    budget: Budget,
    mode: Mode,
    base: Option<&Manifest>,
    selection: &Selection,
    estimate_only: bool,
) -> Result<Plan> {
    budget.validate()?;
    let mut source = (!estimate_only).then(|| Source::new(input)).transpose()?;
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
        // The importer records the first unresolved edge for each skipped unit.
        // Follow those edges, including references to individual block members.
        let mut edges = HashMap::new();
        let unresolved: HashMap<_, _> = src.meta.skipped.unresolved.iter().copied().collect();
        for (members, _) in &src.meta.skipped.units {
            if let Some(&dep) = unresolved.get(&members[0]).filter(|&&dep| dep != 0) {
                edges.extend(members.iter().map(|&member| (member, dep)));
            }
        }
        let mut causes = HashMap::new();
        for &(_, start) in &src.meta.skipped.unresolved {
            if causes.contains_key(&start) {
                continue;
            }
            let mut path = HashSet::new();
            let mut at = start;
            let cause = loop {
                if let Some(&known) = causes.get(&at) {
                    break known;
                }
                let Some(&next) = edges.get(&at) else {
                    break None;
                };
                if !path.insert(at) {
                    break Some(at);
                }
                at = next;
            };
            causes.extend(path.into_iter().map(|member| (member, cause)));
        }
        for (names, reason) in &src.meta.skipped.units {
            let members: Vec<_> = names.iter().map(|n| src.meta.name_string(*n)).collect();
            inventory.excluded.push(Exclusion {
                unit: members[0].clone(),
                members,
                reason: match causes.get(&names[0]) {
                    Some(Some(member)) => format!(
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
    // Select on the original export prefix. Its dependencies are earlier Lean
    // declarations; single-unit replay exposes the additional kernel imports.
    for i in 0..units.len() {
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
            .is_some_and(|s| matches!(s.decls[u.index], Declaration::Simple(_)));
        let mut reason = u
            .reason
            .clone()
            .filter(|r| {
                !(may_split
                    && (r.starts_with("row budget exceeded")
                        || r.starts_with("memory budget exceeded")
                        || (selection.record_rows.is_some() && r == "resource-limit")))
            })
            .or_else(|| {
                selection
                    .failed
                    .get(&u.index)
                    .map(|reason| format!("reproducible singleton K proof failure: {reason}"))
            })
            .or_else(|| outside.then(|| "outside selection".into()))
            .or_else(|| {
                (mode == Mode::Strict)
                    .then(|| missing_dependency(&u.deps, &available))
                    .flatten()
            });
        if reason.is_none() {
            if let Some(src) = &mut source {
                let measured = checked_boundary(src, &units, &[i], budget).or_else(|err| {
                    if !may_split
                        || !err.is::<BudgetLimit>()
                    {
                        return Err(err);
                    }
                    let limit = selection.record_rows.unwrap_or(1_048_576).min(1 << 24);
                    let cert = src.emit(&[u.index], limit).map_err(|e| {
                        if e.is::<BudgetLimit>() {
                            BudgetLimit(format!("whole derivation of {} exceeded the recording limit of {limit} rule rows before cutting", u.entries[0].name)).into()
                        } else {
                            e
                        }
                    })?;
                    let checked = vlean_refcheck::check(&cert)?;
                    src.check_exports(&[u.index], checked.exports.iter().map(core))?;
                    let imports = checked.imports.iter().map(core).collect::<Vec<_>>();
                    if imports.iter().all(|k| available.contains(k)) {
                        let pieces = crate::cut::split(
                            &cert,
                            budget,
                            src.costs(),
                        )?;
                        let inputs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
                        let glued =
                            crate::cut::glue(&inputs).wrap_err("reassembling cut declaration")?;
                        let replay = vlean_refcheck::check(&glued)
                            .wrap_err("replaying reassembled declaration")?;
                        ensure!(
                            replay.exports == checked.exports,
                            "reassembled declaration changed its triple"
                        );
                        src.check_exports(&[u.index], replay.exports.iter().map(core))?;
                        splits.insert(u.index, pieces);
                    }
                    Ok((
                        imports,
                        Work::new(
                            cert.rules.len() as u64,
                            cert.stores.expressions.rows.len() as u64,
                        ),
                    ))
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
            available.extend(&u.cores);
        }
    }
    // Keep only the last successful measurement for each starting unit. Speculative
    // extensions neither publish imports nor consume a singleton's checked result.
    let mut measured = HashMap::new();
    let groups = if let Some(src) = source.as_mut() {
        let mut probe = |proposal: &[usize], confirmed: usize| {
            let mut ordered = proposal.to_vec();
            ordered.sort_unstable();
            let group = ordered.as_slice();
            let boundary = if let [i] = group {
                singletons
                    .get(i)
                    .ok_or_eyre("missing replayed unit")?
                    .clone()
            } else {
                checked_boundary(src, &units, group, budget)?
            };
            let work = boundary.1;
            if confirmed != 0 {
                let mut previous = proposal[..confirmed].to_vec();
                previous.sort_unstable();
                measured.remove(&previous);
            }
            measured.insert(group.to_vec(), boundary);
            Ok(work)
        };
        let mut groups = vec![];
        for range in selected.chunk_by(|a, b| {
            [a, b].iter().all(|i| {
                !splits.contains_key(&units[**i].index)
                    && !selection.isolated.contains(&units[**i].index)
            })
        }) {
            if range.len() == 1 && splits.contains_key(&units[range[0]].index) {
                groups.push(range.to_vec());
            } else {
                groups.extend(pack(&units, range, budget, Some(&mut probe))?);
            }
        }
        for group in &mut groups {
            group.sort_unstable();
        }
        groups
    } else {
        pack(&units, &selected, budget, None)?
    };
    let mut before = basecores.clone();
    for (e, _) in &assumptions {
        before.insert(h::to_u32s(&e.core()?));
    }
    let mut needed = HashSet::new();
    let mut chosen = Vec::new();
    replay_groups(groups, |g| {
        let outputs: Vec<_> = g
            .iter()
            .flat_map(|&i| units[i].cores.iter().copied())
            .collect();
        let result = if let Some(src) = &mut source {
            replay_boundary(&mut measured, g, || {
                if let [i] = g {
                    singletons.remove(i).ok_or_eyre("missing replayed unit")
                } else {
                    checked_boundary(src, &units, g, budget)
                }
            })
        } else {
            let internal: HashSet<_> = outputs.iter().copied().collect();
            let imports: BTreeSet<_> = g
                .iter()
                .flat_map(|&i| units[i].deps.iter().copied())
                .filter(|c| !internal.contains(c))
                .collect();
            Ok((
                imports.into_iter().collect(),
                g.iter()
                    .fold(Work::default(), |acc, &i| acc.plus(units[i].work)),
            ))
        };
        let result = result.and_then(|(imports, rows)| {
            ensure!(
                imports.iter().all(|c| before.contains(c)),
                "unavailable external import"
            );
            Ok((imports, rows))
        });
        let (imports, work) = result
            .wrap_err_with(|| format!("batch starting with {}", units[g[0]].entries[0].name))?;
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
                .map(|(_, e)| e.clone())
                .collect(),
            imports,
            rows: work.rows,
            estimate_mib: work.mib(),
        });
        Ok(())
    })?;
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
    crate::pieces::refine(logical, splits, selection.prune_rows.unwrap_or(1 << 19))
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
            assert_eq!(pack(&units, indices, budget, None)?, expected);
        }
        units[3].deps.push(word(0));
        assert!(pack(&units, &selected, budget, None)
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
