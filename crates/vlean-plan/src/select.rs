use super::*;
use eyre::{bail, eyre, WrapErr};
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

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Budget {
    pub rows: u64,
    pub memory_mib: u64,
}
impl Budget {
    pub fn mib(self, rows: u64) -> u64 {
        // Row-only fit. Coverage records do not include padded AIR cells.
        // Reserve 0.0041 MiB/row up to 1,800 MiB for the observed padding residual.
        let margin = rows.saturating_mul(41).div_ceil(10_000).min(1800);
        1700u64
            .saturating_add(margin)
            .saturating_add(rows.saturating_mul(111).div_ceil(10000))
            .saturating_add(
                rows.saturating_sub(700826)
                    .saturating_mul(10)
                    .div_ceil(1000),
            )
    }
    pub(crate) fn validate(self) -> Result<()> {
        ensure!(
            self.rows > 0 && self.memory_mib > 0,
            "invalid proving budget"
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
            "K budget exceeds machine memory"
        );
        Ok(())
    }
    fn fits(self, rows: u64) -> bool {
        rows <= self.rows && self.mib(rows) <= self.memory_mib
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
    simple: bool,
    rows: u64,
    reason: Option<String>,
}
pub(crate) struct Source {
    cores: Vec<Words>,
    meta: Import,
    env: Env,
    next: usize,
    decls: Vec<Declaration>,
    boundary: Boundary,
}
impl Source {
    pub fn new(path: &Path) -> Result<Self> {
        let read = || File::open(path).map(BufReader::new);
        let mut s = Import::new();
        s.read(read()?)?;
        ensure!(
            s.skipped.unresolved.is_empty(),
            "unresolved declaration address in export: {:?}",
            s.skipped.unresolved.first()
        );
        let cores = (0..s.decls.len())
            .map(|i| h::to_u32s(&s.core(i as u32)))
            .collect();
        let mut meta = Import::new();
        meta.decls = std::mem::take(&mut s.decls);
        meta.names = std::mem::take(&mut s.names);
        meta.axiom_sets = std::mem::take(&mut s.axiom_sets);
        meta.blocks = std::mem::take(&mut s.blocks);
        drop(s);
        let (env, decls) = env::load(read()?).map_err(eyre::Report::msg)?;
        let boundary = Boundary::from_export(&env, &decls, &mut meta)?;
        ensure!(
            env.consts.is_empty(),
            "expected export with empty initial environment"
        );
        Ok(Self {
            next: 0,
            cores,
            meta,
            env,
            decls,
            boundary,
        })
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
    pub fn emit(&mut self, indices: &[usize]) -> Result<vlean_cert::Certificate> {
        ensure!(
            indices.last().is_some_and(|&i| i < self.decls.len())
                && indices.windows(2).all(|p| p[0] < p[1]),
            "batch input order"
        );
        self.prefix(indices[0]);
        let cp = self.env.store.checkpoint();
        let result = (|| {
            if indices.len() == 1 {
                return certificate::emit_unit(
                    &mut self.env,
                    &mut self.boundary,
                    &self.decls[indices[0]],
                    1 << 24,
                )
                .map_err(|(e, _)| eyre!(e));
            }
            let mut batch = certificate::Batch::new(Boundary::from_export(
                &self.env,
                &self.decls,
                &mut self.meta,
            )?);
            for &i in indices {
                self.prefix(i);
                let Declaration::Simple(c) = &self.decls[i] else {
                    bail!("inductive unit needs a separate batch")
                };
                batch.admit(&mut self.env, c.clone())?;
                self.next = i + 1;
            }
            Ok(batch.materialize(&self.env)?)
        })();
        self.env.store.rollback(cp);
        if result.is_err() {
            self.env.consts.clear();
            self.env.quot_initialized = false;
            self.next = 0
        } else {
            self.next = indices[0];
            self.prefix(indices.last().unwrap() + 1)
        }
        result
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
            let mut axs = s.axiom_sets[d.axioms as usize]
                .iter()
                .map(|&i| h::to_u32s(&s.decls[i as usize].address))
                .collect::<Vec<_>>();
            axs.sort_unstable();
            entries.push(Entry {
                name: s.name_string(*c),
                address: h::to_u32s(&d.address),
                info: h::to_u32s(&d.info),
                axioms: axs,
            });
            deps.extend(d.deps.iter().map(|&j| cores[j as usize]));
            ids.push(cores[i]);
        }
        if entries.is_empty() {
            continue;
        }
        for id in &ids {
            deps.remove(id);
        }
        let rec = records.get(
            &entries[0].name,
            index,
            counts.get(&entries[0].name) == Some(&1),
        );
        let rows = rec.and_then(|r| r.rule_rows).unwrap_or(0);
        let reason = match rec {
            None => Some("uncovered".into()),
            Some(r) if r.members.iter().ne(entries.iter().map(|x| &x.name)) => {
                Some("measurement members differ".into())
            }
            Some(r) if r.class != "ok" => Some(r.class.clone()),
            _ if rows == 0 => Some("missing row count".into()),
            _ if !budget.fits(rows) => Some("over budget".into()),
            _ => None,
        };
        units.push(Unit {
            index,
            simple: s.decls[indices[&d[0]]].block.is_none(),
            entries,
            cores: ids,
            deps: deps.into_iter().collect(),
            rows,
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

// Order batches by their external edges. Splitting a conflicting grouping restores the
// dependency order of individual units, including implicit checker imports.
fn order(edges: &[BTreeSet<usize>]) -> (Vec<usize>, Vec<usize>) {
    let mut live = edges.iter().map(BTreeSet::len).collect::<Vec<_>>();
    let mut users = vec![vec![]; edges.len()];
    for (i, ds) in edges.iter().enumerate() {
        for &d in ds {
            users[d].push(i)
        }
    }
    let mut ready = (0..edges.len())
        .filter(|&i| live[i] == 0)
        .collect::<BTreeSet<_>>();
    let mut out = vec![];
    while let Some(i) = ready.pop_first() {
        out.push(i);
        for &u in &users[i] {
            live[u] -= 1;
            if live[u] == 0 {
                ready.insert(u);
            }
        }
    }
    (out, (0..edges.len()).filter(|&i| live[i] != 0).collect())
}

fn split_groups(
    groups: &mut Vec<Vec<usize>>,
    conflicts: &[usize],
    units: &[Unit],
    log: &mut Vec<Vec<String>>,
) -> Result<()> {
    let split = conflicts
        .iter()
        .copied()
        .filter(|&i| groups[i].len() > 1)
        .collect::<HashSet<_>>();
    ensure!(
        !split.is_empty(),
        "cycle between indivisible admission units: {conflicts:?}"
    );
    *groups = std::mem::take(groups)
        .into_iter()
        .enumerate()
        .flat_map(|(i, g)| {
            if split.contains(&i) {
                log.push(
                    g.iter()
                        .map(|&u| units[u].entries[0].name.clone())
                        .collect(),
                );
                g.into_iter().map(|u| vec![u]).collect()
            } else {
                vec![g]
            }
        })
        .collect();
    Ok(())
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
    let mut stats = plan.statistics()?;
    let seconds: f64 = plan
        .nodes
        .iter()
        .map(|n| {
            if n.batch.is_some() {
                54.34 + 30.0
            } else {
                match (n.layer, n.children.len()) {
                    (1, 1) => 17.814,
                    (1, _) => 28.585,
                    (_, 1) => 11.227,
                    _ if plan.nodes[n.children[0]].layer == 1 => 16.745,
                    _ => 14.212,
                }
            }
        })
        .sum();
    stats["total_proving_seconds"] = serde_json::json!(seconds);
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
    let units = match &source {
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
    let mut reasons = vec![None; units.len()];
    let mut cached: HashMap<Vec<usize>, (Vec<Words>, u64)> = HashMap::new();
    let mut cycles = vec![];
    loop {
        let mut available = basecores.clone();
        let mut excluded = vec![];
        let mut assumptions = vec![];
        let mut groups: Vec<Vec<usize>> = vec![];
        let mut rows = 0;
        let mut count = 0;
        for (i, u) in units.iter().enumerate() {
            if u.cores.iter().all(|c| basecores.contains(c)) {
                continue;
            }
            let dependency = u.deps.iter().any(|d| !available.contains(d));
            let outside = selection.first.is_some_and(|n| count >= n)
                || (!selection.names.is_empty()
                    && !u.entries.iter().any(|e| selection.names.contains(&e.name)));
            let reason = u
                .reason
                .as_ref()
                .or(reasons[i].as_ref())
                .cloned()
                .or_else(|| outside.then(|| "outside selection".into()))
                .or_else(|| (mode == Mode::Strict && dependency).then(|| "dependency".into()));
            if let Some(reason) = reason {
                for (e, c) in u.entries.iter().zip(&u.cores) {
                    if basecores.contains(c) {
                        continue;
                    }
                    if mode == Mode::Strict {
                        excluded.push(Refusal {
                            name: e.name.clone(),
                            address: Some(e.address),
                            reason: reason.clone(),
                        })
                    } else {
                        assumptions.push((e.clone(), reason.clone()));
                        available.insert(*c);
                    }
                }
                continue;
            }
            count += 1;
            let multi = u.simple;
            if groups
                .last()
                .is_none_or(|g| !multi || !units[g[0]].simple || !budget.fits(rows + u.rows))
            {
                groups.push(vec![]);
                rows = 0
            }
            groups.last_mut().unwrap().push(i);
            rows += u.rows;
            available.extend(&u.cores);
        }
        let mut restart = false;
        loop {
            let mut providers = HashMap::new();
            for (i, g) in groups.iter().enumerate() {
                for &u in g {
                    for &c in &units[u].cores {
                        providers.insert(c, i);
                    }
                }
            }
            let mut edges = vec![BTreeSet::new(); groups.len()];
            let mut splits = vec![];
            for (i, g) in groups.iter().enumerate() {
                if !cached.contains_key(g) {
                    let indices = g.iter().map(|&u| units[u].index).collect::<Vec<_>>();
                    let expected = g
                        .iter()
                        .flat_map(|&u| units[u].cores.iter().copied())
                        .collect::<Vec<_>>();
                    let result = (|| {
                        if estimate_only {
                            let deps: BTreeSet<_> = g
                                .iter()
                                .flat_map(|&u| units[u].deps.iter().copied())
                                .filter(|c| providers.get(c) != Some(&i))
                                .collect();
                            return Ok((
                                deps.into_iter().collect(),
                                g.iter().map(|&u| units[u].rows).sum(),
                            ));
                        }
                        let cert = source
                            .as_mut()
                            .ok_or_eyre("missing certificate source")?
                            .emit(&indices)?;
                        let b = vlean_refcheck::check(&cert)?;
                        ensure!(
                            b.exports.iter().map(core).eq(expected),
                            "export differs from plan"
                        );
                        let rows = cert.rules.len() as u64;
                        ensure!(budget.fits(rows), "over budget");
                        Ok::<_, eyre::Report>((b.imports.iter().map(core).collect(), rows))
                    })();
                    match result {
                        Ok(v) => {
                            cached.insert(g.clone(), v);
                        }
                        Err(e) if g.len() == 1 => {
                            reasons[g[0]] = Some(format!("certificate: {e}"));
                            restart = true;
                            break;
                        }
                        Err(_) => {
                            splits.push(i);
                            continue;
                        }
                    }
                }
                for c in &cached[g].0 {
                    if let Some(&j) = providers.get(c) {
                        edges[i].insert(j);
                    } else if !available.contains(c) {
                        if g.len() > 1 {
                            splits.push(i)
                        } else {
                            reasons[g[0]] = Some("dependency".into());
                            restart = true
                        }
                        break;
                    }
                }
            }
            if restart {
                break;
            }
            if !splits.is_empty() {
                split_groups(&mut groups, &splits, &units, &mut vec![])?;
                continue;
            }
            let (sorted, blocked) = order(&edges);
            if !blocked.is_empty() {
                split_groups(&mut groups, &blocked, &units, &mut cycles)?;
                continue;
            }
            let mut needed: HashSet<_> = groups
                .iter()
                .flat_map(|g| cached[g].0.iter().copied())
                .filter(|c| !providers.contains_key(c) && !basecores.contains(c))
                .collect();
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
            ensure!(needed.is_empty(), "missing external premise");
            let chosen = sorted
                .into_iter()
                .map(|i| {
                    let g = &groups[i];
                    let (imports, rows) = cached.remove(g).unwrap();
                    Selected {
                        indices: g.iter().map(|&u| units[u].index).collect(),
                        units: g
                            .iter()
                            .map(|&u| units[u].entries[0].name.clone())
                            .collect(),
                        entries: g
                            .iter()
                            .flat_map(|&u| units[u].entries.iter().cloned())
                            .collect(),
                        imports,
                        rows,
                    }
                })
                .collect();
            return assemble(budget, base, retained, excluded, chosen, cycles)
                .wrap_err("place ordered batches");
        }
    }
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
        assert!(budget.mib(437_979) >= 8357);
        assert!(!budget.fits(700_826));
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
            });
        }
        assert_eq!(coverage.get("A.B", 1, false).unwrap().rule_rows, Some(3));
        assert_eq!(coverage.get("A.B", 7, false).unwrap().rule_rows, Some(9));
        assert!(coverage.get("A.B", 2, false).is_none());
        assert_eq!(coverage.get("A.B", 2, true).unwrap().rule_rows, Some(6));
        Ok(())
    }
    #[test]
    fn split_cycle_restores_unit_dependency_order() -> Result<()> {
        // Group {A,C} depends on B through C; B depends on A.
        let ds = [vec![], vec![0usize], vec![1]];
        let units = (0..3)
            .map(|i| Unit {
                index: i,
                entries: vec![Entry {
                    name: i.to_string(),
                    address: [0; 8],
                    info: [0; 8],
                    axioms: vec![],
                }],
                cores: vec![],
                deps: vec![],
                simple: true,
                rows: 1,
                reason: None,
            })
            .collect::<Vec<_>>();
        let mut groups = vec![vec![0, 2], vec![1]];
        let edges = |groups: &[Vec<usize>]| {
            groups
                .iter()
                .enumerate()
                .map(|(i, g)| {
                    g.iter()
                        .flat_map(|&u| &ds[u])
                        .map(|v| groups.iter().position(|g| g.contains(v)).unwrap())
                        .filter(|&j| i != j)
                        .collect()
                })
                .collect::<Vec<_>>()
        };
        let (_, blocked) = order(&edges(&groups));
        assert_eq!(blocked, vec![0, 1]);
        let mut log = vec![];
        split_groups(&mut groups, &blocked, &units, &mut log)?;
        let (seq, remaining) = order(&edges(&groups));
        assert!(remaining.is_empty());
        assert_eq!(
            seq.iter()
                .flat_map(|&i| &groups[i])
                .copied()
                .collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
        assert_eq!(log, [["0", "2"]]);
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
            first: None,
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
        assert_eq!(stats["estimates"]["covered"], 1);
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
            .any(|e| e.name == "useAxiom" && e.reason == "dependency"));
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
