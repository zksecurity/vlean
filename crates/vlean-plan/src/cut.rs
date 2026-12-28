//! Post-hoc partitioning of a checked ordinary admission. All returned pieces are replayed.
mod glue;
mod partition;
pub use partition::partition;
mod spool;
mod stores;
use crate::{Budget, Words};
use eyre::{ensure, Result, WrapErr};
pub(crate) use glue::assemble_glued;
pub use glue::glue;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeCharacteristicRing;
use serde::{Deserialize, Serialize};
pub(crate) use spool::PieceSpool;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap},
};
use vlean_cert::{Certificate, ExportEntry, Field, ImportEntry, MixedBoundary, SlotRole};
use vlean_prove::KernelTraces;
use vlean_refcheck::{
    dependencies::{self, RowDependencies},
    CheckedBatch,
};

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cost {
    pub rows: u64,
    pub padded_cells: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub gkr_leaves: u64,
    /// LogUp interaction slots (`KernelShape::interaction_slots`); 0 when not measured.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub interaction_slots: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub max_air_height: u64,
    /// Allocation in tables with padded height at most 16 (includes live rows).
    #[serde(default)]
    pub small_table_cells: u64,
    /// Cells on inactive rows of small standalone specs and selector groups.
    #[serde(default)]
    pub small_padding_cells: u64,
    pub openings: u64,
    pub open_hashes: u64,
    #[serde(default)]
    pub open_nodes: u64,
    /// Closed leaf digest lookups from distinct open-expression rows.
    #[serde(default)]
    pub closed_bridges: u64,
    pub closed_hashes: u64,
    /// Declaration axiom accounting, including ordinary store attributes.
    pub axiom_tables: u64,
    pub poseidon: u64,
}

fn is_zero(x: &u64) -> bool {
    *x == 0
}

/// Exact trace shape for memory estimates and cut scoring.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KernelShape {
    pub padded_cells: u64,
    pub gkr_leaves: u64,
    /// Every AIR's interaction count times its height raised to `2^l_skip`: the sum that the
    /// verifying key's trace-height constraint bounds (`Budget::INTERACTION_BOUND`). 0 in a plan
    /// or recording made before it was measured.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub interaction_slots: u64,
    #[serde(default, skip_serializing_if = "is_zero")]
    pub max_air_height: u64,
}

impl KernelShape {
    /// Compare cells and leaves, plus any fields measured by the planner.
    pub(crate) fn matches(&self, measured: &KernelShape) -> bool {
        self.padded_cells == measured.padded_cells
            && self.gkr_leaves == measured.gkr_leaves
            && (self.interaction_slots == 0 || self.interaction_slots == measured.interaction_slots)
            && (self.max_air_height == 0 || self.max_air_height == measured.max_air_height)
    }
}

impl Cost {
    pub(crate) fn check_memory_and_interactions(&self, budget: Budget) -> Result<()> {
        match self.shape() {
            Some(shape) => budget.check_shape(shape),
            None => budget.check_padded(self.padded_cells),
        }
    }

    pub(crate) fn shape(&self) -> Option<KernelShape> {
        (self.gkr_leaves != 0).then_some(KernelShape {
            padded_cells: self.padded_cells,
            gkr_leaves: self.gkr_leaves,
            interaction_slots: self.interaction_slots,
            max_air_height: self.max_air_height,
        })
    }
}

pub(crate) fn kernel_shape(
    vk: &vlean_join::Vk,
    traces: &vlean_prove::kernel::interactions::Traces,
) -> KernelShape {
    let min_height = 1u64 << vk.inner.params.l_skip;
    let mut padded_cells = 0;
    let mut interactions = 0;
    let mut max_air_height = 0;
    for (air, trace) in traces.iter().enumerate() {
        let Some(trace) = trace else { continue };
        let cells = trace.matrix.values.len() as u64;
        let height = cells / trace.matrix.width as u64;
        max_air_height = max_air_height.max(height);
        let ports = vk.inner.per_air[air]
            .symbolic_constraints
            .interactions
            .len() as u64;
        padded_cells += cells;
        interactions += ports * height.max(min_height);
    }
    // The pinned backend reserves a leaf beyond the last interaction.
    let gkr_leaves = (interactions + 1).next_power_of_two().max(min_height);
    KernelShape {
        padded_cells,
        gkr_leaves,
        interaction_slots: interactions,
        max_air_height,
    }
}

pub struct KernelCosts {
    circuit: vlean_circuit::KernelCircuit,
    vk: vlean_join::Vk,
}

impl Default for KernelCosts {
    fn default() -> Self {
        Self::new()
    }
}

impl KernelCosts {
    pub fn new() -> Self {
        let circuit = vlean_circuit::KernelCircuit::new();
        let (_, vk) = circuit.keygen(&vlean_circuit::Engine::new(
            app_params_with_100_bits_security(Budget::MAX_AIR_LOG_HEIGHT),
        ));
        Self { circuit, vk }
    }
    pub(crate) fn verifier_pin(&self) -> crate::Words {
        vlean_hash::to_u32s(&self.vk.pre_hash)
    }

    pub(crate) fn shape_owned(&self, certificate: Certificate) -> Result<KernelShape> {
        let (padded_cells, gkr_leaves, interaction_slots, max_air_height) = self
            .circuit
            .measure_shape_with_height_owned(certificate, &self.vk)?;
        Ok(KernelShape {
            padded_cells,
            gkr_leaves,
            interaction_slots,
            max_air_height,
        })
    }

    pub fn measure(&self, c: &Certificate) -> Result<Cost> {
        self.measure_from(Cow::Borrowed(c))
    }

    // Search consumes trial certificates and borrows only the pieces it
    // will keep. A trial needs the exact padded shape, but no trace cells
    // or diagnostic breakdown. Final pieces always get the full Cost.
    fn search_cost(&self, certificate: Cow<'_, Certificate>) -> Result<Cost> {
        let Cow::Owned(certificate) = certificate else {
            return self.measure_from(certificate);
        };
        let rows = certificate.rules.len() as u64;
        let shape = self.shape_owned(certificate)?;
        Ok(Cost {
            rows,
            padded_cells: shape.padded_cells,
            gkr_leaves: shape.gkr_leaves,
            interaction_slots: shape.interaction_slots,
            max_air_height: shape.max_air_height,
            ..Cost::default()
        })
    }

    fn measure_from(&self, certificate: Cow<'_, Certificate>) -> Result<Cost> {
        let rows = certificate.rules.len() as u64;
        let traces = match certificate {
            Cow::Borrowed(cert) => self.circuit.traces(cert, &self.vk),
            Cow::Owned(cert) => self.circuit.traces_owned(cert, &self.vk),
        }?;
        let shape = kernel_shape(&self.vk, &traces);
        let mut cost = Cost {
            rows,
            padded_cells: shape.padded_cells,
            gkr_leaves: shape.gkr_leaves,
            interaction_slots: shape.interaction_slots,
            max_air_height: shape.max_air_height,
            ..Default::default()
        };
        for (i, t) in traces.iter().enumerate() {
            let Some(t) = t else { continue };
            let name = self.circuit.air_name(i).unwrap();
            let cells = t.matrix.values.len() as u64;
            if t.matrix.values.len() / t.matrix.width <= 16 {
                cost.small_table_cells += cells;
                if !matches!(name, "range16" | "range12" | "poseidon2") {
                    // Every standalone Spec puts valid in column 0. Groups
                    // put each member's valid in the leading selector columns.
                    let selectors = self.circuit.group_members(i).map_or(1, |m| m.len());
                    let padding = t
                        .matrix
                        .values
                        .chunks_exact(t.matrix.width)
                        .filter(|row| row[..selectors].iter().all(|v| *v == vlean_hash::F::ZERO))
                        .count();
                    cost.small_padding_cells += (padding * t.matrix.width) as u64;
                }
            }
            if name.starts_with("judgment-") {
                cost.openings += cells;
            } else if let Some(kind) = name.strip_prefix("open-expression-") {
                cost.open_hashes += cells;
                let live = t
                    .matrix
                    .values
                    .chunks_exact(t.matrix.width)
                    .filter(|r| r[0] == vlean_hash::F::ONE)
                    .count() as u64;
                cost.open_nodes += live;
                if matches!(kind, "0" | "2" | "9" | "10") {
                    cost.closed_bridges += live;
                }
            } else if name.starts_with("axiom-") {
                cost.axiom_tables += cells;
            } else if name == "poseidon2" {
                cost.poseidon += cells;
            } else if name.starts_with("digest-expression-")
                || name.starts_with("digest-level-")
                || name.starts_with("interface-")
                || name == vlean_cert::inductive::interfaces::CLAIM
            {
                cost.closed_hashes += cells;
            }
        }
        Ok(cost)
    }
}

pub struct Piece {
    pub certificate: Certificate,
    pub checked: CheckedBatch,
    pub cost: Cost,
}
/// Cross-piece declaration binding is stronger than per-piece replay.
pub fn check_import_agreement<'a>(certs: impl IntoIterator<Item = &'a Certificate>) -> Result<()> {
    let mut prior = HashMap::new();
    for c in certs {
        for i in c.declaration_imports() {
            let pair = (i.info, i.axioms);
            ensure!(
                prior.insert(i.address, pair).is_none_or(|old| old == pair),
                "split pieces import different cores for address {:?}",
                i.address
            );
        }
    }
    Ok(())
}

/// A mergeable cardinality sketch used only to choose candidates for exact measurement.
#[derive(Copy, Clone, Default)]
struct Sketch([u8; 32]);

impl Sketch {
    fn singleton(id: u64) -> Self {
        let mut h = id.wrapping_add(0x9e3779b97f4a7c15);
        h = (h ^ (h >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        h = (h ^ (h >> 27)).wrapping_mul(0x94d049bb133111eb);
        h ^= h >> 31;
        let mut s = Self::default();
        s.0[(h & 31) as usize] = (h | 31).leading_zeros() as u8 + 1;
        s
    }

    fn include(&mut self, other: &Self) {
        for (r, child) in self.0.iter_mut().zip(other.0) {
            *r = (*r).max(child);
        }
    }

    fn inverse_sum(&self) -> f64 {
        self.0.iter().map(|&r| 2f64.powi(-i32::from(r))).sum()
    }
}

struct Derivation<'a> {
    source: Cow<'a, Certificate>,
    graph: Vec<RowDependencies>,
    admitted: usize,
    published: BTreeMap<usize, Words>,
}

impl Derivation<'_> {
    fn release_unreachable(&mut self, remaining: &BTreeSet<usize>) {
        let Cow::Owned(source) = &mut self.source else {
            return;
        };
        // Publishing a provider only removes paths from the admission's
        // remaining closure. Every future candidate is a subset of that
        // closure. Keep row indices, ranks and judgments for junctions, but
        // release the payloads and edges of rows we cannot materialize again.
        let mut live = remaining.iter().copied().peekable();
        for (i, (rule, edges)) in source.rules.iter_mut().zip(&mut self.graph).enumerate() {
            if live.next_if_eq(&i).is_some() {
                continue;
            }
            rule.fields = BTreeMap::new();
            edges.premises = Vec::new();
            edges.assumptions = Vec::new();
        }
        if source.rules.len() >= 250_000 {
            trim_heap();
        }
    }

    fn region(&self, root: usize) -> BTreeSet<usize> {
        let mut stack = vec![root];
        let mut region = BTreeSet::new();
        while let Some(i) = stack.pop() {
            if self.published.contains_key(&i) || !region.insert(i) {
                continue;
            }
            stack.extend(self.graph[i].premises.iter().map(|e| e.provider));
        }
        region
    }
    // Most trial consumers are too large to materialize. Count reachable
    // rows in linear time without inserting each one in an ordered set.
    // Each trial gets a fresh nonzero stamp, so no reset pass is needed.
    fn region_size(&self, root: usize, marks: &mut [usize], stamp: usize) -> usize {
        let mut stack = vec![root];
        let mut size = 0;
        while let Some(i) = stack.pop() {
            if marks[i] == stamp || self.published.contains_key(&i) {
                continue;
            }
            marks[i] = stamp;
            size += 1;
            stack.extend(self.graph[i].premises.iter().map(|e| e.provider));
        }
        size
    }

    /// Count rows that must disappear with a provider because they have a
    /// single surviving consumer. Shared subgraphs are charged conservatively.
    fn exclusive_sizes(&self, region: &BTreeSet<usize>) -> Vec<usize> {
        let n = self.graph.len();
        let mut parent = vec![None; n];
        for &consumer in region {
            for edge in &self.graph[consumer].premises {
                if self.published.contains_key(&edge.provider) {
                    continue;
                }
                let owner = &mut parent[edge.provider];
                if *owner != Some(consumer) {
                    *owner = Some(if owner.is_some() { n } else { consumer });
                }
            }
        }
        let mut children = vec![0usize; n];
        for &i in region {
            if let Some(p) = parent[i].filter(|&p| p < n) {
                children[p] += 1;
            }
        }
        let mut leaves: Vec<_> = region
            .iter()
            .copied()
            .filter(|&i| children[i] == 0)
            .collect();
        let mut sizes = vec![1; n];
        while let Some(i) = leaves.pop() {
            if let Some(p) = parent[i].filter(|&p| p < n) {
                sizes[p] += sizes[i];
                children[p] -= 1;
                if children[p] == 0 {
                    leaves.push(p);
                }
            }
        }
        sizes
    }
    /// Approximate inclusive cone cardinalities with a unionable 32-register
    /// HyperLogLog sketch. Only the shortlist uses these estimates. Each
    /// selected cone is still materialized, replayed and charged at actual cost.
    fn cone_sizes(&self) -> Vec<usize> {
        let mut stack = vec![(self.admitted, false)];
        let mut seen = vec![false; self.graph.len()];
        let mut registers = vec![Sketch::default(); self.graph.len()];
        let mut sizes = vec![0; self.graph.len()];
        while let Some((i, post)) = stack.pop() {
            if self.published.contains_key(&i) {
                continue;
            }
            if !post {
                if std::mem::replace(&mut seen[i], true) {
                    continue;
                }
                stack.push((i, true));
                stack.extend(self.graph[i].premises.iter().map(|e| (e.provider, false)));
                continue;
            }
            let mut sketch = Sketch::singleton(i as u64);
            for e in &self.graph[i].premises {
                sketch.include(&registers[e.provider]);
            }
            sizes[i] = (0.697 * 32.0 * 32.0 / sketch.inverse_sum()) as usize;
            registers[i] = sketch;
        }
        sizes
    }
    fn materialize(
        &self,
        root: usize,
        region: &BTreeSet<usize>,
    ) -> Result<(Certificate, CheckedBatch)> {
        self.materialize_batch(region, &[root])
    }
    fn materialize_batch(
        &self,
        region: &BTreeSet<usize>,
        outputs: &[usize],
    ) -> Result<(Certificate, CheckedBatch)> {
        let source = self.source.as_ref();
        let mut rules = Vec::with_capacity(region.len());
        let mut imported = BTreeSet::new();
        let ranks: BTreeMap<_, _> = region
            .iter()
            .filter_map(|&i| source.rules[i].rank)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .enumerate()
            .map(|(i, r)| (r, i as u64 + 1))
            .collect();
        let original = &source.rules;
        for &i in region {
            let mut r = original[i].clone();
            r.rank = r.rank.map(|rank| ranks[&rank]);
            for (k, f) in &mut r.fields {
                if k.starts_with("premise_") && k.ends_with("_rank") {
                    let Field::Integer(rank) = f else {
                        unreachable!()
                    };
                    *rank = ranks.get(rank).copied().unwrap_or(0);
                }
            }
            for edge in &self.graph[i].premises {
                if self.published.contains_key(&edge.provider) {
                    let j = edge.premise.ok_or_else(|| {
                        eyre::eyre!("unranked use of cut provider {}", edge.provider)
                    })?;
                    imported.insert(edge.provider);
                    r.fields
                        .insert(format!("premise_{j}_rank"), Field::Integer(0));
                }
            }
            rules.push(r);
        }
        let mut imports = source
            .imports
            .iter()
            .cloned()
            .map(ImportEntry::Declaration)
            .collect::<Vec<_>>();
        imports.extend(imported.into_iter().map(|i| ImportEntry::Judgment {
            opening: self.graph[i].judgment.unwrap(),
            core: self.published[&i],
        }));
        let exports = outputs
            .iter()
            .map(|&root| {
                if root == self.admitted {
                    ExportEntry::Declaration(source.exports[0])
                } else {
                    ExportEntry::Judgment {
                        opening: self.graph[root].judgment.unwrap(),
                        provider_rank: ranks[&original[root].rank.unwrap()],
                    }
                }
            })
            .collect();
        let mut c = stores::restrict(source, rules, MixedBoundary { imports, exports });
        for r in &mut c.slots.rows {
            if let SlotRole::Admitted { rank } | SlotRole::Private { rank } = &mut r.node.role {
                *rank = *ranks
                    .get(rank)
                    .ok_or_else(|| eyre::eyre!("piece references an uncompleted local slot"))?;
            }
        }
        let c = vlean_prove::repack_stores(c)?;
        let checked = vlean_refcheck::check(&c)?;
        Ok((c, checked))
    }
}

pub fn split(source: &Certificate, budget: Budget, costs: &KernelCosts) -> Result<Vec<Piece>> {
    split_measured_checked(
        Cow::Borrowed(source),
        &vlean_refcheck::check(source)?,
        budget,
        |c| costs.search_cost(c),
    )
}

pub(crate) fn split_owned(
    source: Certificate,
    expected: &CheckedBatch,
    budget: Budget,
    costs: &KernelCosts,
) -> Result<Vec<Piece>> {
    split_measured_checked(Cow::Owned(source), expected, budget, |c| {
        costs.search_cost(c)
    })
}

#[cfg(test)]
fn split_measured(
    source: &Certificate,
    budget: Budget,
    measure: impl Fn(Cow<'_, Certificate>) -> Result<Cost>,
) -> Result<Vec<Piece>> {
    split_measured_checked(
        Cow::Borrowed(source),
        &vlean_refcheck::check(source)?,
        budget,
        measure,
    )
}

fn split_measured_checked(
    source: Cow<'_, Certificate>,
    expected: &CheckedBatch,
    budget: Budget,
    measure: impl Fn(Cow<'_, Certificate>) -> Result<Cost>,
) -> Result<Vec<Piece>> {
    let mut pieces = vec![];
    search(
        source,
        expected,
        budget,
        RANKED_CUT_THRESHOLD,
        measure,
        |piece| {
            pieces.push(piece);
            Ok(())
        },
    )?;
    check_import_agreement(pieces.iter().map(|p| &p.certificate))?;
    Ok(pieces)
}

pub(crate) fn split_owned_each(
    source: Certificate,
    expected: &CheckedBatch,
    budget: Budget,
    costs: &KernelCosts,
    accept: impl FnMut(Piece) -> Result<()>,
) -> Result<()> {
    search(
        Cow::Owned(source),
        expected,
        budget,
        RANKED_CUT_THRESHOLD,
        |c| costs.search_cost(c),
        accept,
    )
}

const RANKED_CUT_THRESHOLD: usize = 4096;

fn search(
    source: Cow<'_, Certificate>,
    expected: &CheckedBatch,
    budget: Budget,
    ranked_cut_threshold: usize,
    measure: impl Fn(Cow<'_, Certificate>) -> Result<Cost>,
    mut accept: impl FnMut(Piece) -> Result<()>,
) -> Result<()> {
    let graph = dependencies::replay(&source)?;
    let source_rows = source.rules.len() as u64;
    let admitted = source
        .rules
        .iter()
        .position(|r| r.rule.starts_with("adm-"))
        .unwrap();
    let mut d = Derivation {
        source,
        graph,
        admitted,
        published: BTreeMap::new(),
    };
    let mut accepted = 0usize;
    let report = std::env::var_os("VLEAN_CUT_PROGRESS").is_some();
    let start = std::time::Instant::now();
    let mut tried = 0usize;
    // Keep at most the two shortlists and the sample from one iteration.
    // Never retain certificates or grow the cache with an exhaustive search.
    let mut trials = BTreeMap::<usize, (usize, Words, Cost)>::new();
    let mut marks = vec![0usize; d.graph.len()];
    loop {
        let remaining = d.region(admitted);
        d.release_unreachable(&remaining);
        if report {
            eprintln!(
                "cut iteration {} remaining {} tried {} elapsed {:.2}",
                accepted,
                remaining.len(),
                tried,
                start.elapsed().as_secs_f64()
            );
        }
        let fits = |cost: &Cost| {
            cost.rows <= budget.rows && cost.check_memory_and_interactions(budget).is_ok()
        };
        if remaining.len() as u64 <= budget.rows {
            let (c, checked) = d.materialize(admitted, &remaining)?;
            let cost = measure(Cow::Borrowed(&c))?;
            if fits(&cost) && (accepted != 0 || source_rows <= budget.rows) {
                ensure!(
                    checked.exports == expected.exports,
                    "cut changed declaration core"
                );
                accept(Piece {
                    certificate: c,
                    checked,
                    cost,
                })?;
                break;
            }
        }
        // Sample across the surviving topological order, then consider all other candidates
        // if the sample yields no feasible producer. Exact padded cells charge duplicate work.
        let candidates: Vec<_> = remaining
            .iter()
            .copied()
            .filter(|&i| d.graph[i].judgment.is_some())
            .collect();
        let stride = candidates.len().div_ceil(32).max(1);
        let mut best = None;
        let mut smallest: Option<(usize, usize)> = None;
        let mut shortlist = Vec::new();
        let mut runners_up = Vec::new();
        // Large trees may have thousands of tiny equality providers between
        // successive substantial cuts. Compare the highest-ranked candidate
        // at each scale first. Adjacent providers often have nearly equal
        // cones and each exact measurement can rebuild the whole consumer.
        // Reaching this point means the consumer did not fit the cut budget,
        // which can happen even when its rows fit.
        if candidates.len() > ranked_cut_threshold {
            let exclusive = d.exclusive_sizes(&remaining);
            let inclusive = d.cone_sizes();
            let target = remaining.len().div_ceil(2).min(budget.rows as usize);
            for scale in [4, 3, 2, 1] {
                let limit = target * scale / 4;
                let mut options: Vec<_> = candidates
                    .iter()
                    .copied()
                    .filter(|&i| inclusive[i] <= limit)
                    .collect();
                options.sort_unstable_by_key(|&i| {
                    (
                        std::cmp::Reverse(exclusive[i]),
                        std::cmp::Reverse(inclusive[i]),
                        i,
                    )
                });
                let mut ranked = options.into_iter();
                shortlist.extend(ranked.next());
                runners_up.extend(ranked.next());
            }
        }
        let sampled = candidates
            .iter()
            .step_by(stride)
            .copied()
            .collect::<Vec<_>>();
        let previous = std::mem::take(&mut trials);
        let cache_limit = shortlist.len() + runners_up.len() + sampled.len();
        let mut tried_rows = BTreeSet::new();
        for group in [&shortlist, &runners_up, &sampled, &candidates] {
            for &i in group {
                if !tried_rows.insert(i) {
                    continue;
                }
                let region = d.region(i);
                if smallest
                    .as_ref()
                    .is_none_or(|(_, rows)| region.len() < *rows)
                {
                    smallest = Some((i, region.len()));
                }
                if region.len() as u64 > budget.rows {
                    continue;
                }
                tried += 1;
                let tick = std::time::Instant::now();
                // Published roots only accumulate between iterations. A
                // provider's reachable rows can therefore only shrink. If
                // the count is equal, both the rows and all the imported
                // edges are unchanged. Recompute the consumer in either case.
                let (core, cost) = match previous.get(&i) {
                    Some((len, core, cost)) if *len == region.len() => (*core, cost.clone()),
                    _ => {
                        let (candidate, checked) = d.materialize(i, &region)?;
                        let cost = measure(Cow::Owned(candidate))
                            .wrap_err_with(|| format!("costing provider row {i}"))?;
                        (vlean_hash::to_u32s(&checked.exports[0].digest()), cost)
                    }
                };
                if trials.len() < cache_limit {
                    trials.insert(i, (region.len(), core, cost.clone()));
                }
                if report {
                    eprintln!("candidate {tried} row {i} rule_rows {} cells {} materialize_and_cost_seconds {:.3}", cost.rows,cost.padded_cells,tick.elapsed().as_secs_f64());
                }
                if !fits(&cost) {
                    continue;
                }
                d.published.insert(i, core);
                let residual_len = d.region_size(admitted, &mut marks, tried);
                let saved = remaining.len() - residual_len;
                let final_cells = if (shortlist.contains(&i) || runners_up.contains(&i))
                    && residual_len as u64 <= budget.rows
                {
                    let residual = d.region(admitted);
                    debug_assert_eq!(residual.len(), residual_len);
                    let (admission, _) = d.materialize(admitted, &residual)?;
                    let residual_cost = measure(Cow::Owned(admission))?;
                    fits(&residual_cost).then_some(std::cmp::Reverse(
                        cost.padded_cells + residual_cost.padded_cells,
                    ))
                } else {
                    None
                };
                d.published.remove(&i);
                let efficiency =
                    (saved as u128 * 1_000_000_000) / u128::from(cost.padded_cells.max(1));
                let score = (final_cells, efficiency);
                if best.as_ref().is_none_or(|(s, _, _, _)| score > *s) {
                    best = Some((score, i, core, cost));
                }
            }
            if best.is_some() {
                break;
            }
        }
        let Some((_, i, core, trial)) = best else {
            let (c, _) = d.materialize(admitted, &remaining)?;
            let cost = measure(Cow::Owned(c))?;
            if let Some((i, _)) = smallest {
                let (op, _) = d.materialize(i, &d.region(i))?;
                let op_cost = measure(Cow::Owned(op))?;
                return Err(crate::select::BudgetLimit(format!("no feasible cut: smallest remaining producer row {i} ({}) with its prerequisites needs {} rule rows, {} padded cells; admitting {} needs {} rule rows, {} padded cells; budget {} rows / {} MiB",d.source.rules[i].rule,op_cost.rows,op_cost.padded_cells,d.source.rules[admitted].rule,cost.rows,cost.padded_cells,budget.rows,budget.memory_mib)).into());
            }
            return Err(crate::select::BudgetLimit(format!("indivisible {} with complete declaration and local structural rows needs {} rule rows, {} padded cells; budget {} rows / {} MiB",d.source.rules[admitted].rule,cost.rows,cost.padded_cells,budget.rows,budget.memory_mib)).into());
        };
        // Rebuild the winning witness and check the shape against the
        // actual traces before handing the complete cost to the caller.
        drop(remaining);
        let (certificate, checked) = d.materialize(i, &d.region(i))?;
        ensure!(
            vlean_hash::to_u32s(&checked.exports[0].digest()) == core,
            "rematerialized cut changed its judgment"
        );
        let cost = measure(Cow::Borrowed(&certificate))?;
        ensure!(
            (cost.rows, cost.padded_cells, cost.shape())
                == (trial.rows, trial.padded_cells, trial.shape()),
            "rematerialized cut changed its measured shape"
        );
        accept(Piece {
            certificate,
            checked,
            cost,
        })?;
        accepted += 1;
        d.published.insert(i, core);
    }
    Ok(())
}

pub(crate) fn trim_heap() {
    #[cfg(target_env = "gnu")]
    unsafe {
        libc::malloc_trim(0)
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::select::Source;

    /// The production key bounds the interaction slots by one constraint, `INTERACTION_BOUND`,
    /// with every AIR's interaction count as its coefficient: the sum `kernel_shape` records.
    #[test]
    fn the_production_key_bounds_the_interaction_slots() {
        let costs = KernelCosts::default();
        let vk = &costs.vk.inner;
        assert_eq!(
            1u64 << (vk.params.l_skip + vk.params.n_stack),
            Budget::MAX_AIR_HEIGHT
        );
        let constraints = &vk.trace_height_constraints;
        assert_eq!(constraints.len(), 1, "one trace-height constraint");
        assert_eq!(
            u64::from(constraints[0].threshold),
            crate::Budget::INTERACTION_BOUND
        );
        let counts: Vec<u32> = costs
            .vk
            .inner
            .per_air
            .iter()
            .map(|air| air.num_interactions() as u32)
            .collect();
        assert_eq!(constraints[0].coefficients, counts);
    }

    #[test]
    fn owned_and_retained_witnesses_have_identical_costs() -> Result<()> {
        let input = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/lean/PhaseBase.ndjson");
        let cert = Source::new(&input)?.emit(&[0], 256)?;
        let costs = KernelCosts::new();
        let measured = costs.measure(&cert)?;
        assert_eq!(Some(costs.shape_owned(cert.clone())?), measured.shape());
        assert_eq!(costs.measure_from(Cow::Owned(cert))?, measured);
        Ok(())
    }

    #[test]
    fn ranks_cuts_when_only_the_trace_shape_overflows() -> Result<()> {
        // Use a recorded derivation large enough for the cone-size sketch.
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/data/bytearray-extract-append.bin");
        let cert = Certificate::read(
            std::io::BufReader::new(std::fs::File::open(path)?),
            vlean_cert::Format::Bincode,
            1 << 24,
        )?;
        let checked = vlean_refcheck::check(&cert)?;
        let overflow = 1 << 30;
        let budget = Budget {
            rows: cert.rules.len() as u64,
            memory_mib: Budget::padded_mib(1),
        };
        assert!(Budget::padded_mib(overflow) > budget.memory_mib);
        for (cells, leaves, slots, height) in [
            (overflow, 0, 0, 0),
            (1, 1 << 24, 1 << 23, 0),
            (1, 1 << 31, Budget::INTERACTION_BOUND, 0),
            (1, 1 << 25, 1 << 24, Budget::MAX_AIR_HEIGHT * 2),
        ] {
            let budget = if slots == Budget::INTERACTION_BOUND || height > Budget::MAX_AIR_HEIGHT {
                Budget {
                    memory_mib: u64::MAX,
                    ..budget
                }
            } else {
                budget
            };
            let measured_residual = std::cell::Cell::new(false);
            let mut pieces = Vec::new();
            search(
                Cow::Borrowed(&cert),
                &checked,
                budget,
                0,
                |piece| {
                    let admits = piece.rules.iter().any(|r| r.rule.starts_with("adm-"));
                    let has_cut_import = piece.boundary.as_ref().is_some_and(|boundary| {
                        boundary
                            .imports
                            .iter()
                            .any(|import| matches!(import, ImportEntry::Judgment { .. }))
                    });
                    if admits && has_cut_import {
                        measured_residual.set(true);
                    }
                    Ok(Cost {
                        rows: piece.rules.len() as u64,
                        padded_cells: if admits && !has_cut_import { cells } else { 1 },
                        gkr_leaves: if admits && !has_cut_import { leaves } else { 0 },
                        interaction_slots: if admits && !has_cut_import { slots } else { 0 },
                        max_air_height: if admits && !has_cut_import { height } else { 0 },
                        ..Cost::default()
                    })
                },
                |piece| {
                    // Ranked candidates measure the remaining admission before publishing.
                    assert!(measured_residual.get());
                    pieces.push(piece.certificate);
                    Ok(())
                },
            )?;
            assert_eq!(pieces.len(), 2);
            let inputs = pieces.iter().collect::<Vec<_>>();
            assert_eq!(
                vlean_refcheck::check(&glue(&inputs)?)?.exports,
                checked.exports
            );
        }
        Ok(())
    }

    #[test]
    fn releasing_unreachable_rows_preserves_cut_bytes() -> Result<()> {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let cert = Source::new(&path)?.emit(&[2], 100_000)?;
        let checked = vlean_refcheck::check(&cert)?;
        let budget = Budget {
            rows: 12,
            memory_mib: 10_240,
        };
        let costs = KernelCosts::new();
        // Compare all outputs with the original full-trace scorer,
        // including candidate ranking, tie breaking and cost diagnostics.
        let borrowed = split_measured(&cert, budget, |c| costs.measure_from(c))?;
        let owned = split_owned(cert.clone(), &checked, budget, &costs)?;
        let scratch = spool::Scratch::new()?;
        let mut spool = PieceSpool::new(scratch.path())?;
        split_owned_each(cert, &checked, budget, &costs, |piece| spool.push(piece))?;
        let spooled = spool.load()?;
        assert!(borrowed.len() > 1);
        assert_eq!(borrowed.len(), owned.len());
        assert_eq!(borrowed.len(), spooled.len());
        let inputs = borrowed.iter().map(|p| &p.certificate).collect::<Vec<_>>();
        let reference = glue(&inputs)?;
        let moved = assemble_glued(
            spool
                .load()?
                .into_iter()
                .map(|p| Cow::Owned(p.certificate))
                .collect(),
        )?;
        assert_eq!(vlean_refcheck::check(&moved)?.exports, checked.exports);
        assert_eq!(reference, moved);
        let encode = |piece: &Piece| -> Result<Vec<u8>> {
            let mut bytes = vec![];
            piece
                .certificate
                .write(&mut bytes, vlean_cert::Format::Bincode)?;
            Ok(bytes)
        };
        for ((old, new), scratch) in borrowed.into_iter().zip(owned).zip(spooled) {
            assert_eq!(old.cost, new.cost);
            assert_eq!(old.cost, scratch.cost);
            assert_eq!(old.checked.exports, scratch.checked.exports);
            assert_eq!(costs.measure(&new.certificate)?, new.cost);
            let expected = encode(&old)?;
            assert_eq!(expected, encode(&new)?);
            assert_eq!(expected, encode(&scratch)?);
        }
        Ok(())
    }

    #[test]
    fn cut_recorded_phase_a_derivations() -> Result<()> {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut s = Source::new(&path)?;
        let costs = KernelCosts::new();
        let engine = vlean_circuit::Engine::new(app_params_with_100_bits_security(24));
        for (i, rows) in [(0, 1), (2, 12), (5, 12), (6, 4)] {
            let c = s.emit(&[i], 100_000)?;
            let pieces = split(
                &c,
                Budget {
                    rows,
                    memory_mib: 10240,
                },
                &costs,
            )?;
            ensure!(pieces.len() > 1, "expected split {i}");
            let inputs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
            let glued = glue(&inputs)?;
            assert_eq!(
                vlean_refcheck::check(&glued)?.exports,
                vlean_refcheck::check(&c)?.exports
            );
            for piece in &pieces {
                let traces = costs.circuit.traces(&piece.certificate, &costs.vk)?;
                engine.debug(&costs.circuit.airs(), &vlean_prove::proving_ctx(&traces));
                println!(
                    "unit {i}: {:?}, imports {:?}, exports {:?}",
                    piece.cost, piece.checked.import_openings, piece.checked.export_openings
                );
            }
        }
        let c = s.emit(&[0], 100)?;
        let error = split(
            &c,
            Budget {
                rows: 1,
                memory_mib: 1700,
            },
            &costs,
        )
        .err()
        .expect("no room for even a single provider")
        .to_string();
        for detail in [
            "check-sort",
            "adm-axiom",
            "rule rows",
            "padded cells",
            "1700 MiB",
        ] {
            assert!(error.contains(detail), "{error}");
        }
        Ok(())
    }
}

#[cfg(test)]
mod corpus {
    use super::*;
    use std::{fs::File, io::BufReader, path::Path};
    #[test]
    fn four_cut_kinds_from_recorded_theorem() -> Result<()> {
        use vlean_cert::JudgmentKind::*;
        let file =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/bytearray-extract-append.bin");
        let c = Certificate::read(
            BufReader::new(File::open(file)?),
            vlean_cert::Format::Bincode,
            1 << 24,
        )?;
        // The recorded derivation of `ByteArray.extract_append`, large enough for the budgets
        // below and for the partition test.
        assert_eq!(c.rules.len(), 3193, "saved derivation of the fixture");
        let expected = vlean_refcheck::check(&c)?.exports;
        let graph = dependencies::replay(&c)?;
        let admitted = c.rules.iter().position(|r| r.rule == "adm-thm").unwrap();
        let mut d = Derivation {
            source: Cow::Borrowed(&c),
            graph,
            admitted,
            published: Default::default(),
        };
        let rows = d.region(admitted);
        let costs = KernelCosts::new();
        let engine = vlean_circuit::Engine::new(app_params_with_100_bits_security(24));
        let mut marks = vec![0; d.graph.len()];
        assert_eq!(d.region_size(admitted, &mut marks, 1), rows.len());
        // `LvlLeq` is consumed only inside inductive admissions, which exclude boundaries.
        for (index, kind) in [Check, Infer, Red, DefEq].into_iter().enumerate() {
            let id = *rows
                .iter()
                .find(|&&i| d.graph[i].judgment.is_some_and(|j| j.kind == kind))
                .ok_or_else(|| eyre::eyre!("missing recorded {kind:?}"))?;
            let (producer, checked) = d.materialize(id, &d.region(id))?;
            d.published
                .insert(id, vlean_hash::to_u32s(&checked.exports[0].digest()));
            let remaining = d.region(admitted);
            assert_eq!(
                d.region_size(admitted, &mut marks, index + 2),
                remaining.len()
            );
            assert!(!remaining.contains(&id));
            let (consumer, result) = d.materialize(admitted, &remaining)?;
            ensure!(
                result.imports.contains(&checked.exports[0]),
                "unused {kind:?} cut"
            );
            for piece in [&producer, &consumer] {
                let traces = costs.circuit.traces(piece, &costs.vk)?;
                engine.debug(&costs.circuit.airs(), &vlean_prove::proving_ctx(&traces));
            }
            assert_eq!(
                vlean_refcheck::check(&glue(&[&producer, &consumer])?)?.exports,
                expected
            );
            d.published.clear();
        }
        let pieces = split(
            &c,
            Budget {
                rows: (c.rules.len() / 4) as u64,
                memory_mib: 10240,
            },
            &costs,
        )?;
        assert!(
            pieces.len() >= 4,
            "multi-piece theorem lost its cut coverage"
        );
        let inputs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
        assert_eq!(vlean_refcheck::check(&glue(&inputs)?)?.exports, expected);
        Ok(())
    }
    #[test]
    fn saved_init_piece_reassembly() -> Result<()> {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/judgment-cuts");
        let mut files = std::fs::read_dir(dir)?
            .map(|p| p.map(|e| e.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        files.sort();
        ensure!(files.len() >= 24, "expected saved Init sample");
        let costs = KernelCosts::new();
        let engine = vlean_circuit::Engine::new(app_params_with_100_bits_security(24));
        let mut open_cases = 0;
        let mut polymorphic_cases = 0;
        let mut pieces_total = 0;
        let mut indexed_iota = false;
        for f in files {
            let c = Certificate::read(
                BufReader::new(File::open(&f)?),
                vlean_cert::Format::Bincode,
                1 << 24,
            )?;
            let core = vlean_refcheck::check(&c)?.exports;
            indexed_iota |= c.rules.iter().any(|r| r.rule == "iota-certificate-indexed");
            for rows in [
                c.rules.len() * 2 / 3,
                c.rules.len() * 3 / 4,
                c.rules.len() - 1,
            ] {
                let mut open = false;
                let mut polymorphic = false;
                let trace_cost = rows == c.rules.len() * 2 / 3;
                let pieces = split_measured(
                    &c,
                    Budget {
                        rows: rows as u64,
                        memory_mib: 10240,
                    },
                    |p| {
                        if trace_cost {
                            return costs.measure_from(p);
                        }
                        Ok(Cost {
                            rows: p.rules.len() as u64,
                            padded_cells: 1,
                            ..Cost::default()
                        })
                    },
                )
                .wrap_err_with(|| format!("{} at {rows} rows", f.display()))?;
                ensure!(pieces.len() > 1, "expected multiple proofs");
                for piece in &pieces {
                    pieces_total += 1;
                    for op in &piece.checked.export_openings {
                        if let vlean_refcheck::CheckedOpening::Judgment { opening, .. } = op {
                            if opening.kind != vlean_cert::JudgmentKind::LvlLeq {
                                let store = &piece.certificate.stores.expressions;
                                for id in [opening.left, opening.right] {
                                    let e = &store
                                        .rows
                                        .iter()
                                        .find(|r| r.id(store.providers) == Some(id))
                                        .unwrap()
                                        .node;
                                    open |= e.fvb > 0;
                                    polymorphic |= e.lpb > 0;
                                }
                            }
                        }
                    }
                    let traces = costs
                        .circuit
                        .traces(&piece.certificate, &costs.vk)
                        .wrap_err_with(|| format!("trace generation for {}", f.display()))?;
                    engine.debug(&costs.circuit.airs(), &vlean_prove::proving_ctx(&traces));
                }
                let certs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
                ensure!(
                    vlean_refcheck::check(&glue(&certs)?)?.exports == core,
                    "glued core"
                );
                open_cases += usize::from(open);
                polymorphic_cases += usize::from(polymorphic);
            }
        }
        assert!(
            indexed_iota,
            "expected a checked recursor with result indices"
        );
        assert!(pieces_total >= 145, "{pieces_total} pieces");
        assert!(
            open_cases >= 11,
            "{open_cases} cut cases with open boundaries"
        );
        assert!(
            polymorphic_cases >= 12,
            "{polymorphic_cases} cut cases with universe parameters"
        );
        Ok(())
    }
}

#[cfg(test)]
mod boundary_tests {
    use super::*;
    use crate::select::Source;
    use vlean_cert::{ImportEntry, JudgmentKind};
    use vlean_hash as h;

    #[test]
    fn cut_recorded_statement_value_and_open_reduction() -> Result<()> {
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
        let engine = vlean_circuit::Engine::new(app_params_with_100_bits_security(24));
        let costs = KernelCosts::new();
        for (file, i, field) in [
            ("PhaseA.ndjson", 2, "t"),
            ("PhaseA.ndjson", 5, "t"),
            ("PhaseA.ndjson", 6, "v"),
            ("EtaDomain.ndjson", usize::MAX, "red-app"),
            ("QuotientCases.ndjson", 3, "quot"),
        ] {
            let mut src = Source::new(&dir.join(file))?;
            let i = if i == usize::MAX {
                src.unit_count() - 1
            } else {
                i
            };
            let c = src.emit(&[i], 100_000)?;
            let graph = dependencies::replay(&c)?;
            let admitted = c
                .rules
                .iter()
                .position(|r| r.rule.starts_with("adm-"))
                .unwrap();
            let provider = if field == "red-app" {
                graph
                    .iter()
                    .enumerate()
                    .find(|(i, g)| {
                        c.rules[*i].rule == "red-app"
                            && g.judgment.is_some_and(|j| {
                                c.stores.expressions.rows[j.left as usize].node.fvb > 0
                            })
                    })
                    .unwrap()
                    .0
            } else {
                let subject = if field == "quot" {
                    c.slots.rows[c.exports[0] as usize].node.ty
                } else if let Field::Integer(subject) = c.rules[admitted].fields[field] {
                    subject
                } else {
                    unreachable!()
                };
                if i == 2 {
                    assert!(c.stores.expressions.rows[subject as usize].node.lpb > 0);
                }
                graph[admitted]
                    .premises
                    .iter()
                    .find(|edge| {
                        graph[edge.provider]
                            .judgment
                            .is_some_and(|j| j.kind == JudgmentKind::Check && j.left == subject)
                    })
                    .unwrap()
                    .provider
            };
            let mut d = Derivation {
                source: Cow::Borrowed(&c),
                graph,
                admitted,
                published: Default::default(),
            };
            let (p, x) = d.materialize(provider, &d.region(provider))?;
            d.published
                .insert(provider, h::to_u32s(&x.exports[0].digest()));
            let (q, y) = d.materialize(admitted, &d.region(admitted))?;
            ensure!(y.imports.contains(&x.exports[0]), "disconnected consumer");
            let result = vlean_refcheck::check(&glue(&[&p, &q])?)?;
            assert_eq!(result.exports, y.exports);
            assert_eq!(result.exports, vlean_refcheck::check(&c)?.exports);
            src.check_exports(&[i], result.exports.iter().map(crate::select::core))?;
            if field == "v" {
                let expected = h::axiom_set(
                    &c.imports
                        .iter()
                        .map(|i| h::from_u32s(i.address))
                        .collect::<Vec<_>>(),
                )?;
                assert_eq!(y.exports[0].axioms, h::to_u32s(&expected));
                assert!(p.declaration_imports().any(|a| q
                    .declaration_imports()
                    .any(|b| a.address == b.address && a.slot != b.slot)));
                let mut changed = q.clone();
                let slot = p.declaration_imports().next().unwrap().address;
                let opening = changed
                    .boundary
                    .as_mut()
                    .unwrap()
                    .imports
                    .iter_mut()
                    .find_map(|op| match op {
                        ImportEntry::Declaration(i) if i.address == slot => Some(i),
                        _ => None,
                    })
                    .unwrap();
                opening.info = [0; 8];
                assert!(check_import_agreement([&p, &changed]).is_err());
            }
            for piece in [&p, &q] {
                let ts = costs.circuit.traces(piece, &costs.vk)?;
                engine.debug(&costs.circuit.airs(), &vlean_prove::proving_ctx(&ts));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod cycle {
    use super::*;
    use crate::select::Source;
    use vlean_cert::{ExprNode, Judgment, JudgmentKind, RuleInstance};
    use vlean_hash as h;
    #[test]
    fn mutually_assumed_judgments_have_no_first_link() -> Result<()> {
        let path =
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let mut c = Source::new(&path)?.emit(&[0], 100)?;
        let row = c.rules.iter().find(|r| r.rule == "check-sort").unwrap();
        let [Field::Integer(a), Field::Integer(b)] =
            [row.fields["e"].clone(), row.fields["T"].clone()]
        else {
            unreachable!()
        };
        assert!(matches!(
            c.stores.expressions.rows[a as usize].node.node,
            ExprNode::Sort { .. }
        ));
        c.slots.rows.clear();
        c.exports.clear();
        let z = h::level_zero();
        let (x, y) = (h::expr_sort(&z), h::expr_sort(&h::level_succ(&z)));
        let mut pieces = vec![];
        let costs = KernelCosts::new();
        let eng = vlean_circuit::Engine::new(app_params_with_100_bits_security(24));
        for (a, b, x, y) in [(a, b, x, y), (b, a, y, x)] {
            let j = Judgment {
                kind: JudgmentKind::DefEq,
                left: a,
                right: b,
                kl: 0,
                kr: 0,
            };
            let claim = h::judgment(4, 0, 0, &y, &x)?;
            let core = h::to_u32s(&h::core(&claim.address, &claim.info, &h::axiom_set(&[])?));
            let mut piece = c.clone();
            piece.rules = vec![RuleInstance {
                rule: "defeq-symm".into(),
                rank: Some(1),
                fields: [
                    ("a".into(), Field::Integer(a)),
                    ("b".into(), Field::Integer(b)),
                    ("strict".into(), Field::Integer(1)),
                    ("premise_0_rank".into(), Field::Integer(0)),
                ]
                .into(),
            }];
            piece.boundary = Some(MixedBoundary {
                imports: vec![ImportEntry::Judgment {
                    opening: Judgment {
                        left: b,
                        right: a,
                        ..j
                    },
                    core,
                }],
                exports: vec![ExportEntry::Judgment {
                    opening: j,
                    provider_rank: 1,
                }],
            });
            let checked = vlean_refcheck::check(&piece)?;
            let ts = costs.circuit.traces(&piece, &costs.vk)?;
            eng.debug(&costs.circuit.airs(), &vlean_prove::proving_ctx(&ts));
            pieces.push(checked);
        }
        for i in 0..2 {
            assert_eq!(pieces[i].imports, pieces[1 - i].exports);
            let batch = crate::Selected {
                units: vec![],
                indices: vec![],
                entries: vec![],
                imports: pieces[i].imports.iter().map(crate::select::core).collect(),
                rows: 1,
                estimate_mib: 1800,
                kernel_shape: None,
                extended_recording: false,
            };
            let err = crate::assemble(
                Budget {
                    rows: 1,
                    memory_mib: 2048,
                },
                None,
                vec![],
                vec![],
                vec![batch],
                vec![],
            )
            .unwrap_err();
            assert!(err.to_string().contains("missing earlier import"));
        }
        Ok(())
    }
}
