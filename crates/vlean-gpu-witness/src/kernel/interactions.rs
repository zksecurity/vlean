//! Evaluation of an AIR's symbolic interactions on concrete trace rows.
//!
//! Trace generation never re-implements the interaction formulas of an AIR: it fills every column
//! except the provider multiplicities, then evaluates the interactions read back from the verifying
//! key. Untrusted code only; a mistake here costs completeness, never soundness.

use std::{
    ops::Range,
    sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed},
};

use rustc_hash::FxHashMap;

use openvm_stark_backend::{
    air_builders::symbolic::{
        symbolic_variable::Entry, SymbolicConstraintsDag, SymbolicExpressionNode,
    },
    interaction::{BusIndex, Interaction},
    keygen::types::MultiStarkVerifyingKey,
    p3_maybe_rayon::prelude::*,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};

use vlean_hash::F;

use vlean_circuit::{air::Bus, SC};

use super::RangeTables;

mod tally;
use tally::Tally;

#[derive(Clone, Debug)]
pub struct Trace {
    pub matrix: RowMajorMatrix<F>,
    pub public_values: Vec<F>,
}

/// One trace per AIR; `None` for an AIR absent from the proof.
pub type Traces = Vec<Option<Trace>>;

pub type LookupCounts = FxHashMap<(BusIndex, Vec<F>), F>;

pub fn eval_all(
    nodes: &[SymbolicExpressionNode<F>],
    local: &[F],
    next: &[F],
    pvs: &[F],
    is_first: bool,
    is_last: bool,
) -> Vec<F> {
    let mut vals: Vec<F> = Vec::with_capacity(nodes.len());
    for node in nodes {
        let v = eval_node(node, &vals, local, next, pvs, is_first, is_last);
        vals.push(v);
    }
    vals
}

fn eval_node(
    node: &SymbolicExpressionNode<F>,
    vals: &[F],
    local: &[F],
    next: &[F],
    pvs: &[F],
    is_first: bool,
    is_last: bool,
) -> F {
    match node {
        SymbolicExpressionNode::Variable(var) => match var.entry {
            Entry::Main {
                part_index: 0,
                offset: 0,
            } => local[var.index],
            Entry::Main {
                part_index: 0,
                offset: 1,
            } => next[var.index],
            Entry::Public => pvs[var.index],
            e => panic!("unsupported entry in AIR: {e:?}"),
        },
        SymbolicExpressionNode::IsFirstRow => F::from_bool(is_first),
        SymbolicExpressionNode::IsLastRow => F::from_bool(is_last),
        SymbolicExpressionNode::IsTransition => F::from_bool(!is_last),
        SymbolicExpressionNode::Constant(c) => *c,
        SymbolicExpressionNode::Add {
            left_idx,
            right_idx,
            ..
        } => vals[*left_idx] + vals[*right_idx],
        SymbolicExpressionNode::Sub {
            left_idx,
            right_idx,
            ..
        } => vals[*left_idx] - vals[*right_idx],
        SymbolicExpressionNode::Neg { idx, .. } => -vals[*idx],
        SymbolicExpressionNode::Mul {
            left_idx,
            right_idx,
            ..
        } => vals[*left_idx] * vals[*right_idx],
    }
}

// Every operand precedes its consumer in the verifying key's topological order.
fn dependencies(
    nodes: &[SymbolicExpressionNode<F>],
    roots: impl Iterator<Item = usize>,
) -> Vec<usize> {
    use SymbolicExpressionNode::*;
    let mut needed = vec![false; nodes.len()];
    for root in roots {
        needed[root] = true;
    }
    for i in (0..nodes.len()).rev() {
        if needed[i] {
            match nodes[i] {
                Add {
                    left_idx,
                    right_idx,
                    ..
                }
                | Sub {
                    left_idx,
                    right_idx,
                    ..
                }
                | Mul {
                    left_idx,
                    right_idx,
                    ..
                } => {
                    debug_assert!(left_idx < i && right_idx < i);
                    needed[left_idx] = true;
                    needed[right_idx] = true;
                }
                Neg { idx, .. } => {
                    debug_assert!(idx < i);
                    needed[idx] = true;
                }
                _ => {}
            }
        }
    }
    (0..nodes.len()).filter(|&i| needed[i]).collect()
}

/// Evaluates nodes of an AIR on the rows of its trace.
struct Rows<'a> {
    trace: &'a Trace,
    nodes: &'a [SymbolicExpressionNode<F>],
    vals: Vec<F>,
}

impl<'a> Rows<'a> {
    fn new(trace: &'a Trace, nodes: &'a [SymbolicExpressionNode<F>]) -> Self {
        Self {
            trace,
            nodes,
            vals: F::zero_vec(nodes.len()),
        }
    }

    fn row(&self, i: usize) -> &'a [F] {
        let w = self.trace.matrix.width;
        &self.trace.matrix.values[i * w..(i + 1) * w]
    }

    /// Set the values of `needed` on row `i`. Their operands must come first or be set already.
    fn eval(&mut self, needed: &[usize], i: usize) {
        let h = self.trace.matrix.height();
        let local = self.row(i);
        let next = self.row((i + 1) % h);
        for &k in needed {
            self.vals[k] = eval_node(
                &self.nodes[k],
                &self.vals,
                local,
                next,
                &self.trace.public_values,
                i == 0,
                i + 1 == h,
            );
        }
    }
}

/// The buses whose valid messages are the single field elements below a bound.
const RANGES: [(Bus, usize); 2] = [(Bus::Range, 1 << 16), (Bus::Range12, 1 << 12)];

/// Collects every interaction with `count_weight` 1 (a lookup) and non-zero count.
pub fn collect_lookups(vk: &MultiStarkVerifyingKey<SC>, traces: &Traces) -> LookupCounts {
    collect_for(vk, traces, RangeTables::Host)
}

pub(super) fn collect_for(
    vk: &MultiStarkVerifyingKey<SC>,
    traces: &Traces,
    mode: RangeTables,
) -> LookupCounts {
    let tables: Vec<_> = traces
        .iter()
        .enumerate()
        .filter_map(|(air, trace)| Lookups::new(vk, air, trace.as_ref()?, mode))
        .collect();
    let mut counts = LookupCounts::default();
    count_tables(&tables, &mut counts);
    counts
}

/// Accumulate this trace exactly once. Existing counts include requests from earlier tables.
pub fn count_table(
    vk: &MultiStarkVerifyingKey<SC>,
    air_idx: usize,
    trace: &Trace,
    counts: &mut LookupCounts,
) {
    count_for(vk, air_idx, trace, counts, RangeTables::Host);
}

pub(super) fn count_for(
    vk: &MultiStarkVerifyingKey<SC>,
    air_idx: usize,
    trace: &Trace,
    counts: &mut LookupCounts,
    mode: RangeTables,
) {
    if let Some(table) = Lookups::new(vk, air_idx, trace, mode) {
        count_tables(&[table], counts);
    }
}

/// The lookups of one table.
struct Lookups<'a> {
    trace: &'a Trace,
    nodes: &'a [SymbolicExpressionNode<F>],
    /// With the index in [`RANGES`] of a range request.
    lookups: Vec<(&'a Interaction<usize>, Option<usize>)>,
    /// Nodes that determine the counts, and the other nodes of the messages.
    gates: Vec<usize>,
    messages: Vec<usize>,
    /// Whether the table has enough requests on a range bus to repay an array.
    arrays: [bool; RANGES.len()],
}

impl<'a> Lookups<'a> {
    fn new(
        vk: &'a MultiStarkVerifyingKey<SC>,
        air_idx: usize,
        trace: &'a Trace,
        mode: RangeTables,
    ) -> Option<Self> {
        let dag = &vk.inner.per_air[air_idx].symbolic_constraints;
        let nodes = &dag.constraints.nodes;
        let lookups: Vec<_> = dag
            .interactions
            .iter()
            .filter(|int| int.count_weight == 1)
            .map(|int| {
                let range = RANGES
                    .iter()
                    .position(|(bus, _)| int.message.len() == 1 && int.bus_index == bus.index());
                (int, range)
            })
            .filter(|(_, range)| mode == RangeTables::Host || range.is_none())
            .collect();
        if lookups.is_empty() {
            return None;
        }
        let gates = dependencies(nodes, lookups.iter().map(|(int, _)| int.count));
        let mut messages = dependencies(
            nodes,
            lookups
                .iter()
                .flat_map(|(int, _)| int.message.iter().copied()),
        );
        messages.retain(|k| gates.binary_search(k).is_err());
        let arrays = std::array::from_fn(|k| {
            let per_row = lookups
                .iter()
                .filter(|(_, range)| *range == Some(k))
                .count();
            per_row * trace.matrix.height() >= RANGES[k].1
        });
        Some(Self {
            trace,
            nodes,
            lookups,
            gates,
            messages,
            arrays,
        })
    }

    fn count(&self, rows: Range<usize>, counter: &mut Counter) {
        for ((array, (_, size)), used) in counter.ranges.iter_mut().zip(RANGES).zip(self.arrays) {
            if used && array.is_empty() {
                array.resize(size, None);
            }
        }
        let mut eval = Rows::new(self.trace, self.nodes);
        let mut message = Vec::new();
        for i in rows {
            eval.eval(&self.gates, i);
            // Most padding rows request nothing.
            if self
                .lookups
                .iter()
                .all(|(int, _)| eval.vals[int.count] == F::ZERO)
            {
                continue;
            }
            eval.eval(&self.messages, i);
            for &(int, range) in &self.lookups {
                let count = eval.vals[int.count];
                if count == F::ZERO {
                    continue;
                }
                if let Some(k) = range {
                    let value = eval.vals[int.message[0]].as_canonical_u32() as usize;
                    if let Some(total) = counter.ranges[k].get_mut(value) {
                        *total.get_or_insert(F::ZERO) += count;
                        continue;
                    }
                }
                message.clear();
                message.extend(int.message.iter().map(|&m| eval.vals[m]));
                counter.tally.add(int.bus_index, &message, count);
            }
        }
    }
}

/// The counts of one worker.
#[derive(Default)]
struct Counter {
    /// Requests on the [`RANGES`] buses, indexed by value. `None` marks a value never requested,
    /// as opposed to one whose counts sum to zero. An array stays empty until a table needs it.
    /// Without one, requests go to the tally, as out-of-range messages always do.
    ranges: [Vec<Option<F>>; RANGES.len()],
    tally: Tally,
}

impl Counter {
    fn finish(mut self) -> Tally {
        for ((bus, _), values) in RANGES.into_iter().zip(self.ranges) {
            for (value, count) in values.into_iter().enumerate() {
                if let Some(count) = count {
                    self.tally.add(bus.index(), &[F::from_usize(value)], count);
                }
            }
        }
        self.tally
    }
}

fn count_tables(tables: &[Lookups<'_>], counts: &mut LookupCounts) {
    let mut jobs = Vec::new();
    for table in tables {
        let h = table.trace.matrix.height();
        let needed = table.gates.len() + table.messages.len();
        let chunk = (500_000 / needed.max(1)).clamp(512, 8192);
        jobs.extend(
            (0..h)
                .step_by(chunk)
                .map(|start| (table, start..(start + chunk).min(h))),
        );
    }
    // Workers take jobs in turn, so that there are never more tallies than threads.
    let next = AtomicUsize::new(0);
    let tallies = (0..current_num_threads().min(jobs.len()))
        .into_par_iter()
        .map(|_| {
            let mut counter = Counter::default();
            while let Some((table, rows)) = jobs.get(next.fetch_add(1, Relaxed)) {
                table.count(rows.clone(), &mut counter);
            }
            counter.finish()
        })
        .collect();
    tally::add_all(tallies, counts);
}

/// Distinct messages on one bus in lexicographic order of canonical field limbs.
pub fn messages_on_bus(counts: &LookupCounts, bus: BusIndex) -> Vec<Vec<F>> {
    let mut messages: Vec<_> = counts
        .keys()
        .filter(|(b, _)| *b == bus)
        .map(|(_, m)| m.clone())
        .collect();
    messages.sort_unstable_by(|a, b| {
        a.iter()
            .map(|v| v.as_canonical_u32())
            .cmp(b.iter().map(|v| v.as_canonical_u32()))
    });
    messages
}

/// For each provider interaction (`count_weight` 0, count `-column`), sets the column on the first
/// row providing a looked-up message to the lookup count, and removes that message from `counts`.
/// Provider rows whose message nobody looks up get zero. Rows are visited in AIR order, then row
/// order. Messages left in `counts` afterwards have no provider.
pub fn assign_multiplicities(
    vk: &MultiStarkVerifyingKey<SC>,
    traces: &mut Traces,
    counts: &mut LookupCounts,
) {
    assign_multiplicities_where(vk, traces, counts, |_, _, _| true);
}

/// As [`assign_multiplicities`], but a provider interaction `k` of AIR `air` receives a count on a
/// row only when `eligible(air, k, row)` holds. AIRs whose rows serve several rules (selector
/// groups) use this to keep a count off rows where the provider's message is not that rule's.
pub fn assign_multiplicities_where(
    vk: &MultiStarkVerifyingKey<SC>,
    traces: &mut Traces,
    counts: &mut LookupCounts,
    eligible: impl Fn(usize, usize, &[F]) -> bool + Sync,
) {
    // Removing messages one at a time would serialize the pass. Number them instead, and let the
    // rows of all tables claim them in parallel: the least rank, in AIR, row, then provider order,
    // wins. Counts are only written after every claim, so evaluation sees no multiplicity.
    let mut requests = std::mem::take(counts);
    assert!(requests.len() < F::ORDER_U32 as usize);
    let claims: Vec<_> = requests
        .values_mut()
        .enumerate()
        .map(|(index, count)| {
            let count = std::mem::replace(count, F::from_usize(index));
            (count, AtomicU64::new(UNCLAIMED))
        })
        .collect();
    let mut base = 0;
    let mut tables: Vec<_> = traces
        .iter_mut()
        .enumerate()
        .filter_map(|(air, trace)| {
            let trace = trace.as_mut()?;
            let table = Providers::new(vk, air, base)?;
            base += (trace.matrix.height() * table.providers.len()) as u64;
            Some((table, trace))
        })
        .collect();
    let hits: Vec<Vec<_>> = tables
        .par_iter_mut()
        .map(|(table, trace)| {
            table.clear(trace);
            let trace = &**trace;
            (0..trace.matrix.height().div_ceil(TILE))
                .into_par_iter()
                .map(|tile| table.claim(trace, tile, &requests, &claims, &eligible))
                .collect()
        })
        .collect();
    tables
        .into_par_iter()
        .zip(hits)
        .for_each(|((table, trace), hits)| {
            let w = trace.matrix.width;
            let n = table.providers.len();
            trace
                .matrix
                .values
                .par_chunks_mut(TILE * w)
                .zip(hits)
                .enumerate()
                .for_each(|(tile, (values, hits))| {
                    for (index, rank) in hits {
                        let (count, claim) = &claims[index as usize];
                        if claim.load(Relaxed) == rank {
                            let at = (rank - table.base) as usize;
                            let row = at / n - tile * TILE;
                            values[row * w + table.providers[at % n].1] = *count;
                        }
                    }
                });
        });
    // Release every message before giving back the host reservation, in parallel because each is an
    // allocation. The stored index identifies the claim independently of map iteration order.
    let left: Vec<_> = requests
        .into_par_iter()
        .filter_map(|(key, index)| {
            let (count, claim) = &claims[index.as_canonical_u32() as usize];
            (claim.load(Relaxed) == UNCLAIMED).then_some((key, *count))
        })
        .collect();
    counts.extend(left);
}

/// Rows per task of the assignment.
const TILE: usize = 1 << 10;
const UNCLAIMED: u64 = u64::MAX;

/// The providers of one table.
struct Providers<'a> {
    air: usize,
    /// Rank of the first provider of row zero.
    base: u64,
    dag: &'a SymbolicConstraintsDag<F>,
    /// Interaction and multiplicity column.
    providers: Vec<(usize, usize)>,
    needed: Vec<usize>,
}

impl<'a> Providers<'a> {
    fn new(vk: &'a MultiStarkVerifyingKey<SC>, air: usize, base: u64) -> Option<Self> {
        let dag = &vk.inner.per_air[air].symbolic_constraints;
        let nodes = &dag.constraints.nodes;
        let providers: Vec<(usize, usize)> = dag
            .interactions
            .iter()
            .enumerate()
            .filter(|(_, int)| int.count_weight == 0)
            .map(|(k, int)| {
                let col = match &nodes[int.count] {
                    SymbolicExpressionNode::Neg { idx, .. } => match &nodes[*idx] {
                        SymbolicExpressionNode::Variable(v)
                            if v.entry
                                == (Entry::Main {
                                    part_index: 0,
                                    offset: 0,
                                }) =>
                        {
                            v.index
                        }
                        n => panic!("provider count is not -column: {n:?}"),
                    },
                    n => panic!("provider count is not -column: {n:?}"),
                };
                (k, col)
            })
            .collect();
        if providers.is_empty() {
            return None;
        }
        let roots = providers
            .iter()
            .flat_map(|&(k, _)| dag.interactions[k].message.iter().copied());
        let needed = dependencies(nodes, roots);
        Some(Self {
            air,
            base,
            dag,
            providers,
            needed,
        })
    }

    /// Zero all multiplicity columns, so that evaluation does not depend on stale values.
    fn clear(&self, trace: &mut Trace) {
        let w = trace.matrix.width;
        trace
            .matrix
            .values
            .par_chunks_mut(TILE * w)
            .for_each(|tile| {
                for row in tile.chunks_mut(w) {
                    for &(_, col) in &self.providers {
                        row[col] = F::ZERO;
                    }
                }
            });
    }

    /// Claim the requests that the rows of a tile provide. Returns the index and rank of each
    /// claim that was the least so far.
    fn claim(
        &self,
        trace: &Trace,
        tile: usize,
        requests: &LookupCounts,
        claims: &[(F, AtomicU64)],
        eligible: &impl Fn(usize, usize, &[F]) -> bool,
    ) -> Vec<(u32, u64)> {
        let mut hits = Vec::new();
        let mut key = (0, Vec::new());
        let mut eval = Rows::new(trace, &self.dag.constraints.nodes);
        for i in tile * TILE..((tile + 1) * TILE).min(trace.matrix.height()) {
            let mut evaluated = false;
            for (p, &(k, _)) in self.providers.iter().enumerate() {
                if !eligible(self.air, k, eval.row(i)) {
                    continue;
                }
                if !std::mem::replace(&mut evaluated, true) {
                    eval.eval(&self.needed, i);
                }
                let int = &self.dag.interactions[k];
                key.0 = int.bus_index;
                key.1.clear();
                key.1.extend(int.message.iter().map(|&m| eval.vals[m]));
                if let Some(index) = requests.get(&key) {
                    let index = index.as_canonical_u32();
                    let rank = self.base + (i * self.providers.len() + p) as u64;
                    if claims[index as usize].1.fetch_min(rank, Relaxed) > rank {
                        hits.push((index, rank));
                    }
                }
            }
        }
        hits
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_backend::{
        air_builders::symbolic::{symbolic_variable::SymbolicVariable, SymbolicExpressionDag},
        keygen::MultiStarkKeygenBuilder,
        test_utils::test_system_params_small,
        StarkEngine,
    };
    use vlean_circuit::{Engine, KernelCircuit, RANGE12_AIR};

    /// Hashes every message of every row.
    fn reference(vk: &MultiStarkVerifyingKey<SC>, traces: &Traces) -> LookupCounts {
        let mut counts = LookupCounts::default();
        for (air, trace) in traces.iter().enumerate() {
            let Some(trace) = trace else { continue };
            let dag = &vk.inner.per_air[air].symbolic_constraints;
            for row in trace.matrix.rows() {
                let row: Vec<_> = row.collect();
                let vals = eval_all(&dag.constraints.nodes, &row, &row, &[], false, false);
                for int in &dag.interactions {
                    if int.count_weight == 1 && vals[int.count] != F::ZERO {
                        let message = int.message.iter().map(|&m| vals[m]).collect();
                        *counts.entry((int.bus_index, message)).or_default() += vals[int.count];
                    }
                }
            }
        }
        counts
    }

    #[test]
    fn range_requests_match_hashed_messages() {
        let engine = Engine::new(test_system_params_small(3, 5, 3));
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        // Only the number of AIRs matters. Their interactions are replaced below.
        let air = &KernelCircuit::new().airs()[RANGE12_AIR];
        for _ in 0..5 {
            builder.add_air(air.clone());
        }
        let mut vk = builder.generate_pk().unwrap().get_vk();
        let interaction = |bus: Bus, message: &[usize], count_weight| Interaction {
            message: message.to_vec(),
            count: 0,
            bus_index: bus.index(),
            count_weight,
        };
        for air in &mut vk.inner.per_air {
            air.symbolic_constraints = SymbolicConstraintsDag {
                constraints: SymbolicExpressionDag {
                    nodes: (0..2)
                        .map(|index| {
                            let entry = Entry::Main {
                                part_index: 0,
                                offset: 0,
                            };
                            SymbolicExpressionNode::Variable(SymbolicVariable::new(entry, index))
                        })
                        .collect(),
                    constraint_idx: vec![],
                },
                interactions: vec![
                    interaction(Bus::Range, &[1], 1),
                    interaction(Bus::Range12, &[1], 1),
                    interaction(Bus::Range, &[1, 1], 1),
                    interaction(Bus::Range12, &[], 1),
                    interaction(Bus::Expr, &[1], 1),
                    interaction(Bus::Range, &[0], 0),
                ],
            };
        }
        // The two counts at value 7 cancel, and the two tallest tables cancel each other.
        let edges = [
            (1, 0),
            (0, 1),
            (5, 7),
            (-5, 7),
            (3, 4095),
            (3, 4096),
            (2, 65535),
            (2, 65536),
            (-1, -1),
            (4, 9),
        ];
        let trace = |height: usize, sign: i32| {
            let mut values = F::zero_vec(2 * height);
            for (i, row) in values.as_chunks_mut::<2>().0.iter_mut().enumerate() {
                let (count, value) = match edges.get(i) {
                    Some(&edge) => edge,
                    None => (i as i32 % 3, i as i32 * 17 % 70_000),
                };
                *row = [F::from_i32(sign * count), F::from_i32(value)];
            }
            Some(Trace {
                matrix: RowMajorMatrix::new(values, 2),
                public_values: vec![],
            })
        };
        // Below both array thresholds, above the Range12 one only, and above both.
        for (height, arrays) in [
            (16, [false; 2]),
            (1 << 12, [false, true]),
            (1 << 16, [true; 2]),
        ] {
            let trace = trace(height, 1).unwrap();
            let lookups = Lookups::new(&vk, 0, &trace, RangeTables::Host).unwrap();
            let mut counter = Counter::default();
            lookups.count(0..height, &mut counter);
            assert_eq!(counter.ranges.map(|values| !values.is_empty()), arrays);
        }
        let traces = vec![
            trace(16, 1),
            trace(1 << 16, 1),
            None,
            trace(1 << 12, 1),
            trace(1 << 16, -1),
        ];
        let expected = reference(&vk, &traces);
        for value in [7, 9] {
            let key = (Bus::Range.index(), vec![F::from_u32(value)]);
            assert!(expected.contains_key(&key));
        }
        assert_eq!(collect_lookups(&vk, &traces), expected);
        let cancelled = vec![None, traces[1].clone(), None, None, traces[4].clone()];
        let counts = collect_lookups(&vk, &cancelled);
        assert_eq!(counts, reference(&vk, &cancelled));
        assert!(counts.values().all(|count| *count == F::ZERO));

        let mut counts = LookupCounts::default();
        for (air, trace) in traces.iter().enumerate() {
            if let Some(trace) = trace {
                count_table(&vk, air, trace, &mut counts);
            }
        }
        assert_eq!(counts, expected);
    }

    /// Visits providers one by one on a zeroed copy of each table.
    fn reference_assignment(
        vk: &MultiStarkVerifyingKey<SC>,
        traces: &mut Traces,
        counts: &mut LookupCounts,
        column: impl Fn(usize) -> usize,
        eligible: impl Fn(usize, usize, &[F]) -> bool,
    ) {
        for (air, trace) in traces.iter_mut().enumerate() {
            let Some(trace) = trace else { continue };
            let dag = &vk.inner.per_air[air].symbolic_constraints;
            let (w, h) = (trace.matrix.width, trace.matrix.height());
            let providers: Vec<_> = (0..dag.interactions.len())
                .filter(|&k| dag.interactions[k].count_weight == 0)
                .collect();
            for row in trace.matrix.values.chunks_mut(w) {
                for &k in &providers {
                    row[column(k)] = F::ZERO;
                }
            }
            let zeroed = trace.matrix.values.clone();
            let row = |i: usize| &zeroed[i * w..(i + 1) * w];
            for i in 0..h {
                let next = row((i + 1) % h);
                let nodes = &dag.constraints.nodes;
                let vals = eval_all(nodes, row(i), next, &[], i == 0, i + 1 == h);
                for &k in &providers {
                    let int = &dag.interactions[k];
                    let message = int.message.iter().map(|&m| vals[m]).collect();
                    if eligible(air, k, row(i)) {
                        if let Some(count) = counts.remove(&(int.bus_index, message)) {
                            trace.matrix.values[i * w + column(k)] = count;
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn multiplicities_go_to_the_first_eligible_provider() {
        let engine = Engine::new(test_system_params_small(3, 5, 3));
        let mut builder = MultiStarkKeygenBuilder::new(engine.config().clone());
        let air = &KernelCircuit::new().airs()[RANGE12_AIR];
        for _ in 0..4 {
            builder.add_air(air.clone());
        }
        let mut vk = builder.generate_pk().unwrap().get_vk();
        // Columns: multiplicities 0 and 1, value 2, gate 3.
        let variable = |index, offset| {
            let entry = Entry::Main {
                part_index: 0,
                offset,
            };
            SymbolicExpressionNode::Variable(SymbolicVariable::new(entry, index))
        };
        let neg = |idx| SymbolicExpressionNode::Neg {
            idx,
            degree_multiple: 1,
        };
        let provider = |bus: Bus, message: &[usize], count| Interaction {
            message: message.to_vec(),
            count,
            bus_index: bus.index(),
            count_weight: 0,
        };
        for air in &mut vk.inner.per_air {
            air.symbolic_constraints = SymbolicConstraintsDag {
                constraints: SymbolicExpressionDag {
                    nodes: vec![
                        variable(0, 0),
                        variable(1, 0),
                        neg(0),
                        neg(1),
                        variable(2, 0),
                        variable(2, 1),
                        // Row zero's multiplicity as seen from the last row.
                        variable(0, 1),
                    ],
                    constraint_idx: vec![],
                },
                interactions: vec![
                    provider(Bus::Expr, &[4], 2),
                    provider(Bus::Expr, &[5], 3),
                    Interaction {
                        count_weight: 1,
                        ..provider(Bus::Expr, &[4], 0)
                    },
                    provider(Bus::Range, &[4, 5, 6], 3),
                ],
            };
        }
        let column = |k: usize| usize::from(k != 0);
        // Interactions 1 and 3 share a column, so at most one of them is eligible on a row.
        let eligible = |_: usize, k: usize, row: &[F]| {
            assert_eq!(row[..2], [F::ZERO; 2]);
            let gate = row[3].as_canonical_u32();
            match k {
                0 => gate != 1,
                1 => gate < 2,
                _ => gate == 2,
            }
        };
        // Values repeat within a tile, across tiles and blocks, and across tables.
        let trace = |height: usize, stride: usize, modulus: usize| {
            let values = (0..height)
                .flat_map(|i| [77, 78, i * stride % modulus, (i + 2) % 3])
                .map(F::from_usize)
                .collect();
            Some(Trace {
                matrix: RowMajorMatrix::new(values, 4),
                public_values: vec![],
            })
        };
        let traces = vec![
            trace(1, 1, 7),
            trace(1 << 17, 5, 100_003),
            None,
            trace(1 << 11, 13, 200_003),
        ];
        let mut counts = LookupCounts::default();
        for value in (0..120_000).filter(|v| v % 4 != 1) {
            // Includes requests whose counts sum to zero, and messages nobody provides.
            let key = (Bus::Expr.index(), vec![F::from_usize(value)]);
            counts.insert(key, F::from_usize(value % 5));
        }
        for trace in traces.iter().flatten() {
            let values = &trace.matrix.values;
            let h = trace.matrix.height();
            for i in (0..h).step_by(3).chain([h - 1]) {
                let message = vec![values[4 * i + 2], values[4 * ((i + 1) % h) + 2], F::ZERO];
                counts.insert((Bus::Range.index(), message), F::from_usize(i + 1));
            }
        }
        let (mut expected, mut expected_left) = (traces.clone(), counts.clone());
        reference_assignment(&vk, &mut expected, &mut expected_left, column, eligible);
        // The wrap-around message must be found although row zero receives a count.
        let table = &expected[1].as_ref().unwrap().matrix.values;
        assert_ne!(table[0] + table[1], F::ZERO);
        assert!(!expected_left.is_empty() && expected_left.len() < counts.len());

        let mut actual = traces;
        assign_multiplicities_where(&vk, &mut actual, &mut counts, eligible);
        assert_eq!(counts, expected_left);
        for (actual, expected) in actual.iter().zip(&expected) {
            let values = |t: &Option<Trace>| t.as_ref().map(|t| t.matrix.values.clone());
            assert!(values(actual) == values(expected));
        }
    }

    /// Dependent kernel AIRs append rows in this API's message order.
    #[test]
    fn bus_messages_follow_canonical_limb_order() {
        let mut counts = LookupCounts::default();
        for limbs in [[5, 0], [1, 8], [0, 7], [1, 3]] {
            counts.insert((4, limbs.map(F::from_u32).to_vec()), F::ONE);
        }
        counts.insert((2, vec![F::ZERO]), F::ONE);
        let ordered = [[0, 7], [1, 3], [1, 8], [5, 0]].map(|limbs| limbs.map(F::from_u32).to_vec());
        assert_eq!(messages_on_bus(&counts, 4), ordered);
    }
}
