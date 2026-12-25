//! Evaluation of an AIR's symbolic interactions on concrete trace rows.
//!
//! Trace generation never re-implements the interaction formulas of an AIR: it fills every column
//! except the provider multiplicities, then evaluates the interactions read back from the verifying
//! key. Untrusted code only; a mistake here costs completeness, never soundness.

use rustc_hash::FxHashMap;

use openvm_stark_backend::{
    air_builders::symbolic::{symbolic_variable::Entry, SymbolicExpressionNode},
    interaction::BusIndex,
    keygen::types::MultiStarkVerifyingKey,
};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_matrix::{dense::RowMajorMatrix, Matrix};

use vlean_hash::F;

use vlean_circuit::{air::Bus, SC};

use super::lookup_eval::merge_counts;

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

fn interaction_rows(
    trace: &Trace,
    nodes: &[SymbolicExpressionNode<F>],
    needed: &[usize],
    rows: std::ops::Range<usize>,
    mut f: impl FnMut(usize, &[F], &[F]),
) {
    let mut vals = F::zero_vec(nodes.len());
    let w = trace.matrix.width;
    let h = trace.matrix.height();
    let row = |i: usize| &trace.matrix.values[i * w..(i + 1) * w];
    for i in rows {
        let local = row(i);
        let next = row((i + 1) % h);
        for &k in needed {
            vals[k] = eval_node(
                &nodes[k],
                &vals,
                local,
                next,
                &trace.public_values,
                i == 0,
                i + 1 == h,
            );
        }
        f(i, local, &vals);
    }
}

/// The buses whose valid messages are the single field elements below a bound.
const RANGES: [(Bus, usize); 2] = [(Bus::Range, 1 << 16), (Bus::Range12, 1 << 12)];

/// Requests on the [`RANGES`] buses, indexed by value. `None` marks a value never requested, as
/// opposed to one whose counts sum to zero. An array stays empty until a table is large enough to
/// repay it; smaller tables and out-of-range messages go to the hash map.
#[derive(Default)]
struct RangeCounts([Vec<Option<F>>; RANGES.len()]);

impl RangeCounts {
    fn merge(&mut self, other: Self) {
        for (a, mut b) in self.0.iter_mut().zip(other.0) {
            if a.is_empty() {
                std::mem::swap(a, &mut b);
            }
            for (total, count) in a.iter_mut().zip(b) {
                if let Some(count) = count {
                    *total.get_or_insert(F::ZERO) += count;
                }
            }
        }
    }

    fn add_to(self, counts: &mut LookupCounts) {
        for ((bus, _), values) in RANGES.into_iter().zip(self.0) {
            for (value, count) in values.into_iter().enumerate() {
                if let Some(count) = count {
                    *counts
                        .entry((bus.index(), vec![F::from_usize(value)]))
                        .or_default() += count;
                }
            }
        }
    }
}

/// Collects every interaction with `count_weight` 1 (a lookup) and non-zero count.
pub fn collect_lookups(vk: &MultiStarkVerifyingKey<SC>, traces: &Traces) -> LookupCounts {
    use openvm_stark_backend::p3_maybe_rayon::prelude::*;
    let (ranges, mut counts) = traces
        .par_iter()
        .enumerate()
        .filter_map(|(i, trace)| {
            let trace = trace.as_ref()?;
            let mut ranges = RangeCounts::default();
            let mut counts = LookupCounts::default();
            count_rows(vk, i, trace, &mut ranges, &mut counts);
            Some((ranges, counts))
        })
        .reduce(Default::default, |(mut ranges, a), (more, b)| {
            ranges.merge(more);
            (ranges, merge_counts(a, b))
        });
    ranges.add_to(&mut counts);
    counts
}

/// Accumulate this trace exactly once. Existing counts include requests from earlier tables.
pub fn count_table(
    vk: &MultiStarkVerifyingKey<SC>,
    air_idx: usize,
    trace: &Trace,
    counts: &mut LookupCounts,
) {
    let mut ranges = RangeCounts::default();
    count_rows(vk, air_idx, trace, &mut ranges, counts);
    ranges.add_to(counts);
}

fn count_rows(
    vk: &MultiStarkVerifyingKey<SC>,
    air_idx: usize,
    trace: &Trace,
    ranges: &mut RangeCounts,
    counts: &mut LookupCounts,
) {
    let dag = &vk.inner.per_air[air_idx].symbolic_constraints;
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
        .collect();
    if lookups.is_empty() {
        return;
    }
    for (k, (_, size)) in RANGES.into_iter().enumerate() {
        let per_row = lookups
            .iter()
            .filter(|(_, range)| *range == Some(k))
            .count();
        if per_row * trace.matrix.height() >= size {
            ranges.0[k].resize(size, None);
        }
    }
    let roots = lookups
        .iter()
        .flat_map(|(int, _)| std::iter::once(int.count).chain(int.message.iter().copied()));
    let needed = dependencies(&dag.constraints.nodes, roots);
    // Keep absolute row indices and read the full table for +1 rotations,
    // including the last row of each chunk. Only the accumulators are local.
    let count = |rows, ranges: &mut RangeCounts, counts: &mut LookupCounts| {
        let mut key = (0, Vec::new());
        interaction_rows(
            trace,
            &dag.constraints.nodes,
            &needed,
            rows,
            |_, _, vals| {
                for &(int, range) in &lookups {
                    let count = vals[int.count];
                    if count == F::ZERO {
                        continue;
                    }
                    if let Some(k) = range {
                        let value = vals[int.message[0]].as_canonical_u32() as usize;
                        if let Some(total) = ranges.0[k].get_mut(value) {
                            *total.get_or_insert(F::ZERO) += count;
                            continue;
                        }
                    }
                    key.0 = int.bus_index;
                    key.1.clear();
                    key.1.extend(int.message.iter().map(|&m| vals[m]));
                    if let Some(total) = counts.get_mut(&key) {
                        *total += count;
                    } else {
                        counts.insert(std::mem::take(&mut key), count);
                    }
                }
            },
        );
    };
    let h = trace.matrix.height();
    let chunk = (2_000_000 / needed.len().max(1)).clamp(2048, 32768);
    if h <= chunk {
        count(0..h, ranges, counts);
        return;
    }
    use openvm_stark_backend::p3_maybe_rayon::prelude::*;
    let (partial, messages) = (0..h.div_ceil(chunk))
        .into_par_iter()
        .fold(
            || (RangeCounts::default(), LookupCounts::default()),
            |(mut local, mut messages), tile| {
                for (dst, src) in local.0.iter_mut().zip(&ranges.0) {
                    if dst.is_empty() {
                        dst.resize(src.len(), None);
                    }
                }
                let start = tile * chunk;
                count(start..(start + chunk).min(h), &mut local, &mut messages);
                (local, messages)
            },
        )
        .reduce(Default::default, |(mut left, a), (right, b)| {
            left.merge(right);
            (left, merge_counts(a, b))
        });
    ranges.merge(partial);
    *counts = merge_counts(std::mem::take(counts), messages);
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
    eligible: impl Fn(usize, usize, &[F]) -> bool,
) {
    for (air_idx, trace) in traces.iter_mut().enumerate() {
        let Some(trace) = trace else { continue };
        let dag = &vk.inner.per_air[air_idx].symbolic_constraints;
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
            continue;
        }
        let w = trace.matrix.width();
        let h = trace.matrix.height();
        if h == 0 {
            continue;
        }
        // Zero all multiplicity columns first so that evaluation does not depend on stale values.
        for i in 0..h {
            for &(_, col) in &providers {
                trace.matrix.values[i * w + col] = F::ZERO;
            }
        }
        // The only rotation is +1. Once a row has been evaluated it
        // can be updated in place, except for row zero at wrap-around.
        let first = trace.matrix.values[..w].to_vec();
        let roots = providers
            .iter()
            .flat_map(|&(k, _)| dag.interactions[k].message.iter().copied());
        let needed = dependencies(nodes, roots);
        let mut vals = F::zero_vec(nodes.len());
        let mut key = (0, Vec::new());
        let mut updates = Vec::with_capacity(providers.len());
        for i in 0..h {
            let (row, rest) = trace.matrix.values[i * w..].split_at_mut(w);
            let next = if i + 1 == h { &first } else { &rest[..w] };
            for &k in &needed {
                vals[k] = eval_node(
                    &nodes[k],
                    &vals,
                    row,
                    next,
                    &trace.public_values,
                    i == 0,
                    i + 1 == h,
                );
            }
            for &(k, col) in &providers {
                if !eligible(air_idx, k, row) {
                    continue;
                }
                let int = &dag.interactions[k];
                key.0 = int.bus_index;
                key.1.clear();
                key.1.extend(int.message.iter().map(|&m| vals[m]));
                if let Some(c) = counts.remove(&key) {
                    updates.push((col, c));
                }
            }
            // Every eligibility gate sees the zeroed row, including when
            // more than one provider is active on that row.
            for (col, count) in updates.drain(..) {
                row[col] = count;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use openvm_stark_backend::{
        air_builders::symbolic::{
            symbolic_variable::SymbolicVariable, SymbolicConstraintsDag, SymbolicExpressionDag,
        },
        interaction::Interaction,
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
            let (mut ranges, mut counts) = Default::default();
            count_rows(&vk, 0, &trace(height, 1).unwrap(), &mut ranges, &mut counts);
            assert_eq!(ranges.0.map(|values| !values.is_empty()), arrays);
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
