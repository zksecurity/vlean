//! Evaluation of an AIR's symbolic interactions on concrete trace rows.
//!
//! Trace generation never re-implements the interaction formulas of an AIR: it fills every column
//! except the provider multiplicities, then evaluates the interactions read back from the verifying
//! key. Untrusted code only; a mistake here costs completeness, never soundness.

use std::collections::HashMap;

use openvm_stark_backend::{
    air_builders::symbolic::{symbolic_variable::Entry, SymbolicExpressionNode},
    interaction::BusIndex,
    keygen::types::MultiStarkVerifyingKey,
};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::{dense::RowMajorMatrix, Matrix};

use crate::{F, SC};

#[derive(Clone, Debug)]
pub struct Trace {
    pub matrix: RowMajorMatrix<F>,
    pub public_values: Vec<F>,
}

/// One trace per AIR; `None` for an AIR absent from the proof.
pub type Traces = Vec<Option<Trace>>;

pub type LookupCounts = HashMap<(BusIndex, Vec<F>), F>;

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
        let v = match node {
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
                e => panic!("unsupported entry in spike AIR: {e:?}"),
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
        };
        vals.push(v);
    }
    vals
}

fn for_each_row(trace: &Trace, mut f: impl FnMut(usize, &[F])) {
    let h = trace.matrix.height();
    let w = trace.matrix.width();
    let vals = &trace.matrix.values;
    for i in 0..h {
        let local = &vals[i * w..(i + 1) * w];
        let n = (i + 1) % h;
        let next = &vals[n * w..(n + 1) * w];
        let mut row = Vec::with_capacity(2 * w);
        row.extend_from_slice(local);
        row.extend_from_slice(next);
        f(i, &row);
    }
}

/// Collects every interaction with `count_weight` 1 (a lookup) and non-zero count.
pub fn collect_lookups(vk: &MultiStarkVerifyingKey<SC>, traces: &Traces) -> LookupCounts {
    let mut counts = LookupCounts::new();
    for (air_idx, trace) in traces.iter().enumerate() {
        let Some(trace) = trace else { continue };
        let dag = &vk.inner.per_air[air_idx].symbolic_constraints;
        let w = trace.matrix.width();
        let h = trace.matrix.height();
        for_each_row(trace, |i, row| {
            let vals = eval_all(
                &dag.constraints.nodes,
                &row[..w],
                &row[w..],
                &trace.public_values,
                i == 0,
                i + 1 == h,
            );
            for int in &dag.interactions {
                if int.count_weight != 1 {
                    continue;
                }
                let count = vals[int.count];
                if count == F::ZERO {
                    continue;
                }
                let msg = int.message.iter().map(|&m| vals[m]).collect();
                *counts.entry((int.bus_index, msg)).or_insert(F::ZERO) += count;
            }
        });
    }
    counts
}

/// The messages looked up on one bus, in no particular order.
pub fn messages_on_bus(counts: &LookupCounts, bus: BusIndex) -> Vec<Vec<F>> {
    counts
        .keys()
        .filter(|(b, _)| *b == bus)
        .map(|(_, m)| m.clone())
        .collect()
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
        // Zero all multiplicity columns first so that evaluation does not depend on stale values.
        for i in 0..h {
            for &(_, col) in &providers {
                trace.matrix.values[i * w + col] = F::ZERO;
            }
        }
        let snapshot = trace.clone();
        for_each_row(&snapshot, |i, row| {
            let vals = eval_all(
                nodes,
                &row[..w],
                &row[w..],
                &snapshot.public_values,
                i == 0,
                i + 1 == h,
            );
            for &(k, col) in &providers {
                if !eligible(air_idx, k, &row[..w]) {
                    continue;
                }
                let int = &dag.interactions[k];
                let msg: Vec<F> = int.message.iter().map(|&m| vals[m]).collect();
                if let Some(c) = counts.remove(&(int.bus_index, msg)) {
                    trace.matrix.values[i * w + col] = c;
                }
            }
        });
    }
}
