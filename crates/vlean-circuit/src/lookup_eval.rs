//! Prover-side evaluation of the key's interaction DAG on K trace rows.

use openvm_stark_backend::{
    air_builders::symbolic::{
        symbolic_variable::Entry, SymbolicConstraintsDag, SymbolicExpressionNode,
    },
    interaction::{BusIndex, Interaction},
    p3_maybe_rayon::prelude::*,
};
use p3_field::PrimeCharacteristicRing;
use vlean_spike::{interactions::LookupCounts, F};

type Node = SymbolicExpressionNode<F>;
type Key = (BusIndex, Vec<F>);

/// Operand IDs precede their consumers in the verifying key's topological order.
fn dependencies(nodes: &[Node], roots: impl Iterator<Item = usize>) -> Vec<usize> {
    let mut needed = vec![false; nodes.len()];
    for root in roots {
        needed[root] = true;
    }
    for (i, node) in nodes.iter().enumerate().rev() {
        if !needed[i] {
            continue;
        }
        match *node {
            Node::Add {
                left_idx,
                right_idx,
                ..
            }
            | Node::Sub {
                left_idx,
                right_idx,
                ..
            }
            | Node::Mul {
                left_idx,
                right_idx,
                ..
            } => {
                debug_assert!(left_idx < i && right_idx < i);
                needed[left_idx] = true;
                needed[right_idx] = true;
            }
            Node::Neg { idx, .. } => {
                debug_assert!(idx < i);
                needed[idx] = true;
            }
            _ => {}
        }
    }
    (0..nodes.len()).filter(|&i| needed[i]).collect()
}

#[inline]
fn evaluate(nodes: &[Node], needed: &[usize], values: &mut [F], row: Row<'_>) {
    let Row {
        local,
        next,
        public,
        i,
        h,
    } = row;
    for &idx in needed {
        let value = match nodes[idx] {
            Node::Variable(v) => match v.entry {
                Entry::Main {
                    part_index: 0,
                    offset: 0,
                } => local[v.index],
                Entry::Main {
                    part_index: 0,
                    offset: 1,
                } => next[v.index],
                Entry::Public => public[v.index],
                e => panic!("unsupported entry in kernel AIR: {e:?}"),
            },
            Node::IsFirstRow => F::from_bool(i == 0),
            Node::IsLastRow => F::from_bool(i + 1 == h),
            Node::IsTransition => F::from_bool(i + 1 != h),
            Node::Constant(c) => c,
            Node::Add {
                left_idx,
                right_idx,
                ..
            } => values[left_idx] + values[right_idx],
            Node::Sub {
                left_idx,
                right_idx,
                ..
            } => values[left_idx] - values[right_idx],
            Node::Mul {
                left_idx,
                right_idx,
                ..
            } => values[left_idx] * values[right_idx],
            Node::Neg { idx, .. } => -values[idx],
        };
        values[idx] = value;
    }
}

struct Row<'a> {
    local: &'a [F],
    next: &'a [F],
    public: &'a [F],
    i: usize,
    h: usize,
}

fn message(key: &mut Key, interaction: &Interaction<usize>, values: &[F]) {
    key.0 = interaction.bus_index;
    key.1.clear();
    key.1.extend(interaction.message.iter().map(|&m| values[m]));
}

fn rows_per_job(needed: usize) -> usize {
    (1_000_000 / needed.max(1)).clamp(256, 8192)
}

pub(crate) struct LookupPlan<'a> {
    nodes: &'a [Node],
    lookups: Vec<&'a Interaction<usize>>,
    needed: Vec<usize>,
}

impl<'a> LookupPlan<'a> {
    pub(crate) fn new(
        dag: &'a SymbolicConstraintsDag<F>,
        select: impl Fn(BusIndex) -> bool,
    ) -> Option<Self> {
        let lookups: Vec<_> = dag
            .interactions
            .iter()
            .filter(|int| int.count_weight == 1 && select(int.bus_index))
            .collect();
        if lookups.is_empty() {
            return None;
        }
        let nodes = &dag.constraints.nodes;
        let roots = lookups
            .iter()
            .flat_map(|int| std::iter::once(int.count).chain(int.message.iter().copied()));
        let needed = dependencies(nodes, roots);
        Some(Self {
            nodes,
            lookups,
            needed,
        })
    }

    fn add_messages(&self, values: &[F], key: &mut Key, counts: &mut LookupCounts) {
        for int in &self.lookups {
            let count = values[int.count];
            if count != F::ZERO {
                message(key, int, values);
                if let Some(total) = counts.get_mut(key) {
                    *total += count;
                } else {
                    counts.insert(key.clone(), count);
                }
            }
        }
    }

    /// Evaluate only this plan's lookup roots without allocating a trace matrix.
    /// Each task keeps a two-row window and the key's DAG scratch values.
    pub(crate) fn count_generated<Fill: FnMut(usize, &mut [F])>(
        &self,
        h: usize,
        w: usize,
        public: &[F],
        make_fill: impl Fn() -> Fill + Sync,
    ) -> LookupCounts {
        let chunk = rows_per_job(self.needed.len());
        (0..h.div_ceil(chunk))
            .into_par_iter()
            .fold(LookupCounts::default, |mut counts, tile| {
                let start = tile * chunk;
                let mut fill = make_fill();
                let mut local = F::zero_vec(w);
                let mut next = F::zero_vec(w);
                let mut values = F::zero_vec(self.nodes.len());
                let mut key = Key::default();
                fill(start, &mut local);
                for i in start..(start + chunk).min(h) {
                    fill((i + 1) % h, &mut next);
                    evaluate(
                        self.nodes,
                        &self.needed,
                        &mut values,
                        Row {
                            local: &local,
                            next: &next,
                            public,
                            i,
                            h,
                        },
                    );
                    self.add_messages(&values, &mut key, &mut counts);
                    std::mem::swap(&mut local, &mut next);
                }
                counts
            })
            .reduce(LookupCounts::default, merge_counts)
    }
}

pub(crate) fn merge_counts(mut a: LookupCounts, mut b: LookupCounts) -> LookupCounts {
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    for (key, value) in b {
        *a.entry(key).or_default() += value;
    }
    a
}
