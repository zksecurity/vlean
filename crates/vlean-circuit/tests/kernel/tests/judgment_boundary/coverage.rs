//! Opt-in audit of the *concrete* rejected traces in the boundary suite.
//! A port is reported if it participates in a nonzero signed message sum.
//! This is evidence about a trace, not about removal of that port in isolation.
use super::*;
use p3_matrix::Matrix;
use std::collections::{BTreeMap, BTreeSet};
use vlean_prove::kernel::interactions::{eval_all, LookupCounts};

fn boundary_air(name: &str) -> bool {
    name.starts_with("open-expression-")
        || name.starts_with("judgment-")
        || matches!(
            name,
            "imports"
                | "exports"
                | "export-leaf"
                | "slot-store"
                | "group-admission"
                | "group-nested-seal"
        )
}

pub(super) fn report(
    circuit: &KernelCircuit,
    vk: &openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<vlean_circuit::SC>,
    traces: &Traces,
    case: &str,
) {
    if std::env::var_os("VLEAN_BOUNDARY_COVERAGE").is_none() {
        return;
    }
    let mut residual = LookupCounts::default();
    let mut ports = Vec::new();
    let mut failures = BTreeMap::<(&str, &str), BTreeSet<usize>>::new();
    for (i, t) in traces.iter().enumerate() {
        let Some(t) = t else { continue };
        let name = circuit.air_name(i).unwrap();
        let boundary = boundary_air(name);
        let dag = &vk.inner.per_air[i].symbolic_constraints;
        let w = t.matrix.width;
        let n = t.matrix.height();
        let row = |k| &t.matrix.values[k * w..(k + 1) * w];
        for k in 0..n {
            let v = eval_all(
                &dag.constraints.nodes,
                row(k),
                row((k + 1) % n),
                &t.public_values,
                k == 0,
                k + 1 == n,
            );
            if boundary {
                for (index, &r) in dag.constraints.constraint_idx.iter().enumerate() {
                    if v[r] != F::ZERO {
                        failures
                            .entry((name, "equation"))
                            .or_default()
                            .insert(index);
                    }
                }
            }
            for (index, port) in dag.interactions.iter().enumerate() {
                let count = v[port.count];
                if count == F::ZERO {
                    continue;
                }
                let key = (
                    port.bus_index,
                    port.message.iter().map(|&j| v[j]).collect::<Vec<_>>(),
                );
                if boundary {
                    ports.push((name, index, key.clone()));
                }
                *residual.entry(key).or_default() += count;
            }
        }
    }
    for (name, index, key) in ports {
        if residual[&key] != F::ZERO {
            failures.entry((name, "port")).or_default().insert(index);
        }
    }
    for ((name, kind), indices) in failures {
        eprintln!(
            "boundary_evidence\t{}\t{case}\t{name}\t{kind}\t{indices:?}",
            std::thread::current().name().unwrap_or("unnamed")
        );
    }
}

/// Starting from a debugger-accepted trace, increment one cell at a time.
/// Only the mutated row and its predecessor can change a global signed sum.
/// Keep a concrete rejected witness for each previously unseen residual.
pub(super) fn probe_cells(
    circuit: &KernelCircuit,
    vk: &openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<vlean_circuit::SC>,
    traces: &mut Traces,
) {
    if std::env::var_os("VLEAN_BOUNDARY_CELL_PROBES").is_none() {
        return;
    }
    type Probe = (String, &'static str, usize);
    static OBSERVED: OnceLock<Mutex<BTreeSet<Probe>>> = OnceLock::new();
    let mut seen = OBSERVED.get_or_init(Default::default).lock().unwrap();
    for i in 0..traces.len() {
        let name = circuit.air_name(i).unwrap();
        if !boundary_air(name) {
            continue;
        }
        let Some(t) = &traces[i] else { continue };
        let n = t.matrix.height();
        let w = t.matrix.width;
        let dag = &vk.inner.per_air[i].symbolic_constraints;
        let evaluate = |traces: &Traces, k: usize| {
            let t = traces[i].as_ref().unwrap();
            let row = |k| &t.matrix.values[k * w..(k + 1) * w];
            eval_all(
                &dag.constraints.nodes,
                row(k),
                row((k + 1) % n),
                &t.public_values,
                k == 0,
                k + 1 == n,
            )
        };
        for k in 0..n.min(3) {
            let previous = (k + n - 1) % n;
            let affected = BTreeSet::from([previous, k]);
            let baseline: Vec<_> = affected.iter().map(|&r| evaluate(traces, r)).collect();
            for col in 0..w {
                let offset = k * w + col;
                traces[i].as_mut().unwrap().matrix.values[offset] += F::ONE;
                let mut equations = BTreeSet::new();
                let mut changes = LookupCounts::default();
                let mut changed_ports = Vec::new();
                for (&row, original) in affected.iter().zip(&baseline) {
                    let v = evaluate(traces, row);
                    for (j, &expr) in dag.constraints.constraint_idx.iter().enumerate() {
                        if v[expr] != F::ZERO {
                            equations.insert(j);
                        }
                    }
                    for (j, p) in dag.interactions.iter().enumerate() {
                        let message = |v: &[F]| {
                            (
                                p.bus_index,
                                p.message.iter().map(|&m| v[m]).collect::<Vec<_>>(),
                            )
                        };
                        let (old, new) = (original[p.count], v[p.count]);
                        if old == F::ZERO && new == F::ZERO {
                            continue;
                        }
                        let (before, after) = (message(original), message(&v));
                        if before == after && old == new {
                            continue;
                        }
                        *changes.entry(before.clone()).or_default() -= old;
                        *changes.entry(after.clone()).or_default() += new;
                        if old != F::ZERO {
                            changed_ports.push((j, before));
                        }
                        if new != F::ZERO {
                            changed_ports.push((j, after));
                        }
                    }
                }
                let ports = changed_ports
                    .into_iter()
                    .filter_map(|(j, m)| (changes[&m] != F::ZERO).then_some(j))
                    .collect();
                let mut reported = false;
                for (kind, indices) in [("equation", equations), ("port", ports)] {
                    let new: BTreeSet<_> = indices
                        .into_iter()
                        .filter(|&j| seen.insert((name.to_owned(), kind, j)))
                        .collect();
                    if !new.is_empty() {
                        if !reported {
                            super::super::reject_trace(
                                &engine(),
                                circuit,
                                traces,
                                "one changed boundary cell",
                            );
                            reported = true;
                        }
                        eprintln!("boundary_evidence\t{}\trow {k} column {col} incremented\t{name}\t{kind}\t{new:?}",std::thread::current().name().unwrap_or("unnamed"));
                    }
                }
                traces[i].as_mut().unwrap().matrix.values[offset] -= F::ONE;
            }
        }
        // An inactive member or a zero multiplicity may hide an equation
        // under every single-column mutation. Touch its own inputs together,
        // then restore each field whose change is unnecessary for this residual.
        use openvm_stark_backend::air_builders::symbolic::{
            symbolic_variable::Entry, SymbolicExpressionNode as Node,
        };
        for (j, &root) in dag.constraints.constraint_idx.iter().enumerate() {
            let marker = (name.to_owned(), "equation", j);
            if seen.contains(&marker) {
                continue;
            }
            if matches!(dag.constraints.nodes[root], Node::Constant(v) if v == F::ZERO) {
                if seen.insert((name.to_owned(), "zero", j)) {
                    eprintln!("boundary_zero\t{name}\t{j}");
                }
                continue;
            }
            let mut todo = vec![root];
            let mut visited = BTreeSet::new();
            let mut columns = BTreeSet::new();
            while let Some(node) = todo.pop() {
                if !visited.insert(node) {
                    continue;
                }
                match &dag.constraints.nodes[node] {
                    Node::Variable(v) => {
                        if let Entry::Main {
                            part_index: 0,
                            offset,
                        } = v.entry
                        {
                            columns.insert((offset, v.index));
                        }
                    }
                    Node::Neg { idx, .. } => todo.push(*idx),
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
                    } => todo.extend([*left_idx, *right_idx]),
                    _ => (),
                }
            }
            for row in BTreeSet::from([0, n - 1]) {
                let mut originals = BTreeMap::new();
                for &(offset, col) in &columns {
                    let cell = ((row + offset) % n) * w + col;
                    let value = &mut traces[i].as_mut().unwrap().matrix.values[cell];
                    originals.entry(cell).or_insert(*value);
                    *value = F::from_usize(7 + cell % 997);
                }
                if evaluate(traces, row)[root] != F::ZERO {
                    let mut kept = Vec::new();
                    for (&cell, &original) in &originals {
                        traces[i].as_mut().unwrap().matrix.values[cell] = original;
                        if evaluate(traces, row)[root] == F::ZERO {
                            traces[i].as_mut().unwrap().matrix.values[cell] =
                                F::from_usize(7 + cell % 997);
                            kept.push((cell / w, cell % w));
                        }
                    }
                    assert_ne!(evaluate(traces, row)[root], F::ZERO);
                    super::super::reject_trace(
                        &engine(),
                        circuit,
                        traces,
                        "changed boundary equation inputs",
                    );
                    eprintln!("boundary_evidence\t{}\tequation inputs {kept:?} changed\t{name}\tequation\t{{{j}}}", std::thread::current().name().unwrap_or("unnamed"));
                    seen.insert(marker.clone());
                }
                for (cell, original) in originals {
                    traces[i].as_mut().unwrap().matrix.values[cell] = original;
                }
                if seen.contains(&marker) {
                    break;
                }
            }
        }
    }
}
