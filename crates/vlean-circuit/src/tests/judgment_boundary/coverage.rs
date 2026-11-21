//! Opt-in audit of the *concrete* rejected traces in the boundary suite.
//! A port is reported if it participates in a nonzero signed message sum.
//! This is evidence about a trace, not about removal of that port in isolation.
use super::*;
use p3_matrix::Matrix;
use std::collections::{BTreeMap, BTreeSet};
use vlean_spike::interactions::{eval_all, LookupCounts};

pub(super) fn report(
    circuit: &KernelCircuit,
    vk: &openvm_stark_backend::keygen::types::MultiStarkVerifyingKey<vlean_spike::SC>,
    traces: &Traces,
    case: &str,
) {
    if std::env::var_os("VLEAN_BOUNDARY_COVERAGE").is_none() {
        return;
    }
    let mut residual = LookupCounts::new();
    let mut ports = Vec::new();
    let mut failures = BTreeMap::<(&str, &str), BTreeSet<usize>>::new();
    for (i, t) in traces.iter().enumerate() {
        let Some(t) = t else { continue };
        let name = circuit.air_name(i).unwrap();
        let boundary = name.starts_with("open-expression-")
            || name.starts_with("judgment-")
            || matches!(
                name,
                "imports"
                    | "exports"
                    | "export-leaf"
                    | "slot-store"
                    | "group-admission"
                    | "group-nested-seal"
            );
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
