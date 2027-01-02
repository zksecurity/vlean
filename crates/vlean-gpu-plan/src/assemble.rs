//! Assemble consecutive registry units, as a certificate or directly as a packed witness.
//! [`vlean_record::assemble`] has the lowering that both share.
pub(crate) mod copy;
mod direct;

use crate::source::Source;
use eyre::{ensure, OptionExt, Result};
use openvm_stark_backend::keygen::types::MultiStarkVerifyingKey;
use std::ops::Range;
use vlean_cert::Certificate;
use vlean_circuit::{KernelCircuit, SC};
use vlean_dag::Dag;
use vlean_gpu_witness::kernel::witness::compact::{self, Dimensions, KernelInputs, Programs};
pub use vlean_record::assemble::Oversize;
use vlean_record::assemble::{lower, number, Batch, Tables};

/// The partition that has all of `units`, and its first unit.
fn partition<'r>(registry: &'r dyn Source, units: &Range<usize>) -> Result<(&'r Dag, usize)> {
    ensure!(!units.is_empty(), "empty unit range");
    let size = registry.partition_size();
    ensure!(
        units.start / size == (units.end - 1) / size,
        "units from different registry partitions"
    );
    ensure!(units.end <= registry.units(), "unit outside registry");
    let partition = units.start / size;
    Ok((registry.dag(partition)?, partition * size))
}

/// One certificate for `units`, which must lie in one partition of the registry.
pub(crate) fn assemble(registry: &dyn Source, units: Range<usize>) -> Result<Certificate> {
    let (dag, first) = partition(registry, &units)?;
    lower(dag, first, &units.collect::<Vec<_>>(), None)
}

/// The packed witness of the certificate for `units`, the dimensions of its tables and its number
/// of rules. Only the few rules that the witness reads become certificate rows. `mark` is called with
/// a distinct name after each phase.
pub(crate) fn direct_marked(
    registry: &dyn Source,
    units: Range<usize>,
    circuit: &KernelCircuit,
    programs: &Programs,
    vk: &MultiStarkVerifyingKey<SC>,
    mut mark: impl FnMut(&'static str),
) -> Result<(Dimensions, KernelInputs, u64)> {
    let (dag, first) = partition(registry, &units)?;
    let units = &units.collect::<Vec<_>>();
    let shared = Tables::of(dag)?;
    let tables = shared.get().ok_or_eyre("the tables were not read")?;
    mark("load");
    let (numbering, boundary) = number(dag, first, units, tables)?;
    mark("number");
    let count = numbering.rules.len() as u64;
    let plans = direct::Plans::new(dag, programs);
    let context = direct::Context::new(dag, tables, &numbering, &boundary.slots)?;
    let (packed, kept) = direct::rules(&context, &plans, units)?;
    drop(context);
    mark("direct_rules");
    let batch = Batch {
        dag,
        tables,
        units,
        numbering: &numbering,
    };
    let stores = batch.stores()?;
    mark("stores");
    let rules = batch.rules(kept.len(), |i| kept[i], &boundary.slots)?;
    let certificate = boundary.certificate(stores, rules);
    mark("other_rules");
    drop(numbering);
    drop(shared);
    mark("release");
    let (dimensions, inputs) =
        compact::measure_direct(circuit, programs, certificate, packed, vk, mark)?;
    Ok((dimensions, inputs, count))
}

#[cfg(test)]
mod tests;
