//! Rebuild and replay every unit, and compare each recorded premise with the
//! provider that the replay used. This checks local derivations, not the
//! intended library statement or the binding of one unit to another.
use eyre::{ensure, Result, WrapErr};
use std::path::Path;
use vlean_record::{
    registry::{Derivation, Provider, Slot},
    Registry,
};

fn compare(d: &Derivation) -> Result<()> {
    let observed = vlean_refcheck::dependencies::observe_piece(&d.certificate)?;
    for (row, observed) in observed.into_iter().enumerate() {
        let rows = observed.premises.into_iter().map(|edge| {
            let slot = match edge.premise {
                Some(k) => Slot::Ranked(k as u32),
                None => Slot::Structural,
            };
            (slot, Ok(d.nodes[edge.provider]))
        });
        let imports = observed
            .imports
            .into_iter()
            .map(|(k, slot)| (Slot::Ranked(k as u32), Err(slot)));
        let mut expected: Vec<_> = imports.chain(rows).collect();
        expected.sort_by_key(|&(slot, _)| slot);
        let recorded = d.premises.row(row).iter().map(|premise| {
            let provider = match premise.provider {
                Provider::Row(row) => Ok(d.nodes[row]),
                Provider::Import { slot, .. } => Err(slot),
            };
            (premise.slot, provider)
        });
        ensure!(recorded.eq(expected), "wrong premises at row {row}");
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(args.len() == 2, "usage: replay REGISTRY BYTE_LIMIT");
    let limit = args[1].parse()?;
    let mut registry = Registry::open(Path::new(&args[0]), limit)?;
    for dag in registry.partitions() {
        dag.reader().check()?;
    }
    let mut rows = 0u64;
    for i in 0..registry.roots().len() {
        let term = registry
            .read(i, limit)
            .wrap_err_with(|| format!("reading unit {i}"))?;
        compare(&term).wrap_err_with(|| format!("replaying unit {i}"))?;
        rows += term.rules.len() as u64;
    }
    ensure!(
        rows == registry.stats().occurrences,
        "inconsistent occurrence count"
    );
    println!(
        "Replayed {} units and {rows} rule occurrences",
        registry.roots().len()
    );
    Ok(())
}
