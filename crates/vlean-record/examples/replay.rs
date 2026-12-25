//! Reconstruct one root at a time. This checks local rule derivations, not
//! the intended library statement or the binding of one term to another.
use eyre::{ensure, Result, WrapErr};
use std::path::Path;
use vlean_record::Registry;

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(args.len() == 2, "usage: replay REGISTRY BYTE_LIMIT");
    let limit = args[1].parse()?;
    let mut registry = Registry::open(Path::new(&args[0]), limit)?;
    let mut rows = 0u64;
    for i in 0..registry.roots().len() {
        let term = registry
            .read(i, limit)
            .wrap_err_with(|| format!("reading unit {i}"))?;
        vlean_refcheck::check(&term.certificate).wrap_err_with(|| format!("replaying unit {i}"))?;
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
