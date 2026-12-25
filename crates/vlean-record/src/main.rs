use eyre::{ensure, OptionExt, Result, WrapErr};
use std::{fs::File, io::Read, path::Path, time::Instant};
use vlean_record::Recorder;

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let index_bytes = match args.as_slice() {
        [_, _, _] => u64::MAX,
        [_, _, _, flag, mib] if flag == "--index-mib" => mib
            .to_string_lossy()
            .parse::<u64>()
            .wrap_err("expected a nonnegative integer for --index-mib")?
            .checked_mul(1 << 20)
            .ok_or_eyre("--index-mib is too large")?,
        _ => eyre::bail!("usage: vlean-record INPUT.ndjson|- OUTPUT.vreg WORKERS [--index-mib N]"),
    };
    let workers = args[2].to_string_lossy().parse()?;
    let start = Instant::now();
    let input: Box<dyn Read> = if args[0] == "-" {
        Box::new(std::io::stdin().lock())
    } else {
        Box::new(File::open(&args[0])?)
    };
    let (recorder, metadata) = Recorder::load(input)?;
    let skipped = &metadata.import.skipped;
    ensure!(skipped.units.is_empty() && skipped.unresolved.is_empty() && skipped.unsafe_or_partial.is_empty(),
        "incomplete input coverage ({} skipped units, {} unresolved dependencies, {:?} unsafe or partial)",
        skipped.units.len(), skipped.unresolved.len(), skipped.unsafe_or_partial);
    drop(metadata);
    eprintln!("Loaded input in {:.3}s", start.elapsed().as_secs_f64());
    let start = Instant::now();
    let stats = recorder.export_with_index_limit(Path::new(&args[1]), workers, index_bytes)?;
    eprintln!(
        "Exported {} units, {} unique rules in {} occurrences, {} unique derivations with {} premises in {:.3}s",
        stats.units,
        stats.unique_rules,
        stats.occurrences,
        stats.unique_nodes,
        stats.premises,
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
