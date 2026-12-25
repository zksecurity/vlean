use eyre::{ensure, Result};
use std::{fs::File, io::Read, path::Path, time::Instant};
use vlean_record::Recorder;

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(
        (3..=4).contains(&args.len()),
        "usage: vlean-record INPUT.ndjson|- OUTPUT.vreg WORKERS [MAX_ROWS_PER_UNIT]"
    );
    let workers = args[2].to_string_lossy().parse()?;
    let limit = args
        .get(3)
        .map(|arg| arg.to_string_lossy().parse())
        .transpose()?;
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
    let stats = recorder.export(Path::new(&args[1]), workers, limit)?;
    eprintln!(
        "Exported {} units, {} unique rules in {} occurrences in {:.3}s",
        stats.units,
        stats.unique_rules,
        stats.occurrences,
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
