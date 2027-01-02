use eyre::{ensure, OptionExt, Result, WrapErr};
use std::{
    fs::{self, File},
    io::Read,
    path::Path,
    time::Instant,
};
use vlean_record::{registry::DEFAULT_PARTITION_SIZE, Recorder};

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    const USAGE: &str = "usage: vlean-record INPUT.ndjson|- OUTPUT.vreg WORKERS [--partition-size N|all] [--index-mib N] [--units FILE | --standalone]";
    let [_, _, workers, flags @ ..] = args.as_slice() else {
        eyre::bail!(USAGE)
    };
    let workers: usize = workers.to_string_lossy().parse()?;
    ensure!(workers > 0, "expected a positive worker count");
    let mut index_bytes = None;
    let mut partition_size = None;
    let mut units = None;
    let mut standalone = false;
    let mut flags = flags.iter();
    while let Some(flag) = flags.next() {
        if flag == "--standalone" && !standalone {
            standalone = true;
            continue;
        }
        let value = flags.next().ok_or_eyre(USAGE)?;
        if flag == "--units" && units.is_none() {
            units = Some(read_units(Path::new(value))?);
            continue;
        }
        let value = value.to_string_lossy();
        if flag == "--index-mib" && index_bytes.is_none() {
            index_bytes = Some(
                value
                    .parse::<u64>()
                    .wrap_err("expected a nonnegative integer for --index-mib")?
                    .checked_mul(1 << 20)
                    .ok_or_eyre("--index-mib is too large")?,
            );
        } else if flag == "--partition-size" && partition_size.is_none() {
            partition_size = Some(if value == "all" {
                usize::MAX
            } else {
                value
                    .parse::<std::num::NonZeroUsize>()
                    .wrap_err("expected a positive integer or all for --partition-size")?
                    .get()
            });
        } else {
            eyre::bail!(USAGE)
        }
    }
    let partition_size = partition_size.unwrap_or(DEFAULT_PARTITION_SIZE);
    let start = Instant::now();
    ensure!(
        !standalone || units.is_none(),
        "a standalone recording requires the full export"
    );
    let path = Path::new(&args[1]);
    ensure!(
        !path.try_exists()?,
        "output already exists: {}",
        path.display()
    );
    let mut input: Box<dyn Read> = if args[0] == "-" {
        Box::new(std::io::stdin().lock())
    } else {
        Box::new(File::open(&args[0])?)
    };
    let mut export = Vec::new();
    let (recorder, metadata) = if standalone {
        input.read_to_end(&mut export)?;
        Recorder::load(export.as_slice())?
    } else {
        Recorder::load(input)?
    };
    let skipped = &metadata.import.skipped;
    ensure!(skipped.units.is_empty() && skipped.unresolved.is_empty() && skipped.unsafe_or_partial.is_empty(),
        "incomplete input coverage ({} skipped units, {} unresolved dependencies, {:?} unsafe or partial)",
        skipped.units.len(), skipped.unresolved.len(), skipped.unsafe_or_partial);
    drop(metadata);
    eprintln!("Loaded input in {:.3}s", start.elapsed().as_secs_f64());
    let start = Instant::now();
    let index_bytes = index_bytes.unwrap_or(u64::MAX);
    let stats = match units {
        Some(units) => {
            recorder.export_selected(path, &units, workers, partition_size, index_bytes)?
        }
        None if standalone => {
            let dir = path.with_extension(format!("recording-{}", std::process::id()));
            fs::create_dir(&dir)?;
            let raw = dir.join("graph.vreg");
            let complete = dir.join("standalone.vreg");
            let result = (|| -> Result<_> {
                let stats =
                    recorder.export_partitioned(&raw, workers, partition_size, index_bytes)?;
                vlean_dag::write_standalone(&complete, &export, File::open(&raw)?)?;
                // Publish only the finished recording, without replacing an existing file.
                fs::hard_link(&complete, path).wrap_err_with(|| format!("publish {path:?}"))?;
                Ok(stats)
            })();
            let _ = fs::remove_file(complete);
            let _ = fs::remove_file(raw);
            let cleanup = fs::remove_dir(&dir);
            let stats = result?;
            cleanup.wrap_err_with(|| format!("wrote {path:?} but could not remove {dir:?}"))?;
            stats
        }
        None => recorder.export_partitioned(path, workers, partition_size, index_bytes)?,
    };
    eprintln!(
        "Exported {} units in {} partitions, {} unique rules in {} occurrences, {} unique derivations with {} premises in {:.3}s",
        stats.units,
        stats.units.div_ceil(partition_size as u64),
        stats.unique_rules,
        stats.occurrences,
        stats.unique_nodes,
        stats.premises,
        start.elapsed().as_secs_f64()
    );
    Ok(())
}

/// Strictly increasing unit indices, one on each line. Checked before the
/// import, which can take minutes.
fn read_units(path: &Path) -> Result<Vec<usize>> {
    let text = std::fs::read_to_string(path)
        .wrap_err_with(|| format!("cannot read the units in {}", path.display()))?;
    let mut units: Vec<usize> = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let unit = line
            .parse()
            .wrap_err_with(|| format!("line {} of --units: expected a unit index", i + 1))?;
        ensure!(
            units.last().is_none_or(|&last| last < unit),
            "line {} of --units: indices must be strictly increasing",
            i + 1
        );
        units.push(unit);
    }
    ensure!(!units.is_empty(), "expected at least one index in --units");
    Ok(units)
}
