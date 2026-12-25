use eyre::{ensure, Result};
use std::{fs::File, io::BufReader, path::Path, time::Instant};
use vlean_record::{Job, Recorder};

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(
        (4..=5).contains(&args.len()),
        "usage: vlean-record INPUT.ndjson (JOBS.json | --nodes=N) OUT_DIR WORKERS [MAX_ROWS]"
    );
    let workers = args[3].to_string_lossy().parse()?;
    let limit = args
        .get(4)
        .map(|arg| arg.to_string_lossy().parse())
        .transpose()?;
    let start = Instant::now();
    let (recorder, metadata) = Recorder::load(File::open(&args[0])?)?;
    let jobs: Vec<Job> = match args[1].to_string_lossy().strip_prefix("--nodes=") {
        Some(n) => metadata.groups(n.parse()?)?,
        None => serde_json::from_reader(BufReader::new(File::open(&args[1])?))?,
    };
    drop(metadata);
    let load = start.elapsed();
    let start = Instant::now();
    let archive = recorder.export(&jobs, workers, limit, Path::new(&args[2]))?;
    eprintln!(
        "Loaded input in {:.3}s, exported {} batches ({} rules) in {:.3}s",
        load.as_secs_f64(),
        jobs.len(),
        archive.batches().iter().map(|b| b.rows).sum::<usize>(),
        start.elapsed().as_secs_f64()
    );
    Ok(())
}
