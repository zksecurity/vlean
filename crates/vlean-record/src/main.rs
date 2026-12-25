use eyre::{ensure, Result};
use std::{fs::File, io::BufReader, path::Path, time::Instant};
use vlean_record::{Job, Recorder};

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ensure!(
        (4..=5).contains(&args.len()),
        "usage: vlean-record INPUT.ndjson JOBS.json OUT_DIR WORKERS [MAX_ROWS]"
    );
    let workers = args[3].to_string_lossy().parse()?;
    let limit = args
        .get(4)
        .map(|arg| arg.to_string_lossy().parse())
        .transpose()?;
    let jobs: Vec<Job> = serde_json::from_reader(BufReader::new(File::open(&args[1])?))?;
    let start = Instant::now();
    let (recorder, _) = Recorder::load(File::open(&args[0])?)?;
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
