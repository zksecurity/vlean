//! Measure repeated warm recordings. No serialization or replay in the timed path.
use eyre::{ensure, Result};
use std::{fs::File, io::BufReader, time::Instant};
use vlean_record::{Job, Recorder};

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(
        args.len() >= 3,
        "usage: throughput INPUT.ndjson (JOBS.json | --all) WORKERS..."
    );
    let start = Instant::now();
    let (recorder, _) = Recorder::load(File::open(&args[0])?)?;
    eprintln!("Loaded input in {:.3}s", start.elapsed().as_secs_f64());
    let jobs: Vec<Job> = if args[1] == "--all" {
        (0..recorder.declarations().len())
            .map(|i| Job {
                indices: vec![i],
                rows: 0,
            })
            .collect()
    } else {
        serde_json::from_reader(BufReader::new(File::open(&args[1])?))?
    };
    println!("workers,batches,rows,wall_s,sum_emit_s,rows_per_second");
    for w in &args[2..] {
        let workers = w.parse()?;
        let start = Instant::now();
        let results = recorder.record(&jobs, workers, |_, _| Ok(()))?;
        let wall = start.elapsed().as_secs_f64();
        let rows: usize = results.iter().map(|r| r.rows).sum();
        let emit: f64 = results.iter().map(|r| r.elapsed.as_secs_f64()).sum();
        println!(
            "{workers},{},{rows},{wall:.3},{emit:.3},{:.0}",
            results.len(),
            rows as f64 / wall
        );
        for (i, result) in results.iter().enumerate() {
            eprintln!(
                "{workers},{i},{},{:.6}",
                result.rows,
                result.elapsed.as_secs_f64()
            );
        }
    }
    Ok(())
}
