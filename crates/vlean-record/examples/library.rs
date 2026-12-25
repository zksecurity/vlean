//! Measure one whole library without storing its registry. Emit and normalize
//! each term, then discard it. Errors are explicit and counted in the summary.
use eyre::{ensure, Result};
use serde_json::json;
use std::time::Instant;
use vlean_record::{members, registry::sample_rules, Job, Recorder};

fn main() -> Result<()> {
    let args: Vec<usize> = std::env::args()
        .skip(1)
        .map(|s| s.parse())
        .collect::<Result<_, _>>()?;
    let [workers] = args[..] else {
        eyre::bail!("usage: library WORKERS < INPUT.ndjson")
    };
    ensure!(workers > 0, "expected positive worker count");
    let start = Instant::now();
    let (recorder, metadata) = Recorder::load(std::io::stdin().lock())?;
    let meta = &metadata.import;
    let n = recorder.declarations().len();
    println!(
        "{}",
        json!({
            "units": n,
            "declarations": meta.decls.len(),
            "skipped_units": meta.skipped.units.len(),
            "unresolved": meta.skipped.unresolved.len(),
            "unsupported": meta.skipped.unsupported,
            "unsafe_or_partial": meta.skipped.unsafe_or_partial,
            "workers": workers,
            "load_s": start.elapsed().as_secs_f64()
        })
    );
    drop(metadata);
    let start = Instant::now();
    let jobs: Vec<_> = (0..n)
        .map(|i| Job {
            indices: vec![i],
            rows: 0,
        })
        .collect();
    recorder.run(&jobs, workers, |r, i| {
        let mut record = json!({"unit": i});
        match r.emit(&[i]) {
            Ok(cert) => {
                record["rows"] = json!(cert.rules.len());
                record["sample"] = json!(sample_rules(i, cert)?);
            }
            Err(f) => {
                record["error"] = json!(f.to_string());
                record["name"] = json!(r.name(members(&r.declarations()[i])[0]));
            }
        }
        record["elapsed_s"] = json!(start.elapsed().as_secs_f64());
        println!("{record}");
        Ok(())
    })?;
    println!("{}", json!({"record_s": start.elapsed().as_secs_f64()}));
    Ok(())
}
