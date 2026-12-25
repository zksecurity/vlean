//! Sweep all admission units in export order. Print one JSON line per
//! completed interval so even a long run has inspectable progress.
use eyre::{ensure, Result};
use serde_json::json;
use std::time::Instant;
use vlean_record::{members, Recorder};

#[path = "library/sharing.rs"]
mod sharing;

fn main() -> Result<()> {
    let args: Vec<usize> = std::env::args()
        .skip(1)
        .map(|s| s.parse())
        .collect::<Result<_, _>>()?;
    let [workers, nodes, cap] = args[..] else {
        eyre::bail!("usage: library WORKERS NODES ROW_LIMIT < INPUT.ndjson")
    };
    ensure!(
        workers > 0 && nodes > 0 && cap > 0,
        "expected positive limits"
    );
    let start = Instant::now();
    let (recorder, metadata) = Recorder::load(std::io::stdin().lock())?;
    let groups = metadata.groups(nodes as u64)?;
    let meta = &metadata.import;
    println!(
        "{}",
        json!({
            "units": recorder.declarations().len(),
            "declarations": meta.decls.len(),
            "skipped_units": meta.skipped.units.len(),
            "unresolved": meta.skipped.unresolved.len(),
            "unsupported": meta.skipped.unsupported,
            "unsafe_or_partial": meta.skipped.unsafe_or_partial,
            "groups": groups.len(),
            "load_s": start.elapsed().as_secs_f64()
        })
    );
    drop(metadata);
    let start = Instant::now();
    recorder.run(&groups, workers, |worker, i| {
        sweep(worker, &groups[i].indices, cap, start);
        Ok(())
    })?;
    println!("{}", json!({"record_s":start.elapsed().as_secs_f64()}));
    Ok(())
}

fn sweep(r: &mut Recorder, indices: &[usize], cap: usize, clock: Instant) {
    if indices.is_empty() {
        return;
    }
    let start = Instant::now();
    let first = indices[0];
    let mut record = json!({"first":first,"units":indices.len()});
    match r.emit(indices, Some(cap), None) {
        Ok(cert) => {
            record["rows"] = json!(cert.rules.len());
            record["emit_s"] = json!(start.elapsed().as_secs_f64());
            record["typing"] = sharing::sample(&cert);
        }
        Err(f) if indices.len() > 1 => {
            // Keep the units before a failed admission together where possible.
            let cut = f
                .unit_usage
                .map(|(i, _)| i.max(1))
                .unwrap_or(indices.len() / 2);
            sweep(r, &indices[..cut], cap, clock);
            sweep(r, &indices[cut..], cap, clock);
            return;
        }
        Err(f) => {
            record["error"] = json!(f.error.to_string());
            record["limit"] = json!(f.row_limit_hit);
            record["name"] = json!(r.name(members(&r.declarations()[first])[0]));
        }
    }
    record["elapsed_s"] = json!(clock.elapsed().as_secs_f64());
    println!("{record}");
}
