//! Compare the recorded sizes of contiguous and registry-packed plans.
//! Builds and replays every proposed certificate. Nothing is proved.
use eyre::{ensure, Result};
use std::{fs, path::Path};
use vlean_plan::{plan_selected_in, Budget, Coverage, Mode, Selection, WorkerLimit};

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    ensure!(
        args.len() == 4 || args.len() == 5,
        "usage: overlap_packing EXPORT WORK_DIR ROWS MEMORY_MIB [REGISTRY]"
    );
    let run = Path::new(&args[1]);
    fs::create_dir_all(run)?;
    let budget = Budget {
        cuda_mib: None,
        rows: args[2].parse()?,
        memory_mib: args[3].parse()?,
    };
    let selection = Selection {
        registry: args.get(4).map(Into::into),
        ..Default::default()
    };
    // No thread has started yet, as required for forking the recorders.
    let (plan, timings) = unsafe {
        plan_selected_in(
            Path::new(&args[0]),
            run,
            &Coverage::default(),
            budget,
            Mode::Strict,
            None,
            &selection,
            Some(WorkerLimit::from_env()?),
        )?
    };
    timings.report_to_stderr();
    let sum = |f: fn(&vlean_plan::Batch) -> u64| plan.batches.iter().map(f).sum::<u64>();
    println!(
        "{}",
        serde_json::json!({
            "covered": plan.inventory.covered.len(),
            "excluded": plan.inventory.excluded.len(),
            "batches": plan.batches.len(),
            "rows": sum(|b| b.rows),
            "padded_cells": sum(|b| b.kernel_shape.map_or(0, |s| s.padded_cells)),
            "imports": sum(|b| b.imports.len() as u64),
            "after": plan.manifest.after_root,
        })
    );
    Ok(())
}
