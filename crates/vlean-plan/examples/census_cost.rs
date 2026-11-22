//! Padded K trace sizes for many recorded certificates with one key.
//!
//! `census_cost LIST` reads certificate paths, one per line, and prints one JSON
//! line per certificate. `padded_cells` is computed exactly as
//! `vlean_plan::cut::KernelCosts::measure` does: the sum of the padded trace
//! matrix lengths. The line also reports each present table's height, the
//! lifted interaction count, the stacked width and the verifying key's trace
//! height constraints. No proof is produced.
use eyre::{ensure, Result};
use openvm_stark_backend::{prover::stacked_pcs::StackedLayout, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde_json::json;
use std::{
    fs::File,
    io::{BufRead, BufReader, Write},
    path::Path,
    time::Instant,
};
use vlean_cert::{Certificate, Format};

fn main() -> Result<()> {
    let list = std::env::args()
        .nth(1)
        .ok_or_else(|| eyre::eyre!("usage: census_cost LIST"))?;
    let check = std::env::var_os("VLEAN_CENSUS_CHECK").is_some();
    let t = Instant::now();
    let circuit = vlean_circuit::KernelCircuit::new();
    let (_, vk) = circuit.keygen(&vlean_spike::Engine::new(
        app_params_with_100_bits_security(24),
    ));
    let params = &vk.inner.params;
    let mut out = std::io::stdout().lock();
    writeln!(
        out,
        "{}",
        json!({"params":{"l_skip":params.l_skip,"n_stack":params.n_stack,"w_stack":params.w_stack,
            "log_stacked_height":params.log_stacked_height(),
            "max_interaction_count":params.logup.max_interaction_count,
            "airs":vk.inner.per_air.len(),
            "trace_height_constraints":vk.inner.trace_height_constraints.len()},
            "keygen_seconds":t.elapsed().as_secs_f64()})
    )?;
    let costs = if check {
        Some(vlean_plan::cut::KernelCosts::new())
    } else {
        None
    };
    for line in BufReader::new(File::open(list)?).lines() {
        let file = line?;
        if file.is_empty() {
            continue;
        }
        let t = Instant::now();
        let path = Path::new(&file);
        let reader = BufReader::new(File::open(path)?);
        let c = if file.ends_with(".bin.zst") {
            Certificate::read(zstd::Decoder::new(reader)?, Format::Bincode, 1 << 30)?
        } else {
            let format = if file.ends_with(".bin") {
                Format::Bincode
            } else {
                Format::Json
            };
            Certificate::read(reader, format, 1 << 30)?
        };
        let read_seconds = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let traces = circuit.traces(&c, &vk)?;
        let trace_seconds = t.elapsed().as_secs_f64();
        let mut padded_cells = 0u64;
        let mut lifted = 0u128;
        let mut tables = vec![];
        let mut dims = vec![];
        let mut heights = vec![0usize; vk.inner.per_air.len()];
        let mut tallest = (0usize, 0usize);
        for (i, tr) in traces.iter().enumerate() {
            let Some(tr) = tr else { continue };
            let width = tr.matrix.width;
            let height = tr.matrix.values.len() / width.max(1);
            padded_cells += tr.matrix.values.len() as u64;
            let a = &vk.inner.per_air[i];
            let ints = a.num_interactions();
            lifted += (height.max(1 << params.l_skip) * ints) as u128;
            heights[i] = height;
            if height > tallest.1 {
                tallest = (i, height);
            }
            dims.push((width, height.ilog2() as usize));
            tables.push(json!([i, height, width, ints]));
        }
        dims.sort_by_key(|d| std::cmp::Reverse(d.1));
        let stacked_width = StackedLayout::new(params.l_skip, params.log_stacked_height(), dims)
            .map(|l| l.width() as i64)
            .unwrap_or(-1);
        let violated = vk
            .inner
            .trace_height_constraints
            .iter()
            .enumerate()
            .filter(|(_, lc)| {
                lc.coefficients
                    .iter()
                    .zip(&heights)
                    .map(|(&a, &h)| a as u128 * h as u128)
                    .sum::<u128>()
                    >= lc.threshold as u128
            })
            .map(|(k, _)| k)
            .collect::<Vec<_>>();
        if let Some(costs) = &costs {
            ensure!(
                costs.measure(&c)?.padded_cells == padded_cells,
                "padded cells differ from KernelCosts::measure"
            );
        }
        writeln!(
            out,
            "{}",
            json!({"cert":file,"rule_rows":c.rules.len(),"expressions":c.stores.expressions.rows.len(),
                "declaration_imports":c.declaration_imports().count(),
                "padded_cells":padded_cells,"tallest_table":circuit.air_name(tallest.0),
                "tallest_height":tallest.1,"lifted_interactions":lifted as u64,
                "stacked_width":stacked_width,"violated_height_constraints":violated,
                "tables":tables,"read_seconds":read_seconds,"trace_seconds":trace_seconds})
        )?;
        out.flush()?;
    }
    Ok(())
}
