//! Instrument the same production K path as census_prove using existing backend spans.
use eyre::{ensure, Result};
use openvm_stark_backend::{codec::Encode, prover::stacked_pcs::StackedLayout, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde_json::json;
use std::{
    fs::File,
    io::BufReader,
    sync::{Arc, Mutex},
    time::{Instant, SystemTime, UNIX_EPOCH},
};
use tracing::{span::Attributes, Id, Subscriber};
use tracing_subscriber::{
    filter::filter_fn,
    layer::{Context, Layer},
    prelude::*,
    registry::LookupSpan,
};
use vlean_cert::{Certificate, Format};
use vlean_spike::{kernel::circuit::prove, Engine};

const SPANS: &[&str] = &[
    "stark_prove_excluding_trace",
    "prover.main_trace_commit",
    "trace_commit_cpu",
    "eval_to_coeff_phase",
    "transpose_to_rm",
    "dft_batch",
    "row_hash",
    "digest_layers",
    "prove_zerocheck_and_logup",
    "fractional_sumcheck",
    "prover.batch_constraints.mle_rounds",
    "prove_stacked_opening_reduction",
    "prove_whir_opening_cpu",
    "whir_mle_conversion",
    "whir_f_evals_batch",
    "whir_sumcheck",
    "whir_dft_merkle",
    "whir_w_evals_accum",
    "merkle_tree",
    "grind for proof-of-work witness",
];

type Times = Arc<Mutex<Vec<(&'static str, f64, f64)>>>;
struct Timings {
    epoch: Instant,
    finished: Times,
}
struct Start(f64);

impl<S: Subscriber + for<'a> LookupSpan<'a>> Layer<S> for Timings {
    fn on_new_span(&self, _: &Attributes<'_>, id: &Id, ctx: Context<'_, S>) {
        ctx.span(id)
            .unwrap()
            .extensions_mut()
            .insert(Start(self.epoch.elapsed().as_secs_f64()));
    }

    fn on_close(&self, id: Id, ctx: Context<'_, S>) {
        let end = self.epoch.elapsed().as_secs_f64();
        let span = ctx.span(&id).unwrap();
        let start = span.extensions().get::<Start>().unwrap().0;
        self.finished
            .lock()
            .unwrap()
            .push((span.name(), start, end));
    }
}

fn main() -> Result<()> {
    let main_start = Instant::now();
    let enter_ns = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let launch_ns: u128 = std::env::var("VLEAN_K_LAUNCH_NS")?.parse()?;
    let startup_seconds = (enter_ns - launch_ns) as f64 / 1e9;
    let mut args = std::env::args().skip(1);
    let path = args
        .next()
        .ok_or_else(|| eyre::eyre!("expected certificate path"))?;
    let expected_cells: usize = args
        .next()
        .ok_or_else(|| eyre::eyre!("expected cell count"))?
        .parse()?;
    let finished = Times::default();
    let timer = Timings {
        epoch: main_start,
        finished: Arc::clone(&finished),
    };
    tracing_subscriber::registry()
        .with(timer.with_filter(filter_fn(|m| m.is_span() && SPANS.contains(&m.name()))))
        .init();

    let t = Instant::now();
    let k = vlean_circuit::KernelCircuit::new();
    let e = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = k.keygen(&e);
    let keygen_seconds = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let cert = Certificate::read(BufReader::new(File::open(&path)?), Format::Bincode, 1 << 30)?;
    let read_seconds = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let checked = vlean_refcheck::check(&cert)?;
    let replay_seconds = t.elapsed().as_secs_f64();
    let rule_rows = cert.rules.len();

    let t = Instant::now();
    let traces = k.traces(&cert, &vk)?;
    drop(cert);
    let trace_seconds = t.elapsed().as_secs_f64();
    let params = &vk.inner.params;
    let mut dims = vec![];
    let mut tables = vec![];
    let mut padded_cells = 0;
    let mut lifted_interactions = 0;
    for (i, trace) in traces.iter().enumerate() {
        let Some(trace) = trace else { continue };
        let w = trace.matrix.width;
        let h = trace.matrix.values.len() / w;
        let interactions = vk.inner.per_air[i].num_interactions();
        padded_cells += trace.matrix.values.len();
        lifted_interactions += h.max(1 << params.l_skip) * interactions;
        dims.push((w, h.ilog2() as usize));
        tables.push(json!([i, k.air_name(i), h, w, interactions]));
    }
    dims.sort_by_key(|d| std::cmp::Reverse(d.1));
    let width = StackedLayout::new(params.l_skip, params.log_stacked_height(), dims)?.width();
    ensure!(
        padded_cells == expected_cells && padded_cells <= 130_460_776,
        "unexpected layout: {padded_cells}"
    );

    let t = Instant::now();
    let proof = prove(&e, &pk, &traces)?;
    let prove_seconds = t.elapsed().as_secs_f64();
    drop(traces);
    let t = Instant::now();
    e.verify(&vk, &proof).map_err(|e| eyre::eyre!("{e:?}"))?;
    ensure!(
        proof.public_values[vlean_circuit::EXPORTS_AIR]
            == vlean_hash::from_u32s(checked.export_root)
            && proof.public_values[vlean_circuit::IMPORTS_AIR]
                == vlean_hash::from_u32s(checked.import_chain),
        "K commitments"
    );
    let verify_seconds = t.elapsed().as_secs_f64();

    println!(
        "{}",
        json!({
            "cert":path, "rule_rows":rule_rows, "padded_cells":padded_cells, "stack_width":width,
            "stack_log_height":params.log_stacked_height(), "l_skip":params.l_skip,
            "log_blowup":params.log_blowup, "lifted_interactions":lifted_interactions, "tables":tables,
            "startup_seconds":startup_seconds, "keygen_seconds":keygen_seconds, "read_seconds":read_seconds,
            "replay_seconds":replay_seconds, "trace_seconds":trace_seconds, "prove_seconds":prove_seconds,
            "verify_seconds":verify_seconds, "verified":true, "proof_bytes":proof.encode_to_vec()?.len(),
            "spans":*finished.lock().unwrap()
        })
    );
    Ok(())
}
