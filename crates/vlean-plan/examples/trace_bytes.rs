//! Write a framed sequence of every K trace cell and public value for comparison with sha256sum.
use std::fs::File;
use std::io::{self, BufReader, BufWriter, Write};
use vlean_prove::KernelTraces;

use eyre::Result;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use p3_field::PrimeField32;
use vlean_cert::{Certificate, Format};
use vlean_circuit::Engine;

fn main() -> Result<()> {
    let cert = std::env::args_os()
        .nth(1)
        .ok_or_else(|| eyre::eyre!("usage: trace_bytes CERT"))?;
    let cert = Certificate::read(BufReader::new(File::open(cert)?), Format::Bincode, 1 << 30)?;
    let circuit = vlean_circuit::KernelCircuit::new();
    let (_, vk) = circuit.keygen(&Engine::new(app_params_with_100_bits_security(24)));
    let mut out = BufWriter::new(io::stdout().lock());
    let start = std::time::Instant::now();
    let traces = circuit.traces_owned(cert, &vk)?;
    let seconds = start.elapsed().as_secs_f64();
    let commitment = |air: usize| -> String {
        traces[air]
            .as_ref()
            .unwrap()
            .public_values
            .iter()
            .map(|v| format!("{:08x}", v.as_canonical_u32()))
            .collect()
    };
    eprintln!(
        "{}",
        serde_json::json!({"trace_seconds":seconds,
        "imports":commitment(vlean_circuit::IMPORTS_AIR),
        "exports":commitment(vlean_circuit::EXPORTS_AIR)})
    );
    for trace in traces {
        out.write_all(&[u8::from(trace.is_some())])?;
        if let Some(trace) = trace {
            for n in [
                trace.matrix.width,
                trace.matrix.values.len(),
                trace.public_values.len(),
            ] {
                out.write_all(&(n as u64).to_le_bytes())?;
            }
            for v in trace.matrix.values.iter().chain(&trace.public_values) {
                out.write_all(&v.as_canonical_u32().to_le_bytes())?;
            }
        }
    }
    out.flush()?;
    Ok(())
}
