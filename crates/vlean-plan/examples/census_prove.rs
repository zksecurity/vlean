//! Prove and verify the unsplit K trace of one recorded certificate.
//!
//! `census_prove CERT` mirrors the `kernel` worker of `vlean-plan run`: the
//! production key (`app_params_with_100_bits_security(24)`), trace generation,
//! moving the certificate and traces into the prover. It skips the planner's memory
//! preflight so that a trace above the 10,240 MiB budget can be measured in a
//! larger bounded scope. It prints the padded cells, stage times and proof size.
use eyre::{ensure, Result};
use openvm_stark_backend::{codec::Encode, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde_json::json;
use std::{fs::File, io::BufReader, path::Path, time::Instant};
use vlean_cert::{Certificate, Format};
use vlean_spike::{kernel::circuit::prove_owned, Engine};

fn main() -> Result<()> {
    let file = std::env::args()
        .nth(1)
        .ok_or_else(|| eyre::eyre!("usage: census_prove CERT"))?;
    let t = Instant::now();
    let k = vlean_circuit::KernelCircuit::new();
    let e = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = k.keygen(&e);
    let keygen_seconds = t.elapsed().as_secs_f64();
    let path = Path::new(&file);
    let cert = Certificate::read(BufReader::new(File::open(path)?), Format::Bincode, 1 << 30)?;
    let checked = vlean_refcheck::check(&cert)?;
    let rule_rows = cert.rules.len();
    let t = Instant::now();
    let ts = k.traces_owned(cert, &vk)?;
    let trace_seconds = t.elapsed().as_secs_f64();
    let cells: u64 = ts
        .iter()
        .flatten()
        .map(|t| t.matrix.values.len() as u64)
        .sum();
    eprintln!("traces: {cells} padded cells in {trace_seconds:.2} s");
    let t = Instant::now();
    let proof = prove_owned(&e, &pk, ts)?;
    let prove_seconds = t.elapsed().as_secs_f64();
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
        json!({"cert":file,"rule_rows":rule_rows,"padded_cells":cells,"keygen_seconds":keygen_seconds,
            "trace_seconds":trace_seconds,"prove_seconds":prove_seconds,"verify_seconds":verify_seconds,
            "proof_bytes":proof.encode_to_vec()?.len()})
    );
    Ok(())
}
