// Diagnostic executable. It computes matrix dimensions without producing a proof.
use eyre::Result;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use std::{fs::File, io::BufReader};
use vlean_cert::{Certificate, Format};

fn main() -> Result<()> {
    let file = File::open(std::env::args().nth(1).unwrap())?;
    let size = file.metadata()?.len();
    let c = Certificate::read(BufReader::new(file), Format::Bincode, size)?;
    let circuit = vlean_circuit::KernelCircuit::new();
    let (_, vk) = circuit.keygen(&vlean_spike::Engine::new(
        app_params_with_100_bits_security(24),
    ));
    let tables = vlean_circuit::measure_layout(&circuit, &vk, c)?;
    let tables: Vec<_> = tables
        .into_iter()
        .map(|(name, h, w)| {
            let i = (0..vk.inner.per_air.len())
                .find(|&i| circuit.air_name(i) == Some(name.as_str()))
                .unwrap();
            (i, name, h, w)
        })
        .collect();
    let cells: usize = tables.iter().map(|(_, _, h, w)| h * w).sum();
    println!(
        "{}",
        serde_json::json!({"padded_cells":cells,"tables":tables})
    );
    Ok(())
}
