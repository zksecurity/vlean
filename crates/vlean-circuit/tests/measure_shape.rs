//! Measure either shape estimation or full trace construction on a saved certificate.

use std::{env, fs, io::BufReader, time::Instant};
use vlean_prove::KernelTraces;

use eyre::Result;
use openvm_stark_backend::StarkEngine;
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_cert::{Certificate, Format};
use vlean_circuit::Engine;
use vlean_circuit::KernelCircuit;

#[test]
#[ignore = "requires a saved certificate and a dedicated systemd memory scope"]
fn measure_shape() -> Result<()> {
    let cert = env::var("VLEAN_SHAPE_CERTIFICATE")?;
    let full = env::var_os("VLEAN_SHAPE_FULL_TRACE").is_some();
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(move || -> Result<()> {
            let cert = Certificate::read(
                BufReader::new(fs::File::open(cert)?),
                Format::Bincode,
                1 << 30,
            )?;
            let circuit = KernelCircuit::new();
            let engine = Engine::new(app_params_with_100_bits_security(24));
            let (_, vk) = circuit.keygen(&engine);
            fs::write("/proc/self/clear_refs", b"5")?;
            let start = Instant::now();
            let (cells, leaves, traces) = if full {
                let traces = circuit.traces_owned(cert, &vk)?;
                let mut cells = 0;
                let mut lifted = 0u64;
                for (trace, key) in traces.iter().zip(&vk.inner.per_air) {
                    let Some(trace) = trace else { continue };
                    let m = &trace.matrix;
                    cells += m.values.len() as u64;
                    lifted += ((m.values.len() / m.width).max(1 << vk.inner.params.l_skip)
                        * key.num_interactions()) as u64;
                }
                (cells, (lifted + 1).next_power_of_two(), Some(traces))
            } else {
                let (cells, leaves, _) = circuit.measure_shape_owned(cert, &vk)?;
                (cells, leaves, None)
            };
            let seconds = start.elapsed().as_secs_f64();
            let status = fs::read_to_string("/proc/self/status")?;
            let peak = status
                .lines()
                .find(|line| line.starts_with("VmHWM:"))
                .unwrap();
            println!("full={full} seconds={seconds:.6} cells={cells} leaves={leaves} {peak}");
            drop(traces);
            Ok(())
        })?
        .join()
        .expect("shape worker panicked")
}
