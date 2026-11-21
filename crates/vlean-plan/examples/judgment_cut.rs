//! Focused cost and debugger run for one recorded plain admission.
use eyre::{ensure, Result};
use openvm_stark_backend::{codec::Encode, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde_json::json;
use std::{fs::File, io::BufReader, path::Path, time::Instant};
use vlean_cert::{Certificate, Format};
use vlean_plan::{
    cut::{glue, split, KernelCosts},
    Budget,
};
use vlean_spike::{
    kernel::circuit::{prove, proving_ctx},
    Engine,
};

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let usage = "usage: judgment_cut CERT ROWS|quarter [--memory-mib MIB] [--prove-largest]";
    let file = args.next().ok_or_else(|| eyre::eyre!(usage))?;
    let row_arg = args.next().ok_or_else(|| eyre::eyre!(usage))?;
    let mut memory_mib = 10240;
    let mut proof = false;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--prove-largest" => proof = true,
            "--memory-mib" => {
                memory_mib = args.next().ok_or_else(|| eyre::eyre!(usage))?.parse()?
            }
            _ => eyre::bail!("{usage}"),
        }
    }
    let path = Path::new(&file);
    let c = Certificate::read(
        BufReader::new(File::open(path)?),
        if path.extension().is_some_and(|s| s == "bin") {
            Format::Bincode
        } else {
            Format::Json
        },
        1 << 30,
    )?;
    let rows = if row_arg == "quarter" {
        (c.rules.len() as u64).div_ceil(4)
    } else {
        row_arg.parse()?
    };
    let costs = KernelCosts::new();
    let full = costs.measure(&c)?;
    let start = Instant::now();
    let pieces = split(&c, Budget { rows, memory_mib }, &costs)?;
    let cut_seconds = start.elapsed().as_secs_f64();
    let certs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
    let combined = glue(&certs)?;
    ensure!(
        vlean_refcheck::check(&combined)?.exports == vlean_refcheck::check(&c)?.exports,
        "glued declaration core"
    );
    let circuit = vlean_circuit::KernelCircuit::new();
    let engine = Engine::new(app_params_with_100_bits_security(24));
    let (pk, vk) = circuit.keygen(&engine);
    let largest = pieces
        .iter()
        .enumerate()
        .max_by_key(|(_, p)| p.cost.padded_cells)
        .unwrap()
        .0;
    let mut samples = vec![];
    for (i, p) in pieces.iter().enumerate() {
        let traces = circuit.traces(&p.certificate, &vk)?;
        let t = Instant::now();
        engine.debug(&circuit.airs(), &proving_ctx(&traces));
        let mut sample = json!({"piece":i,"cost":p.cost,"debug_seconds":t.elapsed().as_secs_f64(),"imports":p.checked.imports.len(),"exports":p.checked.exports.len()});
        if proof && i == largest {
            let t = Instant::now();
            let proof = prove(&engine, &pk, &traces)?;
            engine
                .verify(&vk, &proof)
                .map_err(|e| eyre::eyre!("{e:?}"))?;
            ensure!(
                proof.public_values[vlean_circuit::EXPORTS_AIR]
                    == vlean_hash::from_u32s(p.checked.export_root)
                    && proof.public_values[vlean_circuit::IMPORTS_AIR]
                        == vlean_hash::from_u32s(p.checked.import_chain),
                "K commitments"
            );
            sample["proof_seconds"] = json!(t.elapsed().as_secs_f64());
            sample["proof_bytes"] = json!(proof.encode_to_vec()?.len());
        }
        samples.push(sample);
    }
    println!(
        "{}",
        json!({"source":file, "memory_mib":memory_mib,"unsplit":full,"budget_rows":rows,"cut_seconds":cut_seconds,"pieces":samples})
    );
    Ok(())
}
