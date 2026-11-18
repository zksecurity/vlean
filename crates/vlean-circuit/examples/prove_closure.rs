//! Prove a theorem from a lean4export file containing its dependency closure.
//! Run with EXPORT.ndjson THEOREM OUTPUT.proof.
use std::{fs::File, io::Cursor};

use eyre::{ensure, ContextCompat, Result};
use openvm_stark_backend::{codec::Encode, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR, PRIMS_AIR};
use vlean_spike::{kernel::circuit::prove, Engine};
use vlean_trace::{
    certificate::{emit_selected, Boundary},
    env,
};

fn main() -> Result<()> {
    // Match the recorder CLI's stack for deeply nested exported expressions.
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(run)?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

fn run() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let [input, theorem, output] = args.as_slice() else {
        eyre::bail!("expected EXPORT.ndjson THEOREM OUTPUT.proof")
    };
    let bytes = std::fs::read(input)?;
    let mut source = vlean_import::Import::new();
    source.read(Cursor::new(&bytes))?;
    let names: Vec<_> = source
        .decls
        .iter()
        .map(|d| source.name_string(d.name))
        .collect();
    let index = names
        .iter()
        .position(|n| n == theorem)
        .wrap_err("theorem absent from export")?;
    let expected_root = vlean_hash::export_tree(&[source.core(index as u32)]);
    let (env, decls) = env::load(Cursor::new(&bytes)).map_err(eyre::Report::msg)?;
    let boundary = Boundary::from_export(&env, &decls, &mut source)?;
    let mut cert = emit_selected(env, decls, boundary, &names, [0; 8])?;
    ensure!(cert.imports.is_empty(), "incomplete dependency closure");
    // Publish just the theorem. All underlying admission rows remain in the batch.
    let name = vlean_hash::to_u32s(&source.name_digest(source.decls[index].name));
    let slot = cert
        .slots
        .rows
        .iter()
        .find(|row| row.node.name == name)
        .wrap_err("missing theorem slot")?
        .id(cert.slots.providers)
        .wrap_err("invalid slot id")?;
    ensure!(cert.exports.contains(&slot), "missing theorem admission");
    cert.exports = vec![slot];
    let checked = vlean_refcheck::check(&cert)?;
    let engine = Engine::new(app_params_with_100_bits_security(20));
    let circuit = KernelCircuit::new();
    let (pk, vk) = circuit.keygen(&engine);
    let traces = circuit.traces(&cert, &vk)?;
    let proof = prove(&engine, &pk, &traces)?;
    engine
        .verify(&vk, &proof)
        .map_err(|e| eyre::eyre!("verification failed: {e:?}"))?;
    ensure!(proof.public_values[EXPORTS_AIR] == expected_root);
    ensure!(proof.public_values[IMPORTS_AIR] == vlean_hash::from_u32s(checked.import_chain));
    ensure!(proof.public_values[PRIMS_AIR] == vlean_hash::from_u32s(cert.prims));
    proof.encode(&mut File::create(output)?)?;
    println!(
        "{theorem}: verified, 0 imports, {} admissions in closure",
        names.len()
    );
    Ok(())
}
