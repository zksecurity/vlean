//! Focused cost and debugger run for one recorded plain admission.
use eyre::{ensure, Result};
use openvm_stark_backend::{codec::Encode, StarkEngine};
use openvm_stark_sdk::config::app_params_with_100_bits_security;
use serde_json::json;
use std::{fs::File, io::BufReader, path::Path, time::Instant};
use vlean_cert::{Certificate, Format};
use vlean_circuit::Engine;
use vlean_plan::{
    cut::{glue, split, KernelCosts},
    Budget,
};
use vlean_prove::{prove, proving_ctx, KernelTraces};

fn main() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let usage =
        "usage: judgment_cut CERT ROWS|quarter [--memory-mib MIB] [--prove-largest | --native]";
    let file = args.next().ok_or_else(|| eyre::eyre!(usage))?;
    let row_arg = args.next().ok_or_else(|| eyre::eyre!(usage))?;
    if row_arg == "piece-costs" {
        ensure!(args.next().is_none(), "unexpected piece-costs argument");
        let path = Path::new(&file);
        let legacy = || -> Result<vlean_plan::Plan> {
            Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
        };
        let plan = if path.file_name().is_some_and(|name| name == "plan.json") {
            match vlean_plan::pipeline::read_plan(path.parent().unwrap()) {
                Ok(plan) => plan,
                Err(stored_error) => legacy().map_err(|legacy_error| {
                    legacy_error
                        .wrap_err(format!("could not read saved job files: {stored_error:#}"))
                })?,
            }
        } else {
            legacy()?
        };
        let costs = KernelCosts::new();
        let mut result = vec![];
        for (i, piece) in &plan.pieces {
            let external;
            let cert = match &piece.certificate {
                Some(cert) => cert,
                None => {
                    let path = Path::new(&file)
                        .parent()
                        .unwrap()
                        .join("pieces")
                        .join(format!("{i}.bin"));
                    external = Certificate::read(
                        BufReader::new(File::open(path)?),
                        Format::Bincode,
                        1 << 30,
                    )?;
                    &external
                }
            };
            let measured = costs.measure(cert)?;
            ensure!(
                measured.padded_cells == piece.cost.padded_cells,
                "piece trace cost changed"
            );
            result.push(json!({"batch":i,"logical_batch":piece.logical_batch,"cost":measured}));
        }
        println!("{}", json!(result));
        return Ok(());
    }
    let mut memory_mib = 10240;
    let mut proof = false;
    let mut native = false;
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--prove-largest" => proof = true,
            "--native" => native = true,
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
    if row_arg == "cost" {
        println!("{}", json!(KernelCosts::new().measure(&c)?));
        return Ok(());
    }
    let rows = if row_arg == "quarter" {
        (c.rules.len() as u64).div_ceil(4)
    } else {
        row_arg.parse()?
    };
    let costs = KernelCosts::new();
    let full = costs.measure(&c)?;
    if native {
        ensure!(!proof, "choose either native measurement or proving");
        let checked = vlean_refcheck::check(&c)?;
        let addresses =
            |cores: &[vlean_refcheck::Core]| cores.iter().map(|c| c.address).collect::<Vec<_>>();
        let profile = |c: &Certificate, cost: &vlean_plan::cut::Cost| {
            json!({"cost":cost, "terms":c.stores.expressions.rows.len(),
                   "declaration_imports":c.declaration_imports().count()})
        };
        let mut result = json!({"unsplit":profile(&c,&full),
            "imports":addresses(&checked.imports),"exports":addresses(&checked.exports),
            "import_cores":checked.imports.iter().map(|c| vlean_hash::to_u32s(&c.digest())).collect::<Vec<_>>(),
            "export_cores":checked.exports.iter().map(|c| vlean_hash::to_u32s(&c.digest())).collect::<Vec<_>>(),
            "export_root":checked.export_root, "budget_rows":rows,"memory_mib":memory_mib});
        eprintln!(
            "replayed source: {} rows, {} padded cells",
            full.rows, full.padded_cells
        );
        if full.rows <= rows && 1700 + (full.padded_cells * 112).div_ceil(1 << 20) <= memory_mib {
            result["pieces"] = json!([profile(&c, &full)]);
        } else {
            let start = Instant::now();
            let pieces = split(
                &c,
                Budget {
                    cuda_mib: None,
                    rows,
                    memory_mib,
                },
                &costs,
            )?;
            let certs = pieces.iter().map(|p| &p.certificate).collect::<Vec<_>>();
            let combined = glue(&certs)?;
            ensure!(
                vlean_refcheck::check(&combined)?.exports == checked.exports,
                "glued declaration core"
            );
            result["pieces"] = json!(pieces
                .iter()
                .map(|p| profile(&p.certificate, &p.cost))
                .collect::<Vec<_>>());
            result["glue_seconds_including_cut"] = json!(start.elapsed().as_secs_f64());
        }
        println!("{result}");
        return Ok(());
    }
    let start = Instant::now();
    let pieces = split(
        &c,
        Budget {
            cuda_mib: None,
            rows,
            memory_mib,
        },
        &costs,
    )?;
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
