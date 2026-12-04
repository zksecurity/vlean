//! Debug certificate traces and print the two batch commitments.
//! With `--scan`, also emit each import core for a provider audit.
//! With `--index`, list the cores of the declarations in a Lean export.

use std::{
    fs::File,
    io::BufReader,
    path::{Path, PathBuf},
};

use eyre::{ensure, Result, WrapErr};
use openvm_stark_backend::{
    keygen::types::MultiStarkVerifyingKey, test_utils::test_system_params_small, AirRef,
    StarkEngine,
};
use p3_matrix::Matrix;
use vlean_cert::{Certificate, Format};
use vlean_circuit::{KernelCircuit, EXPORTS_AIR, IMPORTS_AIR};
use vlean_hash::{self as hash, Digest, F};
use vlean_prove::KernelTraces;
use vlean_spike::{kernel::circuit::proving_ctx, Engine, SC};

fn hex(digest: Digest) -> String {
    hash::to_u32s(&digest)
        .iter()
        .map(|x| format!("{x:08x}"))
        .collect()
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    if args.peek().is_some_and(|arg| arg == "--index") {
        args.next();
        let path = args
            .next()
            .map(PathBuf::from)
            .ok_or_else(|| eyre::eyre!("--index requires a Lean export"))?;
        ensure!(args.next().is_none(), "--index accepts one Lean export");
        return index(&path);
    }
    let scan = args.peek().is_some_and(|arg| arg == "--scan");
    if scan {
        args.next();
    }
    ensure!(
        args.peek().is_some(),
        "usage: cargo run -p vlean-circuit --release --example replay -- [--scan] CERT..."
    );
    let engine = Engine::new(test_system_params_small(2, 17, 3));
    let circuit = KernelCircuit::new();
    let (_, vk) = circuit.keygen(&engine);
    let airs = circuit.airs();
    let mut errors = 0;
    for path in args.map(PathBuf::from) {
        if let Err(error) = replay(&path, scan, &engine, &circuit, &vk, &airs) {
            eprintln!("{}: {error:#}", path.display());
            errors += 1;
        }
    }
    ensure!(errors == 0, "{errors} certificates failed");
    Ok(())
}

fn replay(
    path: &Path,
    scan: bool,
    engine: &Engine,
    circuit: &KernelCircuit,
    vk: &MultiStarkVerifyingKey<SC>,
    airs: &[AirRef<SC>],
) -> Result<()> {
    let format = if path.extension().is_some_and(|e| e == "bin") {
        Format::Bincode
    } else {
        Format::Json
    };
    let cert = Certificate::read(BufReader::new(File::open(path)?), format, 1 << 30)
        .wrap_err_with(|| path.display().to_string())?;
    let traces = circuit
        .traces(&cert, vk)
        .wrap_err_with(|| path.display().to_string())?;
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        engine.debug(airs, &proving_ctx(&traces))
    }));
    ensure!(run.is_ok(), "AIR debug failed for {}", path.display());
    let pv = |air: usize| {
        let limbs: &[F] = &traces[air].as_ref().unwrap().public_values;
        hex(limbs.try_into().unwrap())
    };
    if scan {
        ensure!(
            cert.exports.len() == 1,
            "--scan expects exactly one export per certificate"
        );
        let imports = cert
            .imports
            .iter()
            .map(|i| {
                hex(hash::core(
                    &hash::from_u32s(i.address),
                    &hash::from_u32s(i.info),
                    &hash::from_u32s(i.axioms),
                ))
            })
            .collect::<Vec<_>>()
            .join(",");
        println!(
            "{}\t{}\t{}\t{}\t{}",
            path.display(),
            traces.iter().flatten().count(),
            traces
                .iter()
                .flatten()
                .map(|trace| trace.matrix.height())
                .sum::<usize>(),
            pv(EXPORTS_AIR),
            imports
        );
    } else {
        println!(
            "{}: imports {} exports {}",
            path.display(),
            pv(IMPORTS_AIR),
            pv(EXPORTS_AIR)
        );
    }
    Ok(())
}

fn index(path: &Path) -> Result<()> {
    let mut imported = vlean_import::Import::new();
    imported.read(BufReader::with_capacity(1 << 20, File::open(path)?))?;
    for i in 0..imported.decls.len() {
        let d = &imported.decls[i];
        let name = imported.name_string(d.name);
        let kind = format!("{:?}", d.kind);
        let core = imported.core(i as u32);
        println!("{name}\t{kind}\t{}", hex(core));
    }
    Ok(())
}
