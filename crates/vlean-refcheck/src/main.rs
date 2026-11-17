use std::{
    env,
    ffi::OsStr,
    fs::File,
    io::BufReader,
    path::{Path, PathBuf},
    process::ExitCode,
};
use vlean_cert::{Certificate, Format};
use vlean_refcheck::{check_with_rank_bits, CheckedBatch, DEFAULT_RANK_BITS};

fn replay(path: &Path, rank_bits: u32) -> Result<CheckedBatch, Box<dyn std::error::Error>> {
    let format = if path.extension() == Some(OsStr::new("bin")) {
        Format::Bincode
    } else {
        Format::Json
    };
    let cert = Certificate::read(BufReader::new(File::open(path)?), format, 1 << 30)?;
    Ok(check_with_rank_bits(&cert, rank_bits)?)
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1).peekable();
    if args.peek().is_none_or(|arg| arg == "--help") {
        println!("Usage: vlean-refcheck [--rank-bits N] FILE...");
        return if args.peek().is_some() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    let mut rank_bits = DEFAULT_RANK_BITS;
    if args.peek().is_some_and(|arg| arg == "--rank-bits") {
        args.next();
        let Some(bits) = args.next().and_then(|n| n.to_str()?.parse().ok()) else {
            eprintln!("--rank-bits requires an integer");
            return ExitCode::FAILURE;
        };
        if args.peek().is_none() {
            eprintln!("expected a certificate path");
            return ExitCode::FAILURE;
        }
        rank_bits = bits;
    }
    let mut success = true;
    for path in args.map(PathBuf::from) {
        match replay(&path, rank_bits) {
            Ok(batch) => {
                let root: String = batch
                    .export_root
                    .iter()
                    .map(|limb| format!("{limb:08x}"))
                    .collect();
                println!(
                    "{}: checked {} exports conditional on {} imports; export root {root}",
                    path.display(),
                    batch.exports.len(),
                    batch.imports.len(),
                );
            }
            Err(error) => {
                eprintln!("{}: {error}", path.display());
                success = false;
            }
        }
    }
    if success {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
