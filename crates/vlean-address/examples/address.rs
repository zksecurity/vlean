//! Print the address of declarations in an export.
//!
//! ```text
//! cargo run --example address -- examples/PhaseA.ndjson useAxiom polyId
//! cargo run --example address -- examples/PhaseA.ndjson
//! ```
//!
//! With names, print each address. Without, list every declaration of the export.
use std::{env, error::Error, fs::File, io::BufReader, process::ExitCode};
use vlean_address::{Export, Name};

fn run(path: &str, names: &[String]) -> Result<(), Box<dyn Error>> {
    let export = Export::read(BufReader::new(File::open(path)?))?;
    let mut resolver = export.resolver();
    if names.is_empty() {
        for declaration in export.declarations() {
            match resolver.resolve(declaration.name()) {
                Ok(resolved) => println!(
                    "{} {:?} {}",
                    resolved.address(),
                    resolved.kind(),
                    declaration.name()
                ),
                // Unsafe and partial declarations are listed and have no address.
                Err(error) => eprintln!("{}: {error}", declaration.name()),
            }
        }
    }
    for name in names {
        let name: Name = name.parse()?;
        println!("{}", resolver.address(&name)?);
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let Some((path, names)) = args.split_first() else {
        eprintln!("usage: address <export.ndjson> [name]...");
        return ExitCode::from(2);
    };
    match run(path, names) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}
