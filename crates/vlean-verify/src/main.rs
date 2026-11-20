use eyre::{ensure, Result};
use std::{
    fs::{self, File},
    io::BufReader,
};
use vlean_verify::{Export, Verifier};
fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    let allow = args.next_if(|a| a == "--allow-conditional").is_some();
    if !allow {
        args.next_if(|a| a == "--require-unconditional");
    }
    let args: Vec<_> = args.collect();
    ensure!(
        (4..=5).contains(&args.len()),
        "usage: vlean-verify [--allow-conditional] EXPORT POLICY.json OPENING.json FINAL.proof [CLOSED-BASE.proof]"
    );
    let export = Export::read(BufReader::new(File::open(&args[0])?))?;
    let policy = serde_json::from_reader(File::open(&args[1])?)?;
    let prior = args.get(4).map(fs::read).transpose()?;
    let verifier = Verifier::local()?;
    let verify = if allow {
        Verifier::verify_allow_assumptions
    } else {
        Verifier::verify
    };
    let result = verify(
        &verifier,
        &export,
        &policy,
        &serde_json::from_reader(File::open(&args[2])?)?,
        &fs::read(&args[3])?,
        prior.as_deref(),
    )?;
    if result.conditional {
        eprintln!(
            "conditional result rests on {} premises; theorem among premises: {}",
            result.assumed_triples_in_leaf_order.len(),
            result
                .assumed_triples_in_leaf_order
                .iter()
                .any(|t| t.address == result.address && t.info == result.info)
        );
    }
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}
