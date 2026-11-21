use eyre::{ensure, Result};
use std::{
    fs::{self, File},
    io::BufReader,
};
use vlean_verify::{Export, Verifier};
fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    let strict = if args.next_if(|a| a == "--strict-publication").is_some() {
        Some(
            args.next()
                .ok_or_else(|| eyre::eyre!("missing manifest path"))?,
        )
    } else {
        None
    };
    let allow = args.next_if(|a| a == "--allow-conditional").is_some();
    if !allow {
        args.next_if(|a| a == "--require-unconditional");
    }
    let args: Vec<_> = args.collect();
    ensure!(
        (4..=5).contains(&args.len()),
        "usage: vlean-verify [--strict-publication MANIFEST | --allow-conditional] EXPORT POLICY.json OPENING.json FINAL.proof [CLOSED-BASE.proof]"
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
    let opening = serde_json::from_reader(File::open(&args[2])?)?;
    let proof = fs::read(&args[3])?;
    let result = if let Some(path) = strict {
        ensure!(!allow && prior.is_none(), "strict publication requires E");
        let manifest = serde_json::from_reader(File::open(path)?)?;
        verifier.verify_publication(&export, &policy, &opening, &proof, &manifest)?
    } else {
        verify(
            &verifier,
            &export,
            &policy,
            &opening,
            &proof,
            prior.as_deref(),
        )?
    };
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
