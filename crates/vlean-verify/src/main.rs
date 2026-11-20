use eyre::{ensure, Result};
use std::{
    fs::{self, File},
    io::BufReader,
};
use vlean_verify::{Export, Verifier};
fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1).peekable();
    let unconditional = args.next_if(|a| a == "--require-unconditional").is_some();
    let args: Vec<_> = args.collect();
    ensure!(
        (4..=5).contains(&args.len()),
        "usage: vlean-verify [--require-unconditional] EXPORT POLICY.json OPENING.json FINAL.proof [CLOSED-BASE.proof]"
    );
    let export = Export::read(BufReader::new(File::open(&args[0])?))?;
    let policy = serde_json::from_reader(File::open(&args[1])?)?;
    let prior = args.get(4).map(fs::read).transpose()?;
    let result = Verifier::local()?.verify(
        &export,
        &policy,
        &serde_json::from_reader(File::open(&args[2])?)?,
        &fs::read(&args[3])?,
        prior.as_deref(),
    )?;
    if unconditional {
        result.require_unconditional()?;
    }
    println!("{}", serde_json::to_string(&result)?);
    Ok(())
}
