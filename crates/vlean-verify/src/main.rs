use eyre::{eyre, Result};
use std::{
    fs::{self, File},
    io::BufReader,
};
use vlean_verify::{Export, Verifier};
fn main() -> Result<()> {
    let [export, policy, opening, proof]: [String; 4] = std::env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| eyre!("usage: vlean-verify EXPORT POLICY.json OPENING.json FINAL.proof"))?;
    let export = Export::read(BufReader::new(File::open(export)?))?;
    Verifier::local()?.verify(
        &export,
        &serde_json::from_reader(File::open(policy)?)?,
        &serde_json::from_reader(File::open(opening)?)?,
        &fs::read(proof)?,
    )?;
    println!("verified theorem");
    Ok(())
}
