use eyre::{bail, ensure, Result};
use std::{
    env, fs,
    io::{BufReader, Write},
    path::Path,
};
use vlean_verify::wire::{Document, Hex};
use vlean_zk_wrapper::{read_certificate, setup, verify, wrap};

fn main() -> Result<()> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, dir] if cmd == "setup" => setup(Path::new(dir)),
        [cmd, dir, input, out] if cmd == "wrap" => {
            ensure!(!Path::new(out).exists(), "output exists");
            let input = Path::new(input);
            let dir = Path::new(dir);
            let (after, proof) = match input.extension().and_then(|ext| ext.to_str()) {
                Some("vclaim" | "vlean") => {
                    let doc = Document::read(BufReader::new(fs::File::open(input)?))?;
                    ensure!(doc.before == Hex::empty(), "nonempty initial root");
                    let result = wrap(dir, doc.proof_bytes()?)?;
                    ensure!(result.0 == doc.after.digest(), "document root mismatch");
                    result
                }
                _ => wrap(dir, &fs::read(input)?)?,
            };
            fs::File::create_new(out)?.write_all(&proof)?;
            println!("{}", Hex::from(after));
            Ok(())
        }
        [cmd, dir, expected, proof] if cmd == "verify" => {
            let root: Hex = expected.parse()?;
            verify(Path::new(dir), root.digest(), &read_certificate(Path::new(proof))?)?;
            println!("{root}");
            Ok(())
        }
        _ => bail!("usage\n  vlean-zk-wrapper setup NEW_DIR\n  vlean-zk-wrapper wrap DIR JOIN PROOF.np\n  vlean-zk-wrapper verify DIR EXPECTED_ROOT PROOF.np"),
    }
}
