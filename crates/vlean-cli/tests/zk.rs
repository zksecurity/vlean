#![cfg(feature = "zk")]

mod support;

use eyre::Result;
use serde_json::{json, Value};
use std::{fs, path::Path, process::Command};
use vlean_verify::wire::Hex;

fn cli(dir: &Path, args: &[&str], code: i32) -> Result<Value> {
    let output = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .env("XDG_CACHE_HOME", dir.join("cache"))
        .arg("--json")
        .args(args)
        .output()?;
    assert_eq!(
        output.status.code(),
        Some(code),
        "{args:?}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    if output.stdout.is_empty() {
        return Ok(Value::Null);
    }
    Ok(serde_json::from_slice(&output.stdout)?)
}

#[test]
fn zk_requires_setup_and_an_external_canonical_root() -> Result<()> {
    support::in_scratch(|dir| {
        let root = Hex::empty().to_string();
        let cache = dir
            .join("cache/vlean/zk")
            .join(vlean_zk_wrapper::CIRCUIT_ID);
        fs::write(dir.join("bad.vzk"), b"bad")?;
        let verify = |r: &str, code| cli(&dir, &["zk", "verify", "bad.vzk", "--root", r], code);
        verify(&root, 2)?;
        assert!(!cache.exists());
        fs::create_dir_all(&cache)?;
        // A verifier installation only needs the verification key.
        fs::write(cache.join("wrapper.pkv"), b"substituted")?;
        cli(&dir, &["zk", "setup"], 2)?;
        cli(&dir, &["zk", "verify", "bad.vzk"], 2)?;
        verify(&"f".repeat(64), 2)?;
        assert_eq!(verify(&root, 1)?, json!({"result":"rejected"}));
        fs::File::create(dir.join("bad.vzk"))?
            .set_len(vlean_zk_wrapper::vzk::MAX_BYTES as u64 + 1)?;
        assert_eq!(verify(&root, 1)?, json!({"result":"rejected"}));
        Ok(())
    })
}

#[test]
fn wrap_preserves_existing_files_and_rejects_bad_keys() -> Result<()> {
    support::in_scratch(|dir| {
        let input = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../examples/riemann-hypothesis/riemannHypothesis.vclaim");
        fs::copy(input, dir.join("input.vclaim"))?;
        let args = ["wrap", "input.vclaim", "--keys", "keys", "-o", "output.vzk"];
        cli(&dir, &args, 2)?;
        fs::create_dir(dir.join("keys"))?;
        fs::write(dir.join("keys/wrapper.pkv"), b"wrong key")?;
        fs::write(dir.join("keys/wrapper.nps"), b"wrong scheme")?;
        cli(&dir, &args, 1)?;
        assert!(!dir.join("output.vzk").exists());
        fs::write(dir.join("output.vzk"), b"previous")?;
        cli(&dir, &args, 2)?;
        assert_eq!(fs::read(dir.join("output.vzk"))?, b"previous");
        Ok(())
    })
}

#[test]
#[ignore = "requires systemd, zk-wrapper/target/keys and two full-size proofs"]
fn prune_wrap_and_verify() -> Result<()> {
    use openvm_stark_backend::proof::Proof;
    use p3_field::PrimeField32;
    use std::os::unix::fs::PermissionsExt;
    use vlean_circuit::SC;
    use vlean_join::VerifyingKeys;
    use vlean_verify::wire::Document;

    support::in_scratch(|dir| {
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let keys = repo.join("zk-wrapper/target/keys");
        let keys = keys.to_str().unwrap();
        let export = repo.join("tests/lean/PhaseA.ndjson");
        cli(
            &dir,
            &[
                "prove",
                export.to_str().unwrap(),
                "--work-dir",
                "prove.work",
                "--rows",
                "4096",
                "-o",
                "all.vlean",
            ],
            0,
        )?;
        let plan = cli(
            &dir,
            &["prune", "all.vlean", "useAxiom", "idProof", "--dry-run"],
            0,
        )?;
        let root = plan["output"]["root"].as_str().unwrap();
        let original = plan["input"]["root"].as_str().unwrap();
        // The single-batch publication takes two identity lifts at the root.
        // Keep both proofs in one test so their memory peaks never overlap.
        let doc = Document::load(&dir.join("all.vlean"))?;
        let child = Proof::<SC>::decode_from_bytes_using_vk(
            &VerifyingKeys::embedded()?.first().inner,
            doc.proof_bytes()?,
        )?;
        assert_eq!(child.public_values[0][49].as_canonical_u32(), 0);
        let full = cli(
            &dir,
            &["wrap", "all.vlean", "-o", "all.vzk", "--keys", keys],
            0,
        )?;
        assert_eq!(full["after"], original);
        let publication = cli(
            &dir,
            &[
                "prune",
                "all.vlean",
                "useAxiom",
                "idProof",
                "-o",
                "pair.vlean",
            ],
            0,
        )?;
        assert_eq!(publication["after"], root);
        assert_eq!(
            fs::metadata(dir.join("pair.vlean"))?.permissions().mode() & 0o077,
            0
        );
        // Opening just one theorem still carries the Join for the whole pair.
        cli(
            &dir,
            &["open", "pair.vlean", "idProof", "-o", "one.vclaim"],
            0,
        )?;
        let proof = cli(
            &dir,
            &["wrap", "one.vclaim", "-o", "pair.vzk", "--keys", keys],
            0,
        )?;
        assert_eq!(proof["after"], root);
        assert_eq!(proof["bytes"], fs::metadata(dir.join("pair.vzk"))?.len());
        let verifier = dir
            .join("cache/vlean/zk")
            .join(vlean_zk_wrapper::CIRCUIT_ID);
        fs::create_dir_all(&verifier)?;
        fs::copy(
            Path::new(keys).join("wrapper.pkv"),
            verifier.join("wrapper.pkv"),
        )?;
        let verify = |r: &str, code| cli(&dir, &["zk", "verify", "pair.vzk", "--root", r], code);
        assert_eq!(verify(root, 0)?, json!({"result":"accepted","after":root}));
        assert_eq!(
            verify(plan["selected"][1]["root"].as_str().unwrap(), 1)?,
            json!({"result":"rejected"})
        );
        assert_eq!(verify(original, 1)?, json!({"result":"rejected"}));
        let mut bytes = fs::read(dir.join("pair.vzk"))?;
        bytes.push(0);
        fs::write(dir.join("pair.vzk"), bytes)?;
        assert_eq!(verify(root, 1)?, json!({"result":"rejected"}));
        Ok(())
    })
}
