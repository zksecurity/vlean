#![cfg(feature = "zk")]

mod support;

use eyre::Result;
use serde_json::{json, Value};
use std::{fs, path::Path, process::Command};
use vlean_verify::{
    wire::{self, AxiomPolicy, Document, Hex, Kind, Options, Record},
    DeclarationIndex, Export,
};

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
        // A decodable envelope with matching public inputs reaches the key
        // check. Reject the replacement before interpreting its contents.
        let mut bytes = b"VLEANZK\x01\x08".to_vec();
        for limb in vlean_hash::to_u32s(&Hex::empty().digest()) {
            bytes.push(32);
            bytes.extend(limb.to_le_bytes());
            bytes.extend([0; 28]);
        }
        bytes.extend([0, 0]);
        let error =
            vlean_zk_wrapper::vzk::verify(&cache, Hex::empty().digest(), &bytes).unwrap_err();
        assert!(
            error.to_string().contains("unexpected wrapper key digest"),
            "{error:#}"
        );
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
        // The claim preflight runs before the prover even tries the bad keys.
        let doc = Document::load(&dir.join("input.vclaim"))?;
        let mut records = doc.records().to_vec();
        records[0] = vlean_verify::wire::Record::header(
            vlean_verify::wire::Kind::Claim,
            doc.after,
            doc.after,
        );
        Document::from_records(records)?.save(&dir.join("input.vclaim"))?;
        let failure = Command::new(env!("CARGO_BIN_EXE_vlean"))
            .current_dir(&dir)
            .args(args)
            .arg("--with-openings")
            .output()?;
        assert_eq!(failure.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&failure.stderr).contains("aggregate the base first"));
        assert!(!dir.join("output.vzk").exists());
        fs::write(dir.join("output.vzk"), b"previous")?;
        cli(&dir, &args, 2)?;
        assert_eq!(fs::read(dir.join("output.vzk"))?, b"previous");
        Ok(())
    })
}

fn phase_a_claim(export: &Export) -> Result<Document> {
    use vlean_hash as h;
    let mut index = DeclarationIndex::new(export);
    let (a, ai) = index.challenge_theorem(&"useAxiom".parse()?)?;
    let (b, bi) = index.challenge_theorem(&"idProof".parse()?)?;
    let mut axioms = vec![
        index.permitted_axiom(&"baseP".parse()?)?,
        index.permitted_axiom(&"baseProof".parse()?)?,
    ];
    axioms.sort();
    let left = h::leaf(&h::core(
        &a.digest(),
        &ai.digest(),
        &h::axiom_set(&axioms.iter().map(|x| x.digest()).collect::<Vec<_>>())?,
    ));
    let right = h::leaf(&h::core(&b.digest(), &bi.digest(), &h::axiom_set(&[])?));
    Document::from_records(vec![
        Record::header(Kind::Claim, Hex::empty(), h::node(&left, &right).into()),
        Record::Set { id: 0, axioms },
        Record::Opening {
            address: a,
            info: ai,
            set: 0,
            path: vec![(0, right.into())],
            decl: index.opening("useAxiom", a, ai)?,
        },
        Record::Set {
            id: 1,
            axioms: vec![],
        },
        Record::Opening {
            address: b,
            info: bi,
            set: 1,
            path: vec![(1, left.into())],
            decl: index.opening("idProof", b, bi)?,
        },
        Record::proof(b"private Join"),
    ])
}

#[test]
fn wrapped_claim_checks_the_certificate_and_every_opening() -> Result<()> {
    support::in_scratch(|dir| {
        let export = Export::read(&include_bytes!("../../../tests/lean/PhaseA.ndjson")[..])?;
        let doc = phase_a_claim(&export)?;
        let path = dir.join("wrapped.vclaim");
        doc.prepare_zk_claim()?
            .write(fs::File::create(&path)?, b"certificate")?;
        let mut index = DeclarationIndex::new(&export);
        let target = index.challenge_theorem(&"idProof".parse()?)?;
        let extra = index.challenge_theorem(&"useAxiom".parse()?)?;
        let base = index.permitted_axiom(&"baseP".parse()?)?;
        let proof = index.permitted_axiom(&"baseProof".parse()?)?;
        let options = Options::new(vec![target.0], AxiomPolicy::AllowOnly(vec![base, proof]))?;
        let mut checked = false;
        let proven = wire::verify_zk_claim(&path, &options, |root, certificate| {
            assert_eq!(root, doc.after);
            assert_eq!(certificate, b"certificate");
            checked = true;
            Ok(())
        })?;
        assert!(checked);
        assert_eq!(proven.len(), 2);
        assert_eq!((proven[0].address, proven[0].info), extra);
        assert_eq!((proven[1].address, proven[1].info), target);
        assert!(proven[1].axioms.is_empty());
        assert!(wire::verify_zk_claim(&path, &options, |_, _| eyre::bail!("rejected")).is_err());

        let missing = Options::new(vec![target.0, base], AxiomPolicy::AllowAny)?;
        let err = wire::verify_zk_claim(&path, &missing, |_, _| Ok(()))
            .err()
            .unwrap();
        assert_eq!(err.downcast_ref::<wire::MissingAddress>().unwrap().0, base);
        let restricted = Options::new(vec![target.0], AxiomPolicy::AllowOnly(vec![base]))?;
        let err = wire::verify_zk_claim(&path, &restricted, |_, _| Ok(()))
            .err()
            .unwrap();
        let violation = err.downcast_ref::<wire::DisallowedAxiom>().unwrap();
        assert_eq!((violation.address, violation.info), extra);
        assert_eq!(violation.axiom, proof);
        Ok(())
    })
}

#[test]
fn comparator_requires_explicit_zk_mode_and_a_wrapped_claim() -> Result<()> {
    support::in_scratch(|dir| {
        let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
        fs::copy(
            fixtures.join("PhaseA.comparator.json"),
            dir.join("comparator.json"),
        )?;
        let export = fixtures.join("PhaseA.ndjson");
        let challenge = Export::read(fs::read(&export)?.as_slice())?;
        let doc = phase_a_claim(&challenge)?;
        doc.save(&dir.join("native.vclaim"))?;
        doc.prepare_zk_claim()?.write(
            fs::File::create(dir.join("wrapped.vclaim"))?,
            b"bad certificate",
        )?;
        let compare = |claim: &str, args: &[&str], code| {
            let mut command = vec![
                "comparator",
                "--claim",
                claim,
                "--challenge-from-export",
                export.to_str().unwrap(),
            ];
            command.extend_from_slice(args);
            cli(&dir, &command, code)
        };
        compare("wrapped.vclaim", &["--keys", "keys"], 2)?;
        let zk = ["--zk", "--keys", "keys"];
        compare("wrapped.vclaim", &zk, 2)?;
        fs::create_dir(dir.join("keys"))?;
        fs::write(dir.join("keys/wrapper.pkv"), b"substituted")?;
        for (claim, args) in [
            ("native.vclaim", zk.as_slice()),
            ("wrapped.vclaim", &[]),
            ("wrapped.vclaim", zk.as_slice()),
        ] {
            assert_eq!(compare(claim, args, 1)?, json!({"result":"rejected"}));
        }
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
        cli(
            &dir,
            &[
                "open",
                "all.vlean",
                "useAxiom",
                "idProof",
                "-o",
                "private.vclaim",
            ],
            0,
        )?;
        let full = cli(
            &dir,
            &[
                "wrap",
                "private.vclaim",
                "--with-openings",
                "-o",
                "public.vclaim",
                "--keys",
                keys,
            ],
            0,
        )?;
        assert_eq!(full["after"], original);
        assert_eq!(
            full["bytes"],
            fs::metadata(dir.join("public.vclaim"))?.len()
        );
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
        let compare = |claim: &str, zk: bool, code| {
            let mut args = vec![
                "comparator",
                "--claim",
                claim,
                "--challenge-from-export",
                export.to_str().unwrap(),
            ];
            if zk {
                args.push("--zk");
            }
            cli(&dir, &args, code)
        };
        let mut config: Value =
            serde_json::from_slice(&fs::read(export.with_file_name("PhaseA.comparator.json"))?)?;
        let set_config =
            |config: &Value| fs::write(dir.join("comparator.json"), config.to_string());
        config["theorem_names"] = json!(["idProof", "useAxiom"]);
        set_config(&config)?;
        assert_eq!(
            compare("private.vclaim", false, 0)?,
            json!({"result":"accepted"})
        );
        assert_eq!(
            compare("public.vclaim", true, 0)?,
            json!({"result":"accepted"})
        );
        compare("private.vclaim", true, 1)?;
        compare("public.vclaim", false, 1)?;
        // A genuine certificate for the pruned pair cannot authenticate openings
        // into the original tree, even when both trees contain the same targets.
        let pair = fs::read(dir.join("pair.vzk"))?;
        Document::load(&dir.join("private.vclaim"))?
            .prepare_zk_claim()?
            .write(fs::File::create(dir.join("other-root.vclaim"))?, &pair)?;
        compare("other-root.vclaim", true, 1)?;
        // One valid opening cannot stand in for the second requested theorem.
        Document::load(&dir.join("one.vclaim"))?
            .prepare_zk_claim()?
            .write(fs::File::create(dir.join("partial.vclaim"))?, &pair)?;
        compare("partial.vclaim", true, 1)?;
        config["theorem_names"] = json!(["idProof"]);
        config["permitted_axioms"] = json!([]);
        set_config(&config)?;
        compare("partial.vclaim", true, 0)?;
        // The extra useAxiom opening still has to satisfy the allowlist.
        compare("public.vclaim", true, 1)?;
        compare("private.vclaim", false, 1)?;
        let mut changed = pair;
        changed.push(0);
        Document::load(&dir.join("one.vclaim"))?
            .prepare_zk_claim()?
            .write(fs::File::create(dir.join("trailing.vclaim"))?, &changed)?;
        compare("trailing.vclaim", true, 1)?;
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
