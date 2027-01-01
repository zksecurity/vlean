//! `vlean verify` and `vlean comparator` decisions that are made before the proof is read:
//! the export audit of a trusted initial list and the requested targets.
mod support;
use eyre::Result;
use serde_json::Value;
use std::{fs, io::BufReader, path::Path, process::Command};
use vlean_hash::{self as h, tag};
use vlean_verify::{
    wire::{Declaration, Document, Hex, Kind, Preimage, Record},
    Export,
};

fn run_cli(dir: &Path, args: &[&str]) -> Result<(i32, String, String)> {
    let out = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .args(args)
        .output()?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

fn interface(decl: &Declaration) -> Result<(Hex, Hex)> {
    let digest = |i: usize| {
        let p = &decl[i];
        h::hash_tagged(
            p.0,
            &p.1,
            &p.2.iter().map(|d| d.digest()).collect::<Vec<_>>(),
        )
    };
    Ok((Hex::from(digest(0)?), Hex::from(digest(1)?)))
}

fn leaf(decl: &Declaration) -> Result<h::Digest> {
    let (address, info) = interface(decl)?;
    Ok(h::leaf(&h::core(
        &address.digest(),
        &info.digest(),
        &h::axiom_set(&[])?,
    )))
}

fn opening(name: &str, decl: &Declaration) -> Result<Record> {
    let (address, info) = interface(decl)?;
    Ok(Record::Opening {
        name: name.into(),
        address,
        info,
        decl: decl.clone(),
        set: 0,
        path: vec![],
    })
}

/// A trusted list of `leaves` and a claim from its root that opens the first leaf. The claim
/// only has to parse: every case here is decided before the proof is decoded.
fn list_and_claim(dir: &Path, leaves: &[(&str, Declaration)]) -> Result<Vec<Hex>> {
    let set = Record::Set {
        id: 0,
        axioms: vec![],
    };
    let mut records = vec![set.clone()];
    let mut addresses = Vec::new();
    let mut root = None;
    for (name, decl) in leaves {
        let (address, info) = interface(decl)?;
        addresses.push(address);
        records.push(Record::Leaf {
            name: (*name).into(),
            address,
            info,
            decl: decl.clone(),
            set: 0,
        });
        root = Some(match root {
            None => leaf(decl)?,
            Some(left) => {
                records.push(Record::Node {});
                h::node(&left, &leaf(decl)?)
            }
        });
    }
    let root = Hex::from(root.unwrap());
    records.insert(0, Record::header(Kind::List, Hex::empty(), root));
    Document::from_records(records)?.save(&dir.join("assumed.vlist"))?;
    Document::from_records(vec![
        Record::header(Kind::Claim, root, Hex::from(leaf(&leaves[0].1)?)),
        set,
        opening(leaves[0].0, &leaves[0].1)?,
        Record::proof(b"verification must reject before decoding the proof"),
    ])?
    .save(&dir.join("assumed.vclaim"))?;
    Ok(addresses)
}

fn theorem(name: &str) -> Result<Declaration> {
    let name = Hex::from(h::name_str(&h::name_anon(), name)?);
    let body = Hex::from(h::expr_sort(&h::level_zero()));
    Ok([
        Preimage(tag::ADDR_THM, vec![0], vec![name, body]),
        Preimage(tag::INFO_THM, vec![0], vec![body]),
    ])
}

fn verify(dir: &Path, address: &Hex, extra: &[&str]) -> Result<(i32, String, String)> {
    let address = address.to_string();
    let mut args = vec![
        "verify",
        "assumed.vclaim",
        "--initial",
        "assumed.vlist",
        "--address",
        &address,
        "--no-axioms",
    ];
    args.extend(extra);
    run_cli(dir, &args)
}

fn phase() -> Result<(std::path::PathBuf, Export)> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
    let export = Export::read(BufReader::new(fs::File::open(&path)?))?;
    Ok((path, export))
}

const PREMISE: &str = "requested address is only a trusted premise";
const MISMATCH: &str = "initial declaration interface mismatch";
const UNRESOLVED: &str = "initial export could not resolve:";

/// The report names exactly the entries the export does not resolve, in list order, and a
/// label cannot spell a line of the verdict.
#[test]
fn unresolved_report_lists_only_unresolved_entries() -> Result<()> {
    support::in_scratch(|dir| {
        let (path, export) = phase()?;
        let export_path = path.to_str().unwrap();
        let mut index = vlean_verify::DeclarationIndex::new(&export);
        let poly = index.hash(&"polyId".parse()?)?;
        let genuine = index.opening("polyId", poly.address, poly.info)?;
        let spoof = "ok\nResult: accepted";
        let addresses = list_and_claim(
            &dir,
            &[
                ("cheat", theorem("cheat")?),
                ("polyId", genuine.clone()),
                (spoof, theorem("alsoUnknown")?),
            ],
        )?;

        let (code, stdout, stderr) =
            verify(&dir, &addresses[0], &["--export", export_path, "--json"])?;
        assert_eq!(code, 1, "{stderr}");
        assert_eq!(stdout.lines().count(), 1);
        let report: Value = serde_json::from_str(&stdout)?;
        assert_eq!(report["result"], "rejected");
        let unresolved = report["initial"]["unresolved"].as_array().unwrap();
        assert_eq!(unresolved.len(), 2, "{report}");
        for (entry, (label, at)) in unresolved.iter().zip([("cheat", 0), (spoof, 2)]) {
            assert_eq!(entry["label"], label);
            assert_eq!(entry["address"], addresses[at].to_string());
        }
        assert!(!stderr.contains(&addresses[1].to_string()), "{stderr}");

        let (code, stdout, stderr) = verify(&dir, &addresses[0], &["--export", export_path])?;
        assert_eq!(code, 1);
        assert_eq!(stdout, "Result: rejected\n");
        assert!(stderr.contains(UNRESOLVED), "{stderr}");
        assert!(stderr.contains("\"ok\\nResult: accepted\""), "{stderr}");
        assert!(
            stderr.lines().all(|line| !line.starts_with("Result:")),
            "{stderr}"
        );

        // With the opt-in the audit passes and the next check decides.
        let allow = ["--export", export_path, "--allow-unresolved-initial"];
        let (code, _, stderr) = verify(&dir, &addresses[0], &allow)?;
        assert_eq!(code, 1);
        assert!(stderr.contains(PREMISE), "{stderr}");

        // The opt-in never excuses a resolved mismatch, wherever it sits in the list.
        let body = Hex::from(h::expr_sort(&h::level_zero()));
        let mut altered = genuine;
        altered[0].2[2] = body;
        altered[1].2[1] = body;
        for position in 0..3 {
            let mut leaves = vec![
                ("cheat", theorem("cheat")?),
                ("alsoUnknown", theorem("alsoUnknown")?),
            ];
            leaves.insert(position, ("polyId", altered.clone()));
            let addresses = list_and_claim(&dir, &leaves)?;
            let (code, _, stderr) = verify(&dir, &addresses[0], &allow)?;
            assert_eq!(code, 1);
            assert!(stderr.contains(MISMATCH), "{position}: {stderr}");
        }
        Ok(())
    })
}

/// An incomplete export cannot authenticate a declaration it names, even with the opt-in.
#[test]
fn named_initial_declaration_with_missing_dependency_is_rejected() -> Result<()> {
    support::in_scratch(|dir| {
        let (path, export) = phase()?;
        let mut index = vlean_verify::DeclarationIndex::new(&export);
        let delta = index.hash(&"deltaId".parse()?)?;
        let genuine = index.opening("deltaId", delta.address, delta.info)?;
        let body = Hex::from(h::expr_sort(&h::level_zero()));
        let mut altered = genuine.clone();
        altered[0].2[2] = body;
        altered[1].2[1] = body;

        // deltaId's value refers to polyId, declared as name 3 of the fixture.
        let partial: String = fs::read_to_string(&path)?
            .lines()
            .filter(|line| !(line.starts_with("{\"def\"") && line.contains("\"name\":3,")))
            .map(|line| format!("{line}\n"))
            .collect();
        fs::write(dir.join("partial.ndjson"), partial)?;
        let reread = Export::read(BufReader::new(fs::File::open(dir.join("partial.ndjson"))?))?;
        let mut partial_index = vlean_verify::DeclarationIndex::new(&reread);
        assert!(partial_index.hash(&"polyId".parse()?).is_err());
        assert!(partial_index.hash(&"deltaId".parse()?).is_err());

        for (decl, is_altered) in [(genuine, false), (altered, true)] {
            let address = list_and_claim(&dir, &[("deltaId", decl)])?[0];
            for extra in [
                &["--export", "partial.ndjson"][..],
                &["--export", "partial.ndjson", "--allow-unresolved-initial"][..],
            ] {
                let (code, _, stderr) = verify(&dir, &address, extra)?;
                assert_eq!(code, 1);
                assert!(
                    stderr.contains("cannot derive initial declaration interface for \"deltaId\""),
                    "{stderr}"
                );
                assert!(!stderr.contains(PREMISE), "{stderr}");
            }
            // The complete export tells the two apart.
            let (code, _, stderr) = verify(
                &dir,
                &address,
                &[
                    "--export",
                    path.to_str().unwrap(),
                    "--allow-unresolved-initial",
                ],
            )?;
            assert_eq!(code, 1);
            assert_eq!(stderr.contains(MISMATCH), is_altered, "{stderr}");
            assert_eq!(stderr.contains(PREMISE), !is_altered, "{stderr}");
        }
        Ok(())
    })
}

/// `--allow-unresolved-initial` needs an initial list and an export.
#[test]
fn unresolved_opt_in_requires_the_initial_list_and_the_export() -> Result<()> {
    support::in_scratch(|dir| {
        let (path, _) = phase()?;
        let address = list_and_claim(&dir, &[("cheat", theorem("cheat")?)])?[0].to_string();
        let base = [
            "verify",
            "assumed.vclaim",
            "--address",
            &address,
            "--no-axioms",
            "--allow-unresolved-initial",
        ];
        for extra in [
            vec![],
            vec!["--initial", "assumed.vlist"],
            vec!["--export", path.to_str().unwrap()],
        ] {
            let mut args = base.to_vec();
            args.extend(extra);
            let (code, stdout, stderr) = run_cli(&dir, &args)?;
            assert_eq!(code, 2, "{stderr}");
            assert!(stdout.is_empty());
        }
        // Strict publication conflicts with the opt-in, even though it supplies an export.
        let mut args = base.to_vec();
        args.extend([
            "--strict-publication",
            "assumed.vlist",
            "--export",
            path.to_str().unwrap(),
        ]);
        let (code, stdout, stderr) = run_cli(&dir, &args)?;
        assert_eq!(code, 2, "{stderr}");
        assert!(stdout.is_empty());
        assert!(stderr.contains("--allow-unresolved-initial"), "{stderr}");
        assert!(stderr.contains("--strict-publication"), "{stderr}");
        Ok(())
    })
}

/// The comparator passes its theorem to the verifier: a claim without the theorem's opening
/// is refused before the proof is read, and one with it is refused for its proof.
#[test]
fn comparator_requires_the_target_opening_before_reading_the_proof() -> Result<()> {
    support::in_scratch(|dir| {
        let (path, export) = phase()?;
        let mut index = vlean_verify::DeclarationIndex::new(&export);
        let target = index.hash(&"useAxiom".parse()?)?;
        let genuine = index.opening("useAxiom", target.address, target.info)?;
        fs::copy(
            path.with_file_name("PhaseA.comparator.json"),
            dir.join("comparator.json"),
        )?;
        let claim = |name: &str, decl: &Declaration| -> Result<(i32, String, String)> {
            Document::from_records(vec![
                Record::header(Kind::Claim, Hex::empty(), Hex::from(leaf(decl)?)),
                Record::Set {
                    id: 0,
                    axioms: vec![],
                },
                opening(name, decl)?,
                Record::proof(b"not a proof"),
            ])?
            .save(&dir.join("c.vclaim"))?;
            run_cli(
                &dir,
                &[
                    "comparator",
                    "--claim",
                    "c.vclaim",
                    "--challenge-from-export",
                    path.to_str().unwrap(),
                ],
            )
        };
        let (code, stdout, stderr) = claim("somethingElse", &theorem("somethingElse")?)?;
        assert_eq!((code, stdout.as_str()), (1, "Result: rejected\n"));
        assert!(
            stderr.contains(&format!(
                "missing opening for the statement of \"useAxiom\" (address {}, info {})",
                target.address, target.info
            )),
            "{stderr}"
        );
        let (code, stdout, stderr) = claim("useAxiom", &genuine)?;
        assert_eq!((code, stdout.as_str()), (1, "Result: rejected\n"));
        assert!(stderr.contains("c.vclaim\" proof line 4"), "{stderr}");
        Ok(())
    })
}

/// A layer that refers to `base` and adds `decl`. The files hold no usable proof.
fn on_base(kind: Kind, base: h::Digest, decl: &Declaration) -> Result<(Document, Hex)> {
    let (address, info) = interface(decl)?;
    let root = Hex::from(h::node(&base, &leaf(decl)?));
    let mut records = vec![
        Record::header(kind, Hex::empty(), root),
        Record::Base { root: base.into() },
        Record::Set {
            id: 0,
            axioms: vec![],
        },
        Record::Leaf {
            name: "useAxiom".into(),
            address,
            info,
            decl: decl.clone(),
            set: 0,
        },
        Record::Node {},
    ];
    if kind == Kind::Publication {
        records.push(Record::proof(b"not a proof"));
    }
    Ok((Document::from_records(records)?, address))
}

/// Entries of a base count as assumptions like those of the file that refers to it. Neither
/// verification mode accepts a base it cannot read.
#[test]
fn both_verification_modes_visit_every_entry_of_a_base() -> Result<()> {
    support::in_scratch(|dir| {
        let (path, export) = phase()?;
        let export_path = path.to_str().unwrap();
        let mut index = vlean_verify::DeclarationIndex::new(&export);
        let theorem = index.hash(&"useAxiom".parse()?)?;
        let theorem = index.opening("useAxiom", theorem.address, theorem.info)?;
        let good = index.hash(&"polyId".parse()?)?;
        let good = index.opening("polyId", good.address, good.info)?;
        let mut bad = good.clone();
        let other = Hex::from(h::expr_sort(&h::level_zero()));
        bad[0].2[2] = other;
        bad[1].2[1] = other;
        for (base, usable) in [(good, true), (bad, false)] {
            list_and_claim(&dir, &[("polyId", base.clone())])?;
            fs::rename(dir.join("assumed.vlist"), dir.join("base.vlist"))?;
            let (list, address) = on_base(Kind::List, leaf(&base)?, &theorem)?;
            list.save(&dir.join("assumed.vlist"))?;
            let publication = on_base(Kind::Publication, leaf(&base)?, &theorem)?.0;
            let step = (1, Hex::from(leaf(&base)?));
            let claim = |before| -> Result<()> {
                let mut opening = opening("useAxiom", &theorem)?;
                if let Record::Opening { path, .. } = &mut opening {
                    path.push(step);
                }
                Document::from_records(vec![
                    Record::header(Kind::Claim, before, list.after),
                    Record::Set {
                        id: 0,
                        axioms: vec![],
                    },
                    opening,
                    Record::proof(b"not a proof"),
                ])?
                .save(&dir.join("assumed.vclaim"))
            };

            claim(list.after)?;
            for extra in [&[][..], &["--allow-unresolved-initial"]] {
                let mut args = vec!["--export", export_path];
                args.extend(extra);
                let (code, _, stderr) = verify(&dir, &address, &args)?;
                assert_eq!(code, 1);
                let expected = if usable { PREMISE } else { MISMATCH };
                assert!(stderr.contains(expected), "{stderr}");
            }

            claim(Hex::empty())?;
            publication.save(&dir.join("strict.vlean"))?;
            let requested = address.to_string();
            let strict = |dir: &Path| {
                run_cli(
                    dir,
                    &[
                        "verify",
                        "assumed.vclaim",
                        "--strict-publication",
                        "strict.vlean",
                        "--export",
                        export_path,
                        "--address",
                        &requested,
                        "--no-axioms",
                    ],
                )
            };
            let (code, _, stderr) = strict(&dir)?;
            assert_eq!(code, 1);
            // Every entry is right, so the check gets as far as the proof.
            let mismatch = stderr.contains("publication declaration interface mismatch");
            assert_eq!(mismatch, !usable, "{stderr}");
            assert_eq!(stderr.contains("proof line"), usable, "{stderr}");

            fs::remove_file(dir.join("base.vlist"))?;
            let (code, _, stderr) = strict(&dir)?;
            assert!(code == 1 && stderr.contains("unresolved base"), "{stderr}");
            claim(list.after)?;
            let (code, _, stderr) = verify(&dir, &address, &[])?;
            assert!(code == 1 && stderr.contains("unresolved base"), "{stderr}");
        }
        Ok(())
    })
}
