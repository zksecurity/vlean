//! One three-batch run supplies both child transitions and their composed proof.
#[path = "workflow/planning.rs"]
mod planning;
mod support;
use eyre::{ensure, Result};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use vlean_plan::{publication::write_publication, Manifest};
use vlean_verify::{
    wire::{Document, Hex, Kind, Record},
    Export,
};

fn invoke(dir: &Path, args: &[&str], code: i32) -> Result<String> {
    Ok(invoke_output(dir, args, code)?.0)
}
fn invoke_output(dir: &Path, args: &[&str], code: i32) -> Result<(String, String)> {
    let out = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .args(args)
        .output()?;
    ensure!(
        out.status.code() == Some(code),
        "{args:?}: {}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout)?;
    if code == 1 && args[0] == "verify" {
        assert_eq!(
            stdout,
            if args.contains(&"--json") {
                "{\"result\":\"rejected\"}\n"
            } else {
                "Result: rejected\n"
            }
        );
        assert!(!out.stderr.is_empty());
    }
    Ok((stdout, String::from_utf8(out.stderr)?))
}
#[test]
fn arguments() -> Result<()> {
    support::in_scratch(check_arguments)
}
fn check_arguments(dir: PathBuf) -> Result<()> {
    for cmd in [
        vec!["--help"],
        vec!["open", "--help"],
        vec!["verify", "--help"],
        vec!["aggregate", "--help"],
    ] {
        assert!(invoke(Path::new("."), &cmd, 0)?.contains("Usage:"))
    }
    for cmd in [
        vec!["open"],
        vec![
            "verify",
            "missing",
            "--allow-any-axioms",
            "--address",
            "bad",
        ],
        vec![
            "verify",
            "missing",
            "--allow-any-axioms",
            "--strict-publication",
            "file",
        ],
        vec!["verify", "missing", "--allow-any-axioms"],
        vec![
            "verify",
            "abc",
            "--allow-axiom",
            &"0".repeat(64),
            "--no-axioms",
        ],
    ] {
        assert!(invoke(Path::new("."), &cmd, 2)?.is_empty())
    }
    let zero = "0".repeat(64);
    let (stdout, stderr) = invoke_output(&dir, &["verify", "missing", "--allow-any-axioms"], 2)?;
    assert!(
        stdout.is_empty() && stderr.contains("--address <H>"),
        "{stderr}"
    );
    let (stdout, stderr) = invoke_output(&dir, &["verify", "missing", "--address", &zero], 2)?;
    assert!(
        stdout.is_empty()
            && ["--no-axioms", "--allow-axiom", "--allow-any-axioms"]
                .into_iter()
                .all(|flag| stderr.contains(flag)),
        "{stderr}"
    );
    for policy in [vec!["--no-axioms"], vec!["--allow-axiom", &zero]] {
        let mut args = vec![
            "verify",
            "missing",
            "--address",
            &zero,
            "--allow-any-axioms",
        ];
        args.extend(policy);
        let (stdout, stderr) = invoke_output(&dir, &args, 2)?;
        assert!(
            stdout.is_empty() && stderr.contains("cannot be used with"),
            "{stderr}"
        );
    }
    let usage = invoke_output(Path::new("."), &["hash", "baseP"], 2)?.1;
    assert!(
        usage.contains("<--export <FILE>|--module <MOD>>"),
        "{usage}"
    );
    for command in ["aggregate", "open", "plan", "prove", "verify"] {
        assert!(invoke(Path::new("."), &[command, "--help"], 0)?.contains("Repeatable"));
    }
    assert!(invoke_output(
        Path::new("."),
        &[
            "verify",
            "nosuch.vclaim",
            "--allow-any-axioms",
            "--address",
            &zero
        ],
        2
    )?
    .1
    .starts_with("error: "));
    let help = invoke(Path::new("."), &["comparator", "--help"], 0)?;
    for term in [
        "binder info",
        "universe parameter names",
        "numeric",
        "every opening",
        "resolve to an axiom",
        "solution source",
    ] {
        assert!(help.contains(term), "{help}");
    }
    for action in ["prove", "plan"] {
        let help = invoke(Path::new("."), &[action, "--help"], 0)?;
        for term in [
            "--initial",
            "--registry",
            "--rows",
            "--base",
            "--memory-mib",
            "--work-dir",
            "EXPORT.work",
            "--json",
            "Exit 0",
        ] {
            assert!(help.contains(term), "{term}: {help}");
        }
        if action == "prove" {
            assert!(help.contains("--partial") && help.contains("-o"));
        }
        for bad in ["0", "four"] {
            for opt in ["--rows", "--memory-mib"] {
                let mut args = vec![action, "missing", opt, bad];
                if action == "prove" {
                    args.extend(["-o", "unused"]);
                }
                invoke(Path::new("."), &args, 2)?;
            }
        }
        let mut args = vec![action, "absent-export.ndjson"];
        if action == "prove" {
            args.extend(["-o", "unused"]);
        }
        invoke(Path::new("."), &args, 2)?;
    }
    ensure!(
        Command::new("mkfifo")
            .arg(dir.join("pipe"))
            .status()?
            .success(),
        "create test FIFO"
    );
    fs::write(dir.join("export"), "input")?;
    for args in [
        vec!["verify", "pipe", "--allow-any-axioms", "--address", &zero],
        vec!["open", "pipe", "x", "-o", "out"],
        vec!["plan", "pipe"],
        vec!["prove", "pipe", "-o", "out"],
        vec!["plan", "export", "--registry", "pipe"],
        vec!["prove", "export", "--registry", "pipe", "-o", "out"],
        vec!["hash", "x", "--export", "pipe"],
        vec!["aggregate", "pipe", "pipe", "-o", "out"],
    ] {
        let output = Command::new("timeout")
            .arg("3")
            .arg(env!("CARGO_BIN_EXE_vlean"))
            .current_dir(&dir)
            .args(args)
            .output()?;
        assert_eq!(output.status.code(), Some(2));
        assert!(String::from_utf8(output.stderr)?.contains("pipe"));
    }
    let help = invoke(&dir, &["aggregate", "--help"], 0)?;
    for term in [
        "FIRST",
        "SECOND",
        "--work-dir",
        "--base",
        "--output",
        "Exit 0",
        "--json",
    ] {
        assert!(help.contains(term), "{help}");
    }
    fs::write(dir.join("source"), "keep")?;
    fs::hard_link(dir.join("source"), dir.join("alias"))?;
    for args in [
        vec!["open", "source", "x", "--output", "alias"],
        vec!["prove", "source", "--output", "alias"],
        vec!["prove", "export", "--registry", "source", "-o", "alias"],
    ] {
        assert!(invoke_output(&dir, &args, 2)?.1.contains("is input"));
        assert_eq!(fs::read(dir.join("source"))?, b"keep");
    }
    // clap rejects an empty option value; directory syntax reaches preflight.
    invoke_output(&dir, &["open", "source", "x", "-o", ""], 2)?;
    assert!(
        invoke_output(&dir, &["open", "source", "x", "-o", "trailing/"], 2)?
            .1
            .contains("output file")
    );
    assert!(!invoke(Path::new("."), &["--help"], 0)?.contains("worker"));
    Ok(())
}

fn hex(w: [u32; 8]) -> String {
    Hex::from(vlean_hash::from_u32s(w)).to_string()
}
fn rows(path: &Path) -> Result<Vec<Value>> {
    fs::read_to_string(path)?
        .lines()
        .map(|s| Ok(serde_json::from_str(s)?))
        .collect()
}
fn save_rows(path: &Path, r: &[Value]) -> Result<()> {
    Ok(fs::write(
        path,
        r.iter().map(|v| format!("{v}\n")).collect::<String>(),
    )?)
}

#[test]
fn phase_a_claims() -> Result<()> {
    support::in_scratch(check_phase_a_claims)
}
fn check_phase_a_claims(dir: PathBuf) -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    eprintln!("CLI workflow artifacts: {}", dir.display());
    let input = root.join("tests/lean/PhaseA.ndjson");
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_vlean"));
    let run = planning::empty(&root, &dir, &bin)?;
    planning::layers(&root, &dir, &bin)?;
    let p = vlean_plan::pipeline::read_plan(&run)?;
    let export = Export::read(fs::read(&input)?.as_slice())?;
    write_publication(
        &p.manifest,
        &fs::read(run.join("final.proof"))?,
        &export,
        &dir.join("phase-a.vlean"),
    )?;
    let cli = |args: &[&str], code| invoke(&dir, args, code);
    assert_eq!(
        cli(
            &["open", "phase-a.vlean", "useAxiom", "-o", "useAxiom.vclaim"],
            0
        )?,
        "useAxiom.vclaim\n"
    );
    let mut sets = Vec::new();
    for row in rows(&dir.join("phase-a.vlean"))? {
        match row["k"].as_str() {
            Some("set") => sets.push(row["axioms"].clone()),
            Some("leaf") => {
                let result = cli(
                    &[
                        "hash",
                        row["name"].as_str().unwrap(),
                        "--export",
                        input.to_str().unwrap(),
                        "--json",
                    ],
                    0,
                )?;
                let hash: Value = serde_json::from_str(&result)?;
                assert_eq!(hash["address"], row["address"]);
                assert_eq!(hash["info"], row["info"]);
                assert_eq!(hash["axioms"], sets[row["set"].as_u64().unwrap() as usize]);
            }
            _ => {}
        }
    }
    let name = "useAxiom.vclaim";
    let e = p
        .manifest
        .batches
        .iter()
        .flatten()
        .find(|e| e.name == "useAxiom")
        .unwrap();
    let address = hex(e.address);
    let info = hex(e.info);
    let axioms: Vec<_> = e.axioms.iter().copied().map(hex).collect();
    let before = hex(p.manifest.before_root);
    let after = hex(p.manifest.after_root);
    cli(
        &[
            "open",
            "phase-a.vlean",
            &format!("address={address}"),
            "-o",
            "by-address.vclaim",
        ],
        0,
    )?;
    assert_eq!(
        fs::read(dir.join(name))?,
        fs::read(dir.join("by-address.vclaim"))?
    );
    let human=format!("Initial: empty accumulator ({before})\nProven root: {after}\nProven: {address} axioms=[{}]\nResult: accepted\n",axioms.join(","));
    assert_eq!(
        cli(
            &["verify", name, "--allow-any-axioms", "--address", &address],
            0
        )?,
        human
    );
    assert_eq!(cli(&["verify",name, "--allow-any-axioms","--address",&address,"--json"],0)?,format!("{{\"result\":\"accepted\",\"conditional\":false,\"before\":\"{before}\",\"after\":\"{after}\",\"initial\":{{\"basis\":\"empty\",\"trusted\":[]}},\"assumed_axioms_missing_self\":[],\"proven\":[{{\"address\":\"{address}\",\"info\":\"{info}\",\"axioms\":{},\"premise\":false}}]}}\n",serde_json::to_string(&axioms)?));
    let mut args = vec!["verify", name, "--address", &address];
    for a in &axioms {
        args.extend(["--allow-axiom", a]);
    }
    assert_eq!(cli(&args, 0)?, human);
    assert!(invoke_output(
        &dir,
        &["verify", name, "--allow-any-axioms", "--address", &before],
        1
    )?
    .1
    .contains(&format!("requested address missing: {before}")));
    cli(
        &[
            "verify",
            name,
            "--address",
            &address,
            "--allow-axiom",
            &axioms[0],
            "--json",
        ],
        1,
    )?;
    assert!(invoke_output(
        &dir,
        &["verify", name, "--address", &address, "--no-axioms"],
        1
    )?
    .1
    .contains(&format!("axiom outside allowlist: {}", axioms[0])));
    cli(
        &[
            "verify",
            name,
            "--allow-any-axioms",
            "--address",
            &address,
            "--strict-publication",
            "phase-a.vlean",
            "--export",
            input.to_str().unwrap(),
        ],
        0,
    )?;

    // The two children of the final Replace already prove E -> M and M -> node(M,X).
    let kids = &p.nodes.last().unwrap().children;
    let left = kids[0];
    let right = kids[1];
    let split = vlean_hash::largest_power_of_two_below(p.manifest.batches.len());
    let base = Manifest {
        before: vec![vlean_plan::Token::Empty],
        before_root: p.manifest.before_root,
        batches: p.manifest.batches[..split].to_vec(),
        after_root: p.nodes[left].after,
        subtrees: vec![],
        library_base: None,
        after: None,
    };
    let coverage =
        vlean_plan::records(&[root.join("crates/vlean-plan/tests/data/phase-a.ndjson")])?;
    let ext = vlean_plan::plan(
        &input,
        &coverage,
        p.budget,
        vlean_plan::Mode::Strict,
        Some(&base),
    )?;
    assert_eq!(ext.manifest.after_root, p.manifest.after_root);
    let child_proof = |i| fs::read(run.join(format!("joins/{i}.proof")));
    write_publication(&base, &child_proof(left)?, &export, &dir.join("base.vlean"))?;
    write_publication(
        &ext.manifest,
        &child_proof(right)?,
        &export,
        &dir.join("extension.vlean"),
    )?;
    let ext_doc = Document::load(&dir.join("extension.vlean"))?;
    assert_eq!(
        ext_doc
            .records()
            .iter()
            .filter(|r| matches!(r, Record::Base { .. }))
            .count(),
        1
    );
    let leaves: Vec<_> = ext_doc
        .records()
        .iter()
        .filter_map(|r| {
            if let Record::Leaf { name, .. } = r {
                Some(name.as_str())
            } else {
                None
            }
        })
        .collect();
    assert_eq!(leaves, ["idProof"]);
    let isolated = dir.join("isolated");
    fs::create_dir_all(&isolated)?;
    fs::copy(
        dir.join("extension.vlean"),
        isolated.join("extension.vlean"),
    )?;
    cli(
        &[
            "open",
            "isolated/extension.vlean",
            "idProof",
            "-o",
            "idProof.vclaim",
        ],
        0,
    )?;
    cli(
        &[
            "open",
            "isolated/extension.vlean",
            "useAxiom",
            "-o",
            "missing.vclaim",
        ],
        1,
    )?;
    cli(
        &[
            "open",
            "isolated/extension.vlean",
            "useAxiom",
            "--base",
            "base.vlean",
            "-o",
            "in-base.vclaim",
        ],
        0,
    )?;
    cli(
        &[
            "open",
            "extension.vlean",
            "useAxiom",
            "-o",
            "in-base.vclaim",
        ],
        0,
    )?;
    assert!(invoke_output(
        &dir,
        &[
            "verify",
            "in-base.vclaim",
            "--allow-any-axioms",
            "--address",
            &address,
            "--initial",
            "base.vlean"
        ],
        1,
    )?
    .1
    .contains("requested address is only a trusted premise"));
    for args in [
        vec![
            "verify",
            "in-base.vclaim",
            "--allow-any-axioms",
            "--address",
            "bad",
        ],
        vec![
            "verify",
            "in-base.vclaim",
            "--address",
            &address,
            "--allow-axiom",
            &before,
            "--no-axioms",
        ],
    ] {
        let err = invoke_output(&dir, &args, 2)?.1;
        assert!(
            err.contains("expected 64 lowercase hex digits") || err.contains("cannot be used with"),
            "{err}"
        );
    }
    assert!(invoke_output(
        &dir,
        &[
            "verify",
            "in-base.vclaim",
            "--allow-any-axioms",
            "--address",
            &address,
            "--strict-publication",
            "extension.vlean",
            "--export",
            input.to_str().unwrap()
        ],
        1
    )?
    .1
    .contains("strict publication requires empty"));

    let (_, warn) = invoke_output(
        &dir,
        &[
            "open",
            "isolated/extension.vlean",
            "useAxiom",
            "--base",
            "invalid-base",
            "--base",
            "base.vlean",
            "-o",
            "warn.vclaim",
        ],
        2,
    )?;
    assert!(warn.contains("invalid-base"));
    let mut decoy = rows(&dir.join("base.vlean"))?;
    decoy[1] = json!({"k":"unknown"});
    save_rows(&dir.join("invalid-base"), &decoy)?;
    fs::copy(dir.join("invalid-base"), dir.join("00-decoy.vlean"))?;
    let (_, warn) = invoke_output(
        &dir,
        &[
            "open",
            "extension.vlean",
            "useAxiom",
            "--base",
            "invalid-base",
            "-o",
            "warn.vclaim",
        ],
        0,
    )?;
    assert!(
        warn.contains("warning")
            && warn.contains("invalid-base")
            && warn.contains("line 2, column")
            && !warn.contains("at line 1 column")
    );
    let id = "idProof.vclaim";
    let id_address = hex(p
        .manifest
        .batches
        .iter()
        .flatten()
        .find(|e| e.name == "idProof")
        .unwrap()
        .address);
    cli(
        &["verify", id, "--allow-any-axioms", "--address", &id_address],
        1,
    )?;
    let result = cli(
        &[
            "verify",
            id,
            "--address",
            &id_address,
            "--initial",
            "base.vlean",
            "--no-axioms",
            "--json",
        ],
        0,
    )?;
    let v: Value = serde_json::from_str(&result)?;
    assert_eq!(v["conditional"], true);
    assert_eq!(v["assumed_axioms_missing_self"], json!([]));
    let expected:Vec<_>=base.batches.iter().flatten().map(|e|json!({"address":hex(e.address),"info":hex(e.info),"axioms":e.axioms.iter().copied().map(hex).collect::<Vec<_>>()})).collect();
    assert_eq!(v["initial"], json!({"basis":"trusted","trusted":expected}));
    let conditional = cli(
        &[
            "verify",
            id,
            "--allow-any-axioms",
            "--address",
            &id_address,
            "--initial",
            "base.vlean",
        ],
        0,
    )?;
    assert!(conditional.starts_with(&format!(
        "Initial: {} trusted declarations ({})\n",
        expected.len(),
        hex(base.after_root)
    )));
    assert!(conditional.ends_with(&format!(
        "Result: accepted (conditional on {} trusted declarations)\n",
        expected.len()
    )));
    cli(
        &[
            "open",
            "extension.vlean",
            "useAxiom",
            "idProof",
            "-o",
            "mixed.vclaim",
        ],
        0,
    )?;
    let mixed = cli(
        &[
            "verify",
            "mixed.vclaim",
            "--initial",
            "base.vlean",
            "--address",
            &id_address,
            "--allow-any-axioms",
            "--json",
        ],
        0,
    )?;
    let mixed: Value = serde_json::from_str(&mixed)?;
    let openings = mixed["proven"].as_array().unwrap();
    assert!(openings
        .iter()
        .any(|p| p["address"] == address && p["premise"] == true));
    assert!(openings
        .iter()
        .any(|p| p["address"] == id_address && p["premise"] == false));
    // The empty export leaves the authenticated base entries unresolved.
    fs::write(
        dir.join("partial.ndjson"),
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    )?;
    let audit = [
        "verify",
        id,
        "--no-axioms",
        "--address",
        &id_address,
        "--initial",
        "base.vlean",
        "--export",
        "partial.ndjson",
        "--allow-unresolved-initial",
    ];
    let human = cli(&audit, 0)?;
    assert!(human.contains(&format!(
        "Initial entries unresolved by export: {}",
        expected.len()
    )));
    let mut audit = audit.to_vec();
    audit.push("--json");
    let accepted: Value = serde_json::from_str(&cli(&audit, 0)?)?;
    assert_eq!(accepted["result"], "accepted");
    let unresolved = accepted["initial"]["unresolved"].as_array().unwrap();
    assert_eq!(unresolved.len(), expected.len());
    for (entry, premise) in unresolved.iter().zip(&expected) {
        assert_eq!(entry["address"], premise["address"]);
        assert!(human.contains(entry["name_digest"].as_str().unwrap()));
    }
    let base_doc = Document::load(&dir.join("base.vlean"))?;
    let mut list = base_doc.records().to_vec();
    list.pop();
    list[0] = Record::header(Kind::List, base_doc.before, base_doc.after);
    Document::from_records(list)?.save(&dir.join("base.vlist"))?;
    assert_eq!(
        cli(
            &[
                "verify",
                id,
                "--allow-any-axioms",
                "--address",
                &id_address,
                "--initial",
                "base.vlist",
                "--json"
            ],
            0
        )?,
        result
    );
    let original = rows(&dir.join("base.vlist"))?;
    let leaves = original
        .iter()
        .enumerate()
        .filter(|(_, r)| r["k"] == "leaf")
        .map(|(i, _)| i)
        .collect::<Vec<_>>();
    for mutation in 0..4 {
        let mut changed = original.clone();
        match mutation {
            0 => {
                changed.remove(leaves[0]);
            }
            1 => changed.swap(leaves[0], leaves[1]),
            2 => changed.insert(leaves[1], changed[leaves[1]].clone()),
            _ => changed[1]["axioms"] = json!([]),
        }
        save_rows(&dir.join("changed.vlist"), &changed)?;
        assert!(invoke_output(
            &dir,
            &[
                "verify",
                id,
                "--allow-any-axioms",
                "--address",
                &id_address,
                "--initial",
                "changed.vlist"
            ],
            1
        )?
        .1
        .contains("changed.vlist"));
    }
    // Well-formed alternative lists must reach the initial-root comparison.
    let mut entries = Vec::new();
    for rec in base_doc.records() {
        if let Record::Leaf {
            name,
            address,
            info,
            decl,
            set,
        } = rec
        {
            let ax = base_doc
                .records()
                .iter()
                .find_map(|r| match r {
                    Record::Set { id, axioms } if id == set => Some(axioms.clone()),
                    _ => None,
                })
                .unwrap();
            entries.push((name.clone(), *address, *info, decl.clone(), ax));
        }
    }
    for mutation in 0..4 {
        let mut input = entries.clone();
        match mutation {
            0 => {
                input.remove(0);
            }
            1 => input.swap(0, 1),
            2 => input.insert(0, input[0].clone()),
            _ => input[0].4.clear(),
        }
        let mut sets = vlean_verify::wire::Sets::default();
        let mut records = Vec::new();
        let mut hashes = Vec::new();
        for (name, address, info, decl, axioms) in input {
            let set = sets.intern(&axioms, &mut records);
            let digest =
                vlean_hash::axiom_set(&axioms.iter().map(|h| h.digest()).collect::<Vec<_>>())?;
            hashes.push(vlean_hash::leaf(&vlean_hash::core(
                &address.digest(),
                &info.digest(),
                &digest,
            )));
            records.push(Record::Leaf {
                name,
                address,
                info,
                decl,
                set,
            });
        }
        let changed = Hex::from(vlean_hash::leaf_tree(&hashes));
        records.insert(0, Record::header(Kind::List, Hex::empty(), changed));
        Document::from_records(records)?.save(&dir.join("changed.vlist"))?;
        let err = invoke_output(
            &dir,
            &[
                "verify",
                id,
                "--allow-any-axioms",
                "--address",
                &id_address,
                "--initial",
                "changed.vlist",
            ],
            1,
        )?
        .1;
        assert!(
            err.contains("expected list or publication ending at")
                && err.contains(&changed.to_string()),
            "{err}"
        );
    }
    assert!(invoke_output(
        &dir,
        &[
            "verify",
            id,
            "--allow-any-axioms",
            "--address",
            &id_address,
            "--initial",
            "phase-a.vlean"
        ],
        1
    )?
    .1
    .contains("found publication ending at"));
    assert!(invoke_output(
        &dir,
        &["verify", id, "--allow-any-axioms", "--address", &id_address],
        1
    )?
    .1
    .contains("vlean aggregate with the base proof to produce an unconditional publication"));
    selector_cases(&dir, e)?;
    strict_rejections(&dir, &input, name, &address)?;
    let original = rows(&dir.join(name))?;
    let foreign = rows(&dir.join("base.vlean"))?.pop().unwrap();
    let corrupt = dir.join("invalid.vclaim");
    for mutation in 0..12 {
        let mut r = original.clone();
        let record = &mut r[2];
        match mutation {
            0 => record["path"][0][1] = json!(before),
            1 => record["path"][0][0] = json!(1 - record["path"][0][0].as_u64().unwrap()),
            2 => record["address"] = json!(before),
            3 => record["info"] = json!(before),
            4 => r[1]["axioms"] = json!([]),
            5 => record["decl"][0][2][0] = json!(before),
            6 => r[0]["after"] = json!(before),
            7 => *r.last_mut().unwrap() = foreign.clone(),
            8 => {
                let mut bytes = fs::read(run.join("final.proof"))?;
                bytes.pop();
                *r.last_mut().unwrap() = serde_json::to_value(Record::proof(&bytes))?;
            }
            9 => {
                let rec = r.last_mut().unwrap();
                let data = rec["data"].as_str().unwrap();
                rec["data"] = json!(format!(
                    "{}{}",
                    if data.starts_with('A') { "B" } else { "A" },
                    &data[1..]
                ))
            }
            11 => {
                let mut bytes = fs::read(run.join("final.proof"))?;
                let mid = bytes.len() / 2;
                bytes[mid] ^= 1;
                *r.last_mut().unwrap() = serde_json::to_value(Record::proof(&bytes))?;
            }
            _ => {
                let mut bytes = fs::read(run.join("final.proof"))?;
                bytes.push(0);
                *r.last_mut().unwrap() = serde_json::to_value(Record::proof(&bytes))?;
            }
        }
        save_rows(&corrupt, &r)?;
        let (_, err) = invoke_output(
            &dir,
            &[
                "verify",
                "invalid.vclaim",
                "--allow-any-axioms",
                "--address",
                &address,
            ],
            1,
        )?;
        let reason = match mutation {
            0 | 1 | 4 | 6 => "opening root",
            2 | 3 | 5 => "preimage mismatch",
            7 => "root mismatch",
            11 => "root STARK",
            _ => "proof",
        };
        assert!(err.contains(reason), "{mutation}: {err}");
    }
    Ok(())
}

fn selector_cases(dir: &Path, entry: &vlean_plan::Entry) -> Result<()> {
    let mut pub_rows = rows(&dir.join("phase-a.vlean"))?;
    // Display names can collide even when all authenticated data is unchanged.
    for r in &mut pub_rows {
        if r["k"] == "leaf" {
            r["name"] = json!("same");
        }
    }
    save_rows(&dir.join("ambiguous.vlean"), &pub_rows)?;
    let args = ["open", "ambiguous.vlean", "same", "-o", "preserved"];
    fs::write(dir.join("preserved"), b"original")?;
    assert!(invoke(dir, &args, 1)?.is_empty());
    assert_eq!(fs::read(dir.join("preserved"))?, b"original");
    let selector = format!("core={}", Hex::from(entry.core()?));
    let open = |publication, code| {
        let args = [
            "open",
            publication,
            &selector,
            "-o",
            "core.vclaim",
            "--json",
        ];
        invoke_output(dir, &args, code)
    };
    let (_, err) = open("ambiguous.vlean", 1)?;
    assert!(
        err.contains("its label \"same\" does not tell its name"),
        "{err}"
    );
    let named = |name, code| {
        let args = [
            "open",
            "ambiguous.vlean",
            &selector,
            "--name",
            name,
            "-o",
            "named.vclaim",
        ];
        invoke_output(dir, &args, code)
    };
    assert!(named("another", 1)?.1.contains("does not tell its name"));
    named(&entry.name, 0)?;
    assert_eq!(
        fs::read(dir.join("named.vclaim"))?,
        fs::read(dir.join("useAxiom.vclaim"))?
    );
    let (stdout, _) = open("phase-a.vlean", 0)?;
    let expected =
        json!({"file":"core.vclaim","before":pub_rows[0]["before"],"after":pub_rows[0]["after"]});
    assert_eq!(serde_json::from_str::<Value>(&stdout)?, expected);
    assert_eq!(
        fs::read(dir.join("core.vclaim"))?,
        fs::read(dir.join("useAxiom.vclaim"))?
    );
    // Two equal leaves. Opening copies the proof and selects the left occurrence.
    let mut leaf = pub_rows
        .iter()
        .find(|v| v["k"] == "leaf" && v["address"] == hex(entry.address))
        .unwrap()
        .clone();
    let mut set = pub_rows
        .iter()
        .find(|v| v["k"] == "set" && v["id"] == leaf["set"])
        .unwrap()
        .clone();
    leaf["set"] = json!(0);
    set["id"] = json!(0);
    leaf["name"] = json!(entry.name);
    let digest = vlean_hash::leaf(&entry.core()?);
    let mut header = pub_rows[0].clone();
    header["after"] = json!(Hex::from(vlean_hash::node(&digest, &digest)));
    let proof = pub_rows.pop().unwrap();
    let duplicate = [header, set, leaf.clone(), leaf, json!({"k":"node"}), proof];
    save_rows(&dir.join("repeated.vlean"), &duplicate)?;
    invoke(
        dir,
        &[
            "open",
            "repeated.vlean",
            &entry.name,
            "-o",
            "repeated.vclaim",
        ],
        0,
    )?;
    assert_eq!(
        rows(&dir.join("repeated.vclaim"))?[2]["path"],
        json!([[0, Hex::from(digest)]])
    );
    let mut variants = duplicate.to_vec();
    variants[3]["set"] = json!(1);
    variants.insert(3, json!({"k":"set","id":1,"axioms":[]}));
    let [a, i, _] = entry.payload()?;
    let second = vlean_hash::leaf(&vlean_hash::core(&a, &i, &vlean_hash::axiom_set(&[])?));
    variants[0]["after"] = json!(Hex::from(vlean_hash::node(&digest, &second)));
    save_rows(&dir.join("variants.vlean"), &variants)?;
    let args = [
        "open",
        "variants.vlean",
        &format!("address={}", hex(entry.address)),
        "-o",
        "unused",
    ];
    let ambiguity = invoke_output(dir, &args, 1)?.1;
    assert!(ambiguity.contains("ambiguous selector") && ambiguity.matches("core=").count() == 2);
    let missing = format!("address={}", Hex::empty());
    assert!(invoke_output(
        dir,
        &["open", "phase-a.vlean", &missing, "-o", "missing.vclaim"],
        1
    )?
    .1
    .contains(&missing));
    assert!(invoke_output(
        dir,
        &[
            "open",
            "phase-a.vlean",
            "useAxiom",
            "-o",
            "not-a-directory/no.vclaim"
        ],
        2
    )?
    .1
    .contains("not-a-directory/no.vclaim"));
    let mut shadow = rows(&dir.join("extension.vlean"))?;
    for r in &mut shadow {
        if r["k"] == "leaf" {
            r["name"] = json!("useAxiom");
        }
    }
    save_rows(&dir.join("shadow.vlean"), &shadow)?;
    // The newest layer comes first, even where its label is false.
    let args = ["open", "shadow.vlean", "useAxiom", "-o", "unused"];
    let (_, err) = invoke_output(dir, &args, 1)?;
    assert!(
        err.contains("its label \"useAxiom\" does not tell its name"),
        "{err}"
    );
    assert!(invoke_output(
        dir,
        &["open", "extension.vlean", "absent", "-o", "unused"],
        1
    )?
    .1
    .contains("missing selector"));
    Ok(())
}
fn strict_rejections(dir: &Path, export: &Path, claim: &str, address: &str) -> Result<()> {
    let mut wrong = rows(&dir.join("phase-a.vlean"))?;
    *wrong.last_mut().unwrap() = rows(&dir.join("base.vlean"))?.pop().unwrap();
    save_rows(&dir.join("wrong-proof.vlean"), &wrong)?;
    let mut declarations = rows(export)?;
    let def = declarations
        .iter_mut()
        .find(|row| row["def"]["name"] == 7)
        .expect("deltaId definition");
    def["def"]["value"] = def["def"]["type"].clone();
    save_rows(&dir.join("different.ndjson"), &declarations)?;
    // Both files carry the same malformed proof, so strict interface replay must
    // explain the rejection before the verifier tries to decode those bytes.
    let mut bad_claim = rows(&dir.join(claim))?;
    let malformed = serde_json::to_value(Record::proof(b"invalid proof"))?;
    *bad_claim.last_mut().unwrap() = malformed.clone();
    *wrong.last_mut().unwrap() = malformed;
    save_rows(&dir.join("audit-order.vclaim"), &bad_claim)?;
    save_rows(&dir.join("audit-order.vlean"), &wrong)?;
    let (_, err) = invoke_output(
        dir,
        &[
            "verify",
            "audit-order.vclaim",
            "--allow-any-axioms",
            "--address",
            address,
            "--strict-publication",
            "audit-order.vlean",
            "--export",
            "different.ndjson",
        ],
        1,
    )?;
    assert!(err.contains("interface mismatch"), "{err}");
    fs::write(dir.join("broken.ndjson"), "broken")?;
    for (pub_file, input, reason) in [
        (
            "phase-a.vlean",
            "broken.ndjson",
            "read broken.ndjson: line 1: expected value (column 1)",
        ),
        (
            "wrong-proof.vlean",
            export.to_str().unwrap(),
            "strict publication proof or roots mismatch",
        ),
        (
            "extension.vlean",
            export.to_str().unwrap(),
            "strict publication proof or roots mismatch",
        ),
        ("phase-a.vlean", "different.ndjson", "interface mismatch"),
    ] {
        let (_, stderr) = invoke_output(
            dir,
            &[
                "verify",
                claim,
                "--allow-any-axioms",
                "--address",
                address,
                "--strict-publication",
                pub_file,
                "--export",
                input,
            ],
            1,
        )?;
        assert!(stderr.contains(reason), "{stderr}");
    }
    Ok(())
}

#[test]
fn hash_export() -> Result<()> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
    let syntax = invoke(&dir, &["hash", "--help"], 0)?;
    assert!(syntax.contains("-- NAME") && syntax.contains("«a.b»"));
    let project = invoke_output(
        &dir,
        &["hash", "X", "--module", "M", "--project", "does-not-exist"],
        2,
    )?
    .1;
    assert!(project.contains("does-not-exist") && project.contains("build the project once"));
    for (name, address) in [
        (
            "baseP",
            "6e3209d269e6c231671763f01e94b6574844eb9d46e59bc81022ccc402c7fa81",
        ),
        (
            "useAxiom",
            "2a1ab74312a6102f6cb9ccd76874fabf0a567d6901e92ccc37963c704d58767f",
        ),
    ] {
        assert_eq!(
            invoke(&dir, &["hash", name, "--export", "PhaseA.ndjson"], 0)?,
            format!("{address}\n")
        );
    }
    for (name, path, code) in [
        ("absent", "PhaseA.ndjson", 1),
        ("baseP", "PhaseA.lean", 1),
        ("baseP", "absent.ndjson", 2),
    ] {
        assert!(invoke(&dir, &["hash", name, "--export", path], code)?.is_empty());
    }
    Ok(())
}

fn copy_project(dir: &Path) -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let fixture = root.join("tests/lean/ComparatorFixture");
    for file in [
        "lakefile.toml",
        "lean-toolchain",
        "lake-manifest.json",
        "comparator.json",
        "Challenge.lean",
        "Solution.lean",
    ] {
        fs::copy(fixture.join(file), dir.join(file))?;
    }
    Ok(())
}

#[test]
fn hash_module() -> Result<()> {
    support::in_scratch(check_hash_module)
}
fn check_hash_module(dir: PathBuf) -> Result<()> {
    copy_project(&dir)?;
    let lake = |args: &[&str]| Command::new("lake").current_dir(&dir).args(args).output();
    let ver = lake(&["--version"])
        .map_err(|e| eyre::eyre!("module test requires lake and Lean 4.36.0: {e}"))?;
    ensure!(
        ver.status.success(),
        "module test requires the fixture's Lean 4.36.0 toolchain: {}",
        String::from_utf8_lossy(&ver.stderr)
    );
    let hash = |module| -> Result<Value> {
        Ok(serde_json::from_str(&invoke(
            &dir,
            &["hash", "Example.answer", "--module", module, "--json"],
            0,
        )?)?)
    };
    for name in ["«a.b»", "_private.Challenge.0.hiddenExample"] {
        let result = invoke(&dir, &["hash", name, "--module", "Challenge", "--json"], 0)?;
        assert_eq!(serde_json::from_str::<Value>(&result)?["kind"], "axiom");
    }
    let trace = invoke_output(
        &dir,
        &["hash", "Example.answer", "--module", "Challenge"],
        0,
    )?
    .1;
    assert!(trace.contains("Lean toolchain") && trace.contains("bin/leanexport"));
    let challenge = hash("Challenge")?;
    let solution = hash("Solution")?;
    let both = vlean_cli::export_module(
        &dir,
        &"Challenge".parse()?,
        &["Example.answer".parse()?, "permitted".parse()?],
    )?;
    let mut index = vlean_verify::DeclarationIndex::new(&both);
    assert_eq!(index.hash(&"permitted".parse()?)?.kind, "axiom");
    assert_eq!(
        serde_json::to_value(index.hash(&"Example.answer".parse()?)?)?,
        challenge
    );
    assert_eq!(challenge["address"], solution["address"]);
    assert_eq!(challenge["info"], solution["info"]);
    let allowed: Value = serde_json::from_str(&invoke(
        &dir,
        &["hash", "permitted", "--module", "Solution", "--json"],
        0,
    )?)?;
    assert_eq!(solution["axioms"], json!([allowed["address"]]));
    assert_ne!(solution["axioms"], challenge["axioms"]);
    assert!(challenge["axioms"].is_array());

    let prefix = lake(&["env", "lean", "--print-prefix"])?;
    let exporter = Path::new(std::str::from_utf8(&prefix.stdout)?.trim()).join("bin/leanexport");
    let data = lake(&[
        "env",
        exporter.to_str().unwrap(),
        "Challenge",
        "--",
        "Example.answer",
        "permitted",
    ])?;
    ensure!(
        data.status.success(),
        "Lean 4.36.0 bundled leanexport required: {}",
        String::from_utf8_lossy(&data.stderr)
    );
    let path = dir.join("challenge.ndjson");
    fs::write(&path, data.stdout)?;
    assert_eq!(
        challenge,
        serde_json::from_str::<Value>(&invoke(
            &dir,
            &[
                "hash",
                "Example.answer",
                "--export",
                path.to_str().unwrap(),
                "--json"
            ],
            0
        )?)?
    );
    assert!(invoke(
        &dir,
        &["hash", "Example.answer", "--module", "NoSuchModule"],
        1
    )?
    .is_empty());
    Ok(())
}

#[test]
fn hash_rejections() -> Result<()> {
    support::in_scratch(check_hash_rejections)
}
fn check_hash_rejections(dir: PathBuf) -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    assert!(invoke(&dir, &["hash", "baseP", "--export", "."], 2)?.is_empty());
    assert!(invoke(&dir, &["hash", "baseP", "--module", "A..B"], 2)?.is_empty());
    let source = include_str!("../../../tests/lean/PhaseA.ndjson");
    fs::write(
        dir.join("unsafe.ndjson"),
        source.replace("\"isUnsafe\":false", "\"isUnsafe\":true"),
    )?;
    assert!(invoke(&dir, &["hash", "baseP", "--export", "unsafe.ndjson"], 1)?.is_empty());
    for (label, text, reason) in [
        (
            "duplicate",
            format!("{source}{}\n", source.lines().nth(3).unwrap()),
            "duplicate declaration",
        ),
        (
            "format",
            source.replace("3.1.0", "4.0.0"),
            "expected export format 3.1.0, found",
        ),
        ("json", format!("{source}bad"), "expected value (column 1)"),
    ] {
        fs::write(dir.join(label), text)?;
        assert!(
            invoke_output(&dir, &["hash", "baseP", "--export", label], 1)?
                .1
                .contains(reason)
        );
    }
    fs::write(
        dir.join("absent-proof"),
        source.replace(",\"value\":19", ""),
    )?;
    let partial: Value = serde_json::from_str(&invoke(
        &dir,
        &["hash", "useAxiom", "--export", "absent-proof", "--json"],
        0,
    )?)?;
    assert_eq!(partial["axioms"], Value::Null);
    assert_eq!(partial["core"], Value::Null);
    let mut deep = source.to_owned();
    for i in 24..5024 {
        deep.push_str(&format!(
            r#"{{"ie":{i},"forallE":{{"name":1,"binderInfo":"default","type":0,"body":{}}}}}"#,
            if i == 24 { 0 } else { i - 1 }
        ));
        deep.push('\n');
    }
    deep.push_str(
        r#"{"in":16,"str":{"pre":0,"str":"deep"}}
{"axiom":{"name":16,"type":5023,"levelParams":[],"isUnsafe":false}}"#,
    );
    fs::write(dir.join("deep"), deep)?;
    assert_eq!(
        invoke(&dir, &["hash", "deep", "--export", "deep"], 0)?
            .trim()
            .len(),
        64
    );
    // Expression 23 names no declaration. Intake accepts expression 24, whose universe
    // only the walk finds unbound, and rejects the other references on line 55.
    for (left, right, reason) in [
        (23, 24, "unbound universe"),
        (24, 23, "unbound universe"),
        (23, 22_222, "line 55: expression order"),
        (23, 30, "line 55: expression order"),
        (23, 27, "line 55: expression order"),
    ] {
        let data = format!(
            r#"{source}{{"in":16,"str":{{"pre":0,"str":"test"}}}}
{{"ie":23,"const":{{"name":4,"us":[]}}}}
{{"ie":24,"const":{{"name":3,"us":[1]}}}}
{{"ie":30,"app":{{"fn":{left},"arg":{right}}}}}
{{"thm":{{"levelParams":[],"name":16,"type":1,"value":30}}}}"#
        );
        fs::write(dir.join("siblings"), data)?;
        assert!(
            invoke_output(&dir, &["hash", "test", "--export", "siblings"], 1)?
                .1
                .contains(reason)
        );
    }
    let test_module = |expected| -> Result<()> {
        let output = Command::new(env!("CARGO_BIN_EXE_vlean"))
            .current_dir(&dir)
            .env("PATH", &dir)
            .args(["hash", "test", "--module", "Test"])
            .output()?;
        assert_eq!(
            output.status.code(),
            Some(expected),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stdout.is_empty());
        Ok(())
    };
    test_module(2)?; // Missing manifest.
    fs::write(dir.join("lake-manifest.json"), "{}")?;
    test_module(2)?; // Missing Lake.
    let lake = dir.join("lake");
    fs::write(
        &lake,
        r#"#!/bin/sh
case "$1:$2" in
  build:*) exit 0 ;;
  env:lean) pwd ;;
  env:*) shift; exec "$@" ;;
  *) exit 1 ;;
esac
"#,
    )?;
    fs::set_permissions(&lake, fs::Permissions::from_mode(0o755))?;
    test_module(2)?; // Lake succeeded but its toolchain has no exporter.
    let valid_lake = fs::read(&lake)?;
    fs::write(&lake, "#!/bin/sh\nexit 1\n")?;
    test_module(2)?; // lake env cannot locate the toolchain.
    fs::write(&lake, valid_lake)?;
    fs::create_dir(dir.join("bin"))?;
    fs::write(dir.join("bin/leanexport"), "#!/bin/sh\nexit 1\n")?;
    fs::set_permissions(
        dir.join("bin/leanexport"),
        fs::Permissions::from_mode(0o755),
    )?;
    test_module(1)?;
    fs::write(
        dir.join("bin/leanexport"),
        "#!/bin/sh\necho 'export warning' >&2\necho broken\n",
    )?;
    let output = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(&dir)
        .env("PATH", &dir)
        .args(["hash", "test", "--module", "Test"])
        .output()?;
    assert_eq!(output.status.code(), Some(1));
    let diagnostic = String::from_utf8(output.stderr)?;
    assert!(
        diagnostic.contains("export warning")
            && diagnostic
                .contains(r#"read export of module "Test": line 1: expected value (column 1)"#),
        "{diagnostic}"
    );
    Ok(())
}

#[test]
fn comparator_challenge() -> Result<()> {
    support::in_scratch(check_challenge)
}
fn check_challenge(dir: PathBuf) -> Result<()> {
    copy_project(&dir)?;
    let config: Value = serde_json::from_slice(&fs::read(dir.join("comparator.json"))?)?;
    let compare = |args: &[&str], code| {
        let mut cmd = vec!["comparator", "--claim", "solution.vclaim"];
        cmd.extend_from_slice(args);
        invoke_output(&dir, &cmd, code)
    };
    compare(&[], 2)?;
    fs::write(dir.join("solution.vclaim"), "")?;
    for (key, value) in [
        ("permitted_axioms", Value::Null),
        ("challenge_module", Value::Null),
        ("external_kernels", json!({"nanoda":["nanoda"]})),
        ("enable_nanoda", json!(true)),
        ("definition_names", json!(["hole"])),
    ] {
        let mut bad = config.clone();
        if value.is_null() {
            bad.as_object_mut().unwrap().remove(key);
        } else {
            bad[key] = value;
        }
        fs::write(dir.join("bad.json"), bad.to_string())?;
        assert!(compare(&["--config", "bad.json"], 2)?.1.contains(key));
    }
    for arg in ["missing.json", "bad.json"] {
        fs::write(dir.join("bad.json"), "{")?;
        compare(&["--config", arg], 2)?;
    }
    compare(&["--paranoid"], 2)?;
    fs::rename(dir.join("lake-manifest.json"), dir.join("manifest"))?;
    assert!(compare(&[], 2)?.1.contains("lake-manifest"));
    fs::rename(dir.join("manifest"), dir.join("lake-manifest.json"))?;
    let missing_lake = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(&dir)
        .env("PATH", "")
        .args(["comparator", "--claim", "solution.vclaim"])
        .output()?;
    assert_eq!(missing_lake.status.code(), Some(2));
    assert!(String::from_utf8(missing_lake.stderr)?.contains("lake was not found on PATH"));
    fs::write(dir.join("bad.json"),json!({"challenge_module":"Absent","solution_module":"Solution","theorem_names":["Example.answer"],"permitted_axioms":[]}).to_string())?;
    let (out, err) = compare(&["--config", "bad.json"], 1)?;
    assert!(out.contains("rejected") && err.contains("lake build failed"));

    // Include an unrelated axiom so a second opening exercises the whole-claim allowlist.
    let mut sol = fs::read_to_string(dir.join("Solution.lean"))?;
    sol.push_str("\naxiom extra : True\ndef Statement.{u} (_arg : Sort u) : Prop := True\ntheorem Example.dependent.{u} (_arg : Sort u) : Statement _arg := permitted\n");
    fs::write(dir.join("Solution.lean"), sol)?;
    ensure!(
        Command::new("lake")
            .current_dir(&dir)
            .args(["build", "+Solution"])
            .status()?
            .success(),
        "build solution"
    );
    let prefix = Command::new("lake")
        .current_dir(&dir)
        .args(["env", "lean", "--print-prefix"])
        .output()?;
    let exporter = Path::new(std::str::from_utf8(&prefix.stdout)?.trim()).join("bin/leanexport");
    let data = Command::new("lake")
        .current_dir(&dir)
        .arg("env")
        .arg(&exporter)
        .args([
            "Solution",
            "--",
            "Example.answer",
            "permitted",
            "extra",
            "Example.dependent",
        ])
        .output()?;
    ensure!(data.status.success(), "export solution");
    fs::write(dir.join("export.ndjson"), &data.stdout)?;
    let proof = Command::new("timeout")
        .current_dir(&dir)
        .args([
            "900",
            env!("CARGO_BIN_EXE_vlean"),
            "prove",
            "export.ndjson",
            "-o",
            "solution.vlean",
        ])
        .output()?;
    ensure!(
        proof.status.success(),
        "prove solution: {}",
        String::from_utf8_lossy(&proof.stderr)
    );
    invoke(
        &dir,
        &[
            "open",
            "solution.vlean",
            "Example.answer",
            "-o",
            "solution.vclaim",
        ],
        0,
    )?;
    let (out, err) = compare(&[], 0)?;
    assert!(
        out.contains("Example.answer")
            && out.contains("axioms=[permitted]")
            && err.contains("Challenge build sandbox: disabled")
    );
    let from = ["--challenge-from-export", "export.ndjson", "--json"];
    let challenge = Command::new("lake")
        .current_dir(&dir)
        .arg("env")
        .arg(&exporter)
        .args(["Challenge", "--", "Example.answer", "permitted"])
        .output()?;
    ensure!(challenge.status.success(), "export challenge");
    fs::write(dir.join("challenge.ndjson"), challenge.stdout)?;
    assert_eq!(
        compare(
            &["--challenge-from-export", "challenge.ndjson", "--json"],
            0
        )?
        .0,
        "{\"result\":\"accepted\"}\n"
    );
    let alternate = |target: &str, axioms: Value| -> Result<()> {
        let mut alt = config.clone();
        alt["theorem_names"] = json!([target]);
        alt["permitted_axioms"] = axioms;
        fs::write(dir.join("bad.json"), alt.to_string())?;
        Ok(())
    };
    let bad = [
        "--challenge-from-export",
        "export.ndjson",
        "--config",
        "bad.json",
    ];
    for (target, axiom) in [
        ("Absent.theorem", "permitted"),
        ("Example.answer", "Absent.axiom"),
    ] {
        alternate(target, json!([axiom]))?;
        let (_, error) = compare(&["--config", "bad.json"], 1)?;
        assert!(!error.contains("backtrace:"), "{error}");
        let missing = if target == "Example.answer" {
            axiom
        } else {
            target
        };
        assert!(
            error
                .lines()
                .last()
                .unwrap()
                .contains(&format!("declaration {missing:?} is missing")),
            "{error}"
        );
    }
    let mut nullable = config.clone();
    for key in ["definition_names", "external_kernels", "enable_nanoda"] {
        nullable[key] = Value::Null;
    }
    fs::write(dir.join("bad.json"), nullable.to_string())?;
    nullable["definition_name"] = json!(["ignored"]);
    fs::write(dir.join("bad.json"), nullable.to_string())?;
    assert!(compare(&bad, 0)?
        .1
        .contains(r#"warning: unknown comparator configuration key "definition_name""#));
    alternate("permitted", json!([]))?;
    assert!(compare(&bad, 1)?.1.contains("theorem"));
    alternate("Example.answer", json!(["True.intro"]))?;
    assert!(compare(&bad, 1)?.1.contains("axiom"));
    alternate("Example.answer", json!([]))?;
    assert!(compare(&bad, 1)?.1.contains("permitted"));
    let data = String::from_utf8(data.stdout)?;
    let perm = rows(&dir.join("export.ndjson"))?
        .into_iter()
        .find(|r| r["str"]["str"] == "permitted")
        .unwrap()["in"]
        .clone();
    let mut records = rows(&dir.join("export.ndjson"))?;
    for r in &mut records {
        if r["axiom"]["name"] == perm {
            r["axiom"]["type"] = 0.into();
        }
    }
    save_rows(&dir.join("other.ndjson"), &records)?;
    assert!(compare(&["--challenge-from-export", "other.ndjson"], 1)?
        .1
        .contains("outside permitted_axioms"));
    let mut records = rows(&dir.join("export.ndjson"))?;
    let answer = records
        .iter()
        .find(|r| r["str"]["str"] == "answer")
        .unwrap()["in"]
        .clone();
    let thm = records
        .iter_mut()
        .find(|r| r["thm"]["name"] == answer)
        .unwrap();
    thm["thm"]["type"] = 0.into();
    save_rows(&dir.join("other.ndjson"), &records)?;
    assert!(compare(&["--challenge-from-export", "other.ndjson"], 1)?
        .1
        .contains("statement of \"Example.answer\""));
    let mut several = config.clone();
    several["theorem_names"] = json!(["Example.answer", "Other"]);
    fs::write(dir.join("bad.json"), several.to_string())?;
    fs::write(
        dir.join("other.ndjson"),
        data + r#"{"in":10000,"str":{"pre":0,"str":"Other"}}
{"thm":{"name":10000,"type":0,"levelParams":[]}}
"#,
    )?;
    assert!(compare(
        &[
            "--challenge-from-export",
            "other.ndjson",
            "--config",
            "bad.json"
        ],
        1
    )?
    .1
    .contains("statement of \"Other\""));
    invoke(
        &dir,
        &[
            "open",
            "solution.vlean",
            "Example.answer",
            "extra",
            "-o",
            "solution.vclaim",
        ],
        0,
    )?;
    assert!(compare(&from, 1)?.1.contains("extra"));
    let mut records = rows(&dir.join("solution.vclaim"))?;
    let before = records[0]["before"].clone();
    records[0]["before"] = records[0]["after"].clone();
    save_rows(&dir.join("solution.vclaim"), &records)?;
    assert!(compare(&from, 1)?
        .1
        .contains("from the empty accumulator; use vlean aggregate"));
    records[0]["before"] = before;
    records.last_mut().unwrap()["data"] = json!("AAAA");
    save_rows(&dir.join("solution.vclaim"), &records)?;
    assert!(compare(&from, 1)?.1.contains("proof"));
    invoke(
        &dir,
        &[
            "open",
            "solution.vlean",
            "Example.dependent",
            "-o",
            "solution.vclaim",
        ],
        0,
    )?;
    alternate("Example.dependent", json!(["permitted"]))?;
    for (body, code) in [("True", 0), ("id True", 1)] {
        // The positive variant changes only binder and universe parameter names
        // in the statement closure. The negative also changes the definition body.
        let source = format!("axiom permitted : True\ndef Statement.{{v}} (_renamed : Sort v) : Prop := {body}\ntheorem Example.dependent.{{v}} (_renamed : Sort v) : Statement _renamed := permitted\n");
        fs::write(dir.join("Challenge.lean"), source)?;
        ensure!(
            Command::new("lake")
                .current_dir(&dir)
                .args(["build", "+Challenge"])
                .status()?
                .success(),
            "build variant"
        );
        let data = Command::new("lake")
            .current_dir(&dir)
            .arg("env")
            .arg(&exporter)
            .args(["Challenge", "--", "Example.dependent", "permitted"])
            .output()?;
        ensure!(data.status.success(), "export variant");
        fs::write(dir.join("export.ndjson"), data.stdout)?;
        let (_, error) = compare(&bad, code)?;
        if code == 1 {
            assert!(
                error.contains("missing opening for the statement"),
                "{error}"
            );
        }
    }
    Ok(())
}

/// The name in a declaration's preimages. A test can put another label on its leaf.
fn declared_name([address, info]: &vlean_verify::wire::Declaration) -> Result<String> {
    use vlean_hash as h;
    let digest = match address.0 {
        h::tag::ADDR_MEMBER => info.2[0],
        h::tag::ADDR_QUOT => h::quotient::package().members[address.1[0] as usize]
            .name
            .into(),
        _ => address.2[0],
    };
    let names = [
        "assumed", "cheat", "Evil", "innocent", "other", "Bool.rec", "Nat.rec",
    ];
    let reserved = h::reserved::reserved_names().iter().map(|r| r.spelling);
    let exported = [
        "notInExport",
        "baseP",
        "baseProof",
        "polyId",
        "deltaId",
        "idProof",
        "useAxiom",
    ];
    names
        .into_iter()
        .chain(exported)
        .chain(reserved)
        .find(|name| {
            let parts: Vec<_> = name
                .split('.')
                .map(|s| h::NamePart::Str(s.into()))
                .collect();
            h::name_digest(&parts).is_ok_and(|d| Hex::from(d) == digest)
        })
        .map(str::to_owned)
        .ok_or_else(|| eyre::eyre!("no spelling for the forged name {digest}"))
}

fn conditional_opening(
    dir: &Path,
    name: &str,
    decl: vlean_verify::wire::Declaration,
) -> Result<Hex> {
    let digest = |i: usize| {
        let p = &decl[i];
        vlean_hash::hash_tagged(
            p.0,
            &p.1,
            &p.2.iter().map(|d| d.digest()).collect::<Vec<_>>(),
        )
    };
    let address = Hex::from(digest(0)?);
    let info = Hex::from(digest(1)?);
    let root = Hex::from(vlean_hash::leaf(&vlean_hash::core(
        &address.digest(),
        &info.digest(),
        &vlean_hash::axiom_set(&[])?,
    )));
    let set = Record::Set {
        id: 0,
        axioms: vec![],
    };
    Document::from_records(vec![
        Record::header(Kind::List, Hex::empty(), root),
        set.clone(),
        Record::Leaf {
            name: name.into(),
            address,
            info,
            decl: decl.clone(),
            set: 0,
        },
    ])?
    .save(&dir.join("assumed.vlist"))?;
    Document::from_records(vec![
        Record::header(Kind::Claim, root, root),
        set,
        Record::Opening {
            name: declared_name(&decl)?,
            address,
            info,
            decl,
            set: 0,
            path: vec![],
        },
        Record::proof(b"verification must reject before decoding the proof"),
    ])?
    .save(&dir.join("assumed.vclaim"))?;
    Ok(address)
}

#[test]
fn verification_rejects_a_requested_trusted_premise() -> Result<()> {
    support::in_scratch(|dir| {
        use vlean_verify::wire::Preimage;
        let name = Hex::from(vlean_hash::name_str(&vlean_hash::name_anon(), "assumed")?);
        let ty = Hex::from(vlean_hash::expr_sort(&vlean_hash::level_zero()));
        let address = conditional_opening(
            &dir,
            "assumed",
            [
                Preimage(vlean_hash::tag::ADDR_AXIOM, vec![0], vec![name, ty]),
                Preimage(vlean_hash::tag::INFO_AXIOM, vec![0], vec![ty]),
            ],
        )?;
        let (_, err) = invoke_output(
            &dir,
            &[
                "verify",
                "assumed.vclaim",
                "--allow-any-axioms",
                "--initial",
                "assumed.vlist",
                "--address",
                &address.to_string(),
            ],
            1,
        )?;
        assert!(
            err.contains(&format!(
                "requested address is only a trusted premise: {address}"
            )),
            "{err}"
        );
        Ok(())
    })
}

#[test]
fn verification_rejects_unpinned_initial_names() -> Result<()> {
    support::in_scratch(|dir| {
        use vlean_hash::{self as h, tag};
        use vlean_verify::wire::Preimage;
        let pin = h::reserved::reserved_names()
            .iter()
            .find(|p| p.spelling == "Nat.add")
            .unwrap();
        let ty = Hex::from(h::expr_sort(&h::level_zero()));
        for (name, label) in [
            (pin.name, "ordinaryLabel"),
            (h::name_str(&h::name_anon(), "other")?, pin.spelling),
        ] {
            let address = conditional_opening(
                &dir,
                label,
                [
                    Preimage(tag::ADDR_DEF, vec![0], vec![name.into(), ty, ty]),
                    Preimage(tag::INFO_DEF, vec![0], vec![ty, ty]),
                ],
            )?;
            let (_, err) = invoke_output(
                &dir,
                &[
                    "verify",
                    "assumed.vclaim",
                    "--initial",
                    "assumed.vlist",
                    "--address",
                    &address.to_string(),
                    "--no-axioms",
                ],
                1,
            )?;
            assert!(
                err.contains("reserved kernel name at another address"),
                "{err}"
            );
            assert!(err.contains("assumed.vlist"), "{err}");
        }
        Ok(())
    })
}

#[test]
fn verification_compares_initial_addresses_and_infos_against_export() -> Result<()> {
    support::in_scratch(|dir| {
        use std::io::BufReader;
        let export_path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/lean/InductiveAdmission.ndjson");
        let export = Export::read(BufReader::new(fs::File::open(&export_path)?))?;
        let mut index = vlean_verify::DeclarationIndex::new(&export);
        let declaration = index.hash(&"Nat.rec".parse()?)?;
        let opening = index.opening("Nat.rec", declaration.address, declaration.info)?;
        let mut wrong_address = opening.clone();
        wrong_address[0].1[1] ^= 1;
        let mut wrong_info = opening.clone();
        wrong_info[1].1[5] ^= 1;
        let mut wrong_name = opening.clone();
        wrong_name[1].2[0] = vlean_hash::name_str(&vlean_hash::name_anon(), "other")?.into();
        for (label, wrong, same_address) in [
            ("Nat.rec", wrong_address, false),
            ("Nat.rec", wrong_info, true),
            ("Nat.rec", wrong_name.clone(), true),
            ("unknown", wrong_name, true),
            ("Bool.rec", opening, true),
        ] {
            let address = conditional_opening(&dir, label, wrong)?;
            assert_eq!(address == declaration.address, same_address);
            let (_, err) = invoke_output(
                &dir,
                &[
                    "verify",
                    "assumed.vclaim",
                    "--initial",
                    "assumed.vlist",
                    "--export",
                    export_path.to_str().unwrap(),
                    "--address",
                    &address.to_string(),
                    "--no-axioms",
                ],
                1,
            )?;
            assert!(
                err.contains(&format!(
                    "initial declaration interface mismatch for {label:?}"
                )),
                "{err}"
            );
        }
        Ok(())
    })
}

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

fn verification_case(dir: &Path, label: &str, args: &[&str]) -> Result<(i32, String)> {
    let (code, stdout, stderr) = run_cli(dir, args)?;
    eprintln!("{label}: exit {code}, stdout {stdout:?}, stderr {stderr:?}");
    Ok((code, stderr))
}

fn reserved_export(name: &str) -> Result<(PathBuf, Export)> {
    use std::io::BufReader;
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean");
    let name = name.parse()?;
    for file in [
        "LiteralAdmission.ndjson",
        "NatArithmetic.ndjson",
        "VectorAttach.ndjson",
        "KernelNames.ndjson",
    ] {
        let path = fixtures.join(file);
        let export = Export::read(BufReader::new(fs::File::open(&path)?))?;
        if vlean_verify::DeclarationIndex::new(&export)
            .hash(&name)
            .is_ok()
        {
            return Ok((path, export));
        }
    }
    eyre::bail!(
        "reserved declaration {:?} missing from fixtures",
        name.input()
    );
}

#[test]
fn verify_flag_matrix() -> Result<()> {
    support::in_scratch(|dir| {
        use vlean_verify::wire::Preimage;
        let name = Hex::from(vlean_hash::name_str(&vlean_hash::name_anon(), "assumed")?);
        let ty = Hex::from(vlean_hash::expr_sort(&vlean_hash::level_zero()));
        let address = conditional_opening(
            &dir,
            "assumed",
            [
                Preimage(vlean_hash::tag::ADDR_AXIOM, vec![0], vec![name, ty]),
                Preimage(vlean_hash::tag::INFO_AXIOM, vec![0], vec![ty]),
            ],
        )?
        .to_string();
        let other = "0".repeat(64);
        let a = address.as_str();
        let o = other.as_str();
        let i = ["--initial", "assumed.vlist"];
        let base = ["verify", "assumed.vclaim"];
        let cases: Vec<(&str, Vec<&str>, i32)> = vec![
            ("no address, no policy", vec![], 2),
            ("no address, --no-axioms", vec!["--no-axioms"], 2),
            (
                "no address, --allow-any-axioms",
                vec!["--allow-any-axioms"],
                2,
            ),
            ("no address, --allow-axiom", vec!["--allow-axiom", o], 2),
            ("no address, json", vec!["--allow-any-axioms", "--json"], 2),
            ("address, no policy", vec!["--address", a], 2),
            (
                "address, no policy, initial",
                vec!["--address", a, i[0], i[1]],
                2,
            ),
            (
                "address, no policy, json",
                vec!["--address", a, "--json"],
                2,
            ),
            (
                "no-axioms + allow-any",
                vec!["--address", a, "--no-axioms", "--allow-any-axioms"],
                2,
            ),
            (
                "allow-axiom + allow-any",
                vec!["--address", a, "--allow-axiom", o, "--allow-any-axioms"],
                2,
            ),
            (
                "no-axioms + allow-axiom",
                vec!["--address", a, "--no-axioms", "--allow-axiom", o],
                2,
            ),
            (
                "all three",
                vec![
                    "--address",
                    a,
                    "--no-axioms",
                    "--allow-axiom",
                    o,
                    "--allow-any-axioms",
                ],
                2,
            ),
            (
                "allow-any twice",
                vec!["--address", a, "--allow-any-axioms", "--allow-any-axioms"],
                2,
            ),
            (
                "empty address value",
                vec!["--address", "", "--no-axioms"],
                2,
            ),
            (
                "premise, allow-any",
                vec!["--address", a, "--allow-any-axioms", i[0], i[1]],
                1,
            ),
            (
                "premise, no-axioms",
                vec!["--address", a, "--no-axioms", i[0], i[1]],
                1,
            ),
            (
                "premise, allow-axiom",
                vec!["--address", a, "--allow-axiom", a, i[0], i[1]],
                1,
            ),
            (
                "premise, two allow-axiom",
                vec![
                    "--address",
                    a,
                    "--allow-axiom",
                    a,
                    "--allow-axiom",
                    o,
                    i[0],
                    i[1],
                ],
                1,
            ),
            (
                "premise, json",
                vec!["--address", a, "--allow-any-axioms", i[0], i[1], "--json"],
                1,
            ),
            (
                "premise and a missing address",
                vec![
                    "--address",
                    a,
                    "--address",
                    o,
                    "--allow-any-axioms",
                    i[0],
                    i[1],
                ],
                1,
            ),
            (
                "missing address only",
                vec!["--address", o, "--allow-any-axioms", i[0], i[1]],
                1,
            ),
            (
                "conditional without --initial",
                vec!["--address", a, "--allow-any-axioms"],
                1,
            ),
            (
                "initial with strict",
                vec![
                    "--address",
                    a,
                    "--allow-any-axioms",
                    i[0],
                    i[1],
                    "--strict-publication",
                    "assumed.vlist",
                    "--export",
                    "x",
                ],
                2,
            ),
        ];
        for (label, extra, want) in cases {
            let mut args = base.to_vec();
            args.extend(extra);
            let (code, stderr) = verification_case(&dir, label, &args)?;
            assert_eq!(code, want, "{label}: {stderr}");
            if label.starts_with("premise") {
                assert!(
                    stderr.contains("requested address is only a trusted premise"),
                    "{label}: {stderr}"
                );
            }
            if label == "missing address only" {
                assert!(
                    stderr.contains(&format!("requested address missing: {o}")),
                    "{stderr}"
                );
            }
        }
        for prerequisite in [
            ["--initial", "assumed.vlist"],
            ["--export", "partial.ndjson"],
        ] {
            let mut args = base.to_vec();
            args.extend(["--no-axioms", "--address", a, "--allow-unresolved-initial"]);
            args.extend(prerequisite);
            let (code, stdout, stderr) = run_cli(&dir, &args)?;
            assert_eq!(code, 2);
            assert!(stdout.is_empty() && stderr.contains("required"), "{stderr}");
        }
        Ok(())
    })
}

/// Initial lists against reserved pins and a consumer export.
#[test]
fn initial_lists_enforce_pins_and_export_audits() -> Result<()> {
    support::in_scratch(|dir| {
        use std::io::BufReader;
        use vlean_hash::{self as h, tag};
        use vlean_verify::wire::Preimage;
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let phase_path = root.join("tests/lean/PhaseA.ndjson");
        let phase = Export::read(BufReader::new(fs::File::open(&phase_path)?))?;
        let run = |label: &str,
                   decl: vlean_verify::wire::Declaration,
                   leaf: &str,
                   export: Option<&Path>|
         -> Result<String> {
            let address = conditional_opening(&dir, leaf, decl)?.to_string();
            let mut args = vec![
                "verify",
                "assumed.vclaim",
                "--initial",
                "assumed.vlist",
                "--address",
                &address,
                "--no-axioms",
            ];
            if let Some(e) = export {
                args.extend(["--export", e.to_str().unwrap()]);
            }
            let (code, stderr) = verification_case(&dir, label, &args)?;
            assert_eq!(code, 1, "{label}");
            Ok(stderr)
        };
        let premise = "requested address is only a trusted premise";
        let pin = |s: &str| {
            h::reserved::reserved_names()
                .iter()
                .find(|p| p.spelling == s)
                .unwrap()
        };

        // V-05: a definition named Nat.add with another body.
        let nat = Hex::from(pin("Nat").address);
        let body = Hex::from(h::expr_sort(&h::level_zero()));
        let lookalike = [
            Preimage(
                tag::ADDR_DEF,
                vec![0],
                vec![pin("Nat.add").name.into(), nat, body],
            ),
            Preimage(tag::INFO_DEF, vec![0], vec![nat, body]),
        ];
        for export in [None, Some(phase_path.as_path())] {
            for label in ["Nat.add", "innocent"] {
                let err = run("Nat.add lookalike", lookalike.clone(), label, export)?;
                assert!(
                    err.contains("reserved kernel name at another address"),
                    "{err}"
                );
            }
        }
        // The same for an inductive member and a quotient member.
        let block = body;
        let fake_nat = [
            Preimage(tag::ADDR_MEMBER, vec![0, 0, 0], vec![block]),
            Preimage(
                tag::INFO_IND,
                vec![0, 0, 0, 2, 1],
                vec![pin("Nat").name.into(), body],
            ),
        ];
        let err = run("inductive named Nat elsewhere", fake_nat, "Elsewhere", None)?;
        assert!(
            err.contains("reserved kernel name at another address"),
            "{err}"
        );
        let fake_quot = [
            Preimage(tag::ADDR_QUOT, vec![0], vec![body]),
            Preimage(tag::INFO_QUOT, vec![1], vec![body]),
        ];
        let err = run("quotient template elsewhere", fake_quot, "Elsewhere", None)?;
        assert!(
            err.contains("reserved kernel name at another address"),
            "{err}"
        );

        // The genuine Nat.add passes the pin (the next check is the premise rule).
        for spelling in [
            "Nat.add",
            "Nat",
            "Nat.succ",
            "Quot",
            "Quot.lift",
            "Eq",
            "autoParam",
        ] {
            let (fresh_path, fresh) = reserved_export(spelling)?;
            let mut index = vlean_verify::DeclarationIndex::new(&fresh);
            let d = index.hash(&spelling.parse()?)?;
            assert_eq!(d.address, Hex::from(pin(spelling).address), "{spelling}");
            let opening = index.opening(spelling, d.address, d.info)?;
            for export in [None, Some(fresh_path.as_path())] {
                let err = run(
                    "genuine reserved declaration",
                    opening.clone(),
                    spelling,
                    export,
                )?;
                assert!(err.contains(premise), "{spelling}: {err}");
            }
        }

        // Entries the export resolves and entries it does not.
        let mut index = vlean_verify::DeclarationIndex::new(&phase);
        let poly = index.hash(&"polyId".parse()?)?;
        let genuine = index.opening("polyId", poly.address, poly.info)?;
        let err = run(
            "genuine definition",
            genuine.clone(),
            "polyId",
            Some(&phase_path),
        )?;
        assert!(err.contains(premise), "{err}");
        let mut other_value = genuine.clone();
        other_value[0].2[2] = body;
        other_value[1].2[1] = body;
        let err = run(
            "definition with another value",
            other_value.clone(),
            "polyId",
            Some(&phase_path),
        )?;
        assert!(
            err.contains("initial declaration interface mismatch"),
            "{err}"
        );
        let err = run(
            "the same under another label",
            other_value.clone(),
            "somethingElse",
            Some(&phase_path),
        )?;
        assert!(
            err.contains("initial declaration interface mismatch"),
            "{err}"
        );
        // Without the export nothing compares the entry.
        let err = run(
            "definition with another value, no export",
            other_value.clone(),
            "polyId",
            None,
        )?;
        assert!(err.contains(premise), "{err}");
        // An absent name is reported under the default audit policy.
        let mut unknown = other_value.clone();
        unknown[0].2[0] = Hex::from(h::name_str(&h::name_anon(), "notInExport")?);
        let err = run(
            "unknown name",
            unknown.clone(),
            "notInExport",
            Some(&phase_path),
        )?;
        assert!(err.contains("initial export could not resolve:"), "{err}");
        // An exported label on an unknown name.
        let err = run(
            "unknown name under an exported label",
            unknown,
            "polyId",
            Some(&phase_path),
        )?;
        assert!(
            err.contains("initial declaration interface mismatch"),
            "{err}"
        );
        // A statement nobody proved, as a trusted theorem under a fresh name.
        let cheat_name = Hex::from(h::name_str(&h::name_anon(), "cheat")?);
        let cheat = [
            Preimage(tag::ADDR_THM, vec![0], vec![cheat_name, body]),
            Preimage(tag::INFO_THM, vec![0], vec![body]),
        ];
        let address = conditional_opening(&dir, "cheat", cheat)?;
        let text = address.to_string();
        let mut args = vec![
            "verify",
            "assumed.vclaim",
            "--initial",
            "assumed.vlist",
            "--address",
            &text,
            "--no-axioms",
            "--export",
            phase_path.to_str().unwrap(),
            "--json",
        ];
        let (code, stdout, stderr) = run_cli(&dir, &args)?;
        assert_eq!(code, 1);
        assert!(
            stderr.contains("initial export could not resolve:"),
            "{stderr}"
        );
        assert!(
            stderr.contains(&format!("{:?} {address}", "cheat")),
            "{stderr}"
        );
        assert_eq!(
            serde_json::from_str::<Value>(&stdout)?,
            json!({"result":"rejected", "initial":{"unresolved":[{"label":"cheat","address":address,"name_digest":cheat_name}]}})
        );
        args.push("--allow-unresolved-initial");
        let (code, _, stderr) = run_cli(&dir, &args)?;
        assert_eq!(code, 1);
        assert!(stderr.contains(premise), "{stderr}");
        Ok(())
    })
}

/// The consumer hasher reproduces every reserved pin from the Lean fixtures.
#[test]
fn cli_hash_matches_all_reserved_pins() -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for pin in vlean_hash::reserved::reserved_names() {
        let (fresh, _) = reserved_export(pin.spelling)?;
        let out = invoke(
            &root,
            &["hash", pin.spelling, "--export", fresh.to_str().unwrap()],
            0,
        )?;
        assert_eq!(
            out.trim(),
            Hex::from(pin.address).to_string(),
            "{}",
            pin.spelling
        );
    }
    Ok(())
}

/// A leaf at a reserved address whose info names something else.
#[test]
fn export_audit_checks_reserved_address_under_another_name() -> Result<()> {
    support::in_scratch(|dir| {
        for spelling in ["Nat", "Nat.succ"] {
            let (fresh_path, fresh) = reserved_export(spelling)?;
            let mut index = vlean_verify::DeclarationIndex::new(&fresh);
            let d = index.hash(&spelling.parse()?)?;
            let mut forged = index.opening(spelling, d.address, d.info)?;
            // Another name and another interface under the genuine address.
            forged[1].2[0] = Hex::from(vlean_hash::name_str(&vlean_hash::name_anon(), "Evil")?);
            forged[1].1[1] += 1;
            for (label, export, want) in [
                ("Evil", None, "requested address is only a trusted premise"),
                // The label is reserved and the address is the pin, so the pin check passes
                // although the info names another declaration with another interface.
                (
                    spelling,
                    None,
                    "requested address is only a trusted premise",
                ),
                (
                    "Evil",
                    Some(fresh_path.as_path()),
                    "initial declaration interface mismatch",
                ),
                (
                    spelling,
                    Some(fresh_path.as_path()),
                    "initial declaration interface mismatch",
                ),
            ] {
                let address = conditional_opening(&dir, label, forged.clone())?.to_string();
                assert_eq!(address, d.address.to_string());
                let mut args = vec![
                    "verify",
                    "assumed.vclaim",
                    "--initial",
                    "assumed.vlist",
                    "--address",
                    &address,
                    "--no-axioms",
                ];
                if let Some(e) = export {
                    args.extend(["--export", e.to_str().unwrap()]);
                }
                let (code, stderr) = verification_case(
                    &dir,
                    &format!("{spelling} address, info named Evil, label {label}"),
                    &args,
                )?;
                assert_eq!(code, 1);
                assert!(stderr.contains(want), "{stderr}");
            }
        }
        Ok(())
    })
}
