use super::*;
use vlean_hash as h;
use vlean_plan::Plan;

fn exported_address(dir: &Path, export: &Path, name: &str) -> Result<String> {
    Ok(invoke(
        dir,
        &["hash", name, "--export", export.to_str().unwrap()],
        0,
    )?
    .trim()
    .to_owned())
}

struct Driver<'a> {
    binary: &'a Path,
    root: &'a Path,
    dir: &'a Path,
}
impl Driver<'_> {
    fn command(
        &self,
        action: &str,
        fixture: &str,
        work: &str,
        rows: u64,
        extra: &[&str],
        code: i32,
    ) -> Result<(Value, String)> {
        let out = Command::new("timeout")
            .current_dir(self.dir)
            .arg("900")
            .arg(self.binary)
            .arg(action)
            .arg(
                self.root
                    .join("tests/lean")
                    .join(format!("{fixture}.ndjson")),
            )
            .args([
                "--work-dir",
                work,
                "--rows",
                &rows.to_string(),
                "--memory-mib",
                "4096",
                "--json",
            ])
            .args(extra)
            .output()?;
        let err = String::from_utf8(out.stderr)?;
        ensure!(
            out.status.code() == Some(code),
            "{action} {fixture} {extra:?}: {}: {err}",
            out.status
        );
        let mut json: Value = if out.stdout.is_empty() {
            Value::Null
        } else {
            serde_json::from_slice(&out.stdout)?
        };
        if action == "prove" && !json.is_null() {
            let timing = json.as_object_mut().unwrap().remove("timing").unwrap();
            assert!(timing["seconds"].as_f64().unwrap() > 0.0);
            if code == 0 {
                for stage in ["kernel", "link", "join"] {
                    assert!(timing["stage_seconds"][stage].as_f64().unwrap() > 0.0);
                }
            }
        }
        Ok((json, err))
    }
}
pub(super) fn empty(root: &Path, dir: &Path, bin: &Path) -> Result<PathBuf> {
    // Keep the independent, axiom-free theorem in the final branch and the
    // axiom-bearing claim in the base so the claim tests exercise both sides.
    let mut export = rows(&root.join("tests/lean/PhaseA.ndjson"))?;
    let id = export
        .iter()
        .find(|row| row["str"]["pre"] == 0 && row["str"]["str"] == "idProof")
        .and_then(|row| row["in"].as_u64())
        .expect("idProof name");
    let theorem = export
        .iter()
        .position(|row| row["thm"]["name"] == id)
        .expect("idProof declaration");
    let theorem = export.remove(theorem);
    export.push(theorem);
    let fixtures = dir.join("tests/lean");
    fs::create_dir_all(&fixtures)?;
    let input = fixtures.join("PhaseA.ndjson");
    save_rows(&input, &export)?;
    let driver = Driver {
        root: dir,
        dir,
        binary: bin,
    };
    let (plan, _) = driver.command("plan", "PhaseA", "empty.work", 65, &[], 0)?;
    let (proved, _) = driver.command(
        "prove",
        "PhaseA",
        "empty.work",
        65,
        &["-o", "full.vlean"],
        0,
    )?;
    assert_eq!(plan, proved);
    let human = Command::new(bin)
        .current_dir(dir)
        .arg("plan")
        .arg(&input)
        .args([
            "--work-dir",
            "empty.work",
            "--rows",
            "65",
            "--memory-mib",
            "4096",
        ])
        .output()?;
    ensure!(human.status.success(), "human plan failed");
    let output = String::from_utf8(human.stdout)?;
    for field in [
        "Before:",
        "After:",
        "To prove:",
        "Already in the initial set: none",
        "Excluded:",
        "Batches:",
    ] {
        assert!(output.contains(field));
    }
    let root = rows(&dir.join("empty.work/after.vlist"))?[0]["after"].clone();
    assert_eq!(proved["after"], root);
    assert_eq!(rows(&dir.join("full.vlean"))?[0]["after"], root);
    let doc = rows(&dir.join("full.vlean"))?;
    assert!(doc.iter().any(|r| r["name"] == "useAxiom"));
    Ok(dir.join("empty.work"))
}
pub(super) fn layers(root: &Path, dir: &Path, bin: &Path) -> Result<()> {
    let d = Driver {
        root,
        dir,
        binary: bin,
    };
    let (base, _) = d.command(
        "prove",
        "PhaseBase",
        "base.work",
        256,
        &["-o", "base.vlean"],
        0,
    )?;
    // Keep the extension at J0 so both aggregation associations exercise
    // the lift of a single-batch child.
    let ext_rows = 4096;
    let ext = ["--initial", "base.vlean", "-o", "ext.vlean"];
    let (x, _) = d.command("prove", "PhaseA", "ext.work", ext_rows, &ext, 0)?;
    assert_eq!(x["before"], base["after"]);
    assert_eq!(x["skipped"], json!(["baseP", "baseProof"]));
    let publication = rows(&dir.join("ext.vlean"))?;
    assert_eq!(publication[1], json!({"k":"base","root":base["after"]}));
    assert!(publication
        .iter()
        .all(|v| v["name"] != "baseProof" && v["name"] != "baseP"));
    aggregate_layers(&d, &publication)?;
    fs::write(dir.join("blocked.vlean"), b"previous")?;
    let (_, err) = d.command(
        "prove",
        "PhaseA",
        "ext.work",
        ext_rows + 1,
        &[
            "--partial",
            "--initial",
            "base.vlean",
            "-o",
            "blocked.vlean",
        ],
        1,
    )?;
    assert!(err.contains("different") && fs::read(dir.join("blocked.vlean"))? == b"previous");
    let claim = "layer.vclaim";
    invoke(dir, &["open", "ext.vlean", "useAxiom", "-o", claim], 0)?;
    fs::copy(
        root.join("tests/lean/PhaseA.comparator.json"),
        dir.join("phase-config.json"),
    )?;
    assert!(invoke_output(
        dir,
        &[
            "comparator",
            "--claim",
            claim,
            "--config",
            "phase-config.json",
            "--challenge-from-export",
            root.join("tests/lean/PhaseA.ndjson").to_str().unwrap()
        ],
        1
    )?
    .1
    .contains("from the empty accumulator; use vlean aggregate"));
    let address = exported_address(dir, &root.join("tests/lean/PhaseA.ndjson"), "useAxiom")?;
    invoke(
        dir,
        &["verify", claim, "--allow-any-axioms", "--address", &address],
        1,
    )?;
    assert!(invoke(
        dir,
        &[
            "verify",
            claim,
            "--allow-any-axioms",
            "--address",
            &address,
            "--initial",
            "base.vlean"
        ],
        0
    )?
    .contains("conditional on 2 trusted declarations"));
    let (list, resume) = d.command(
        "prove",
        "PhaseA",
        "ext.work",
        ext_rows,
        &["--initial", "base.work/after.vlist", "-o", "list.vlean"],
        0,
    )?;
    assert_eq!(list, x);
    let finished = |stderr: &str| {
        support::jobs(stderr)
            .iter()
            .any(|&(outcome, _)| outcome == "Finished")
    };
    assert!(!finished(&resume));
    assert_eq!(
        fs::read(dir.join("ext.vlean"))?,
        fs::read(dir.join("list.vlean"))?
    );
    // Omit one certificate in a copy. Its K proof still verifies, so it is not recorded again.
    let copy = dir.join("repair.work");
    let copied = Command::new("cp")
        .args(["-a"])
        .arg(dir.join("ext.work"))
        .arg(&copy)
        .status()?;
    ensure!(copied.success(), "copy resumable run");
    // The directory also holds each certificate's `.check` record, so pick a certificate.
    let cert = fs::read_dir(copy.join("certificates"))?
        .map(|entry| Ok(entry?.path()))
        .collect::<Result<Vec<_>>>()?
        .into_iter()
        .find(|path| path.extension().is_some_and(|e| e == "bin"))
        .unwrap();
    fs::rename(&cert, cert.with_extension("interrupted"))?;
    let (repaired, trace) = d.command("prove", "PhaseA", "repair.work", ext_rows, &ext, 0)?;
    assert_eq!(repaired, x);
    assert!(!finished(&trace) && !cert.exists());
    for (rows, extra) in [
        (ext_rows + 1, ext.as_slice()),
        (ext_rows, ["-o", "unexpected.vlean"].as_slice()),
    ] {
        let (value, err) = d.command("prove", "PhaseA", "ext.work", rows, extra, 1)?;
        assert!(value.is_null() && err.contains("different"));
    }
    for extra in [
        vec!["--initial", "base.vlean", "-o", "nothing.vlean"],
        vec![
            "--partial",
            "--initial",
            "base.vlean",
            "-o",
            "nothing.vlean",
        ],
    ] {
        let (zero, err) = d.command("prove", "PhaseBase", "zero.work", 256, &extra, 1)?;
        assert!(err.contains("zero new batches"));
        assert_eq!(zero["batches"], json!([]));
        assert!(!dir.join("nothing.vlean").exists());
    }
    d.command("plan", "PhaseBase", "pin-change.work", 500, &[], 0)?;
    let (_, msg) = d.command("plan", "Excluded", "pin-change.work", 500, &[], 0)?;
    assert!(
        msg.contains("Replaced pinned plan")
            && d.dir.join("pin-change.work/previous-after.vlist").is_file()
            && !d.dir.join("pin-change.work/after.vlist").exists()
    );
    // A theorem at the same address and interface with an empty bound is another core.
    let mut leaf = publication
        .iter()
        .find(|r| r["name"] == "useAxiom")
        .unwrap()
        .clone();
    let digest = |k: &str| -> Result<_> { Ok(leaf[k].as_str().unwrap().parse::<Hex>()?.digest()) };
    let different = Hex::from(h::leaf(&h::core(
        &digest("address")?,
        &digest("info")?,
        &h::axiom_set(&[])?,
    )));
    leaf["set"] = json!(0);
    save_rows(
        &dir.join("different.vlist"),
        &[
            serde_json::to_value(Record::header(Kind::List, Hex::empty(), different))?,
            json!({"k":"set","id":0,"axioms":[]}),
            leaf,
        ],
    )?;
    let (plan, _) = d.command(
        "plan",
        "PhaseA",
        "different.work",
        256,
        &["--initial", "different.vlist"],
        0,
    )?;
    assert_eq!(plan["skipped"], json!([]));
    assert!(plan["covered"]
        .as_array()
        .unwrap()
        .contains(&json!("useAxiom")));
    // Renaming the display hint of that initial entry cannot supply baseP's core.
    let mut renamed = super::rows(&dir.join("different.vlist"))?;
    renamed[2]["name"] = json!("baseP");
    save_rows(&dir.join("same-name.vlist"), &renamed)?;
    let (named, _) = d.command(
        "plan",
        "PhaseBase",
        "same-name.work",
        256,
        &["--initial", "same-name.vlist"],
        0,
    )?;
    assert_eq!(named["skipped"], json!([]));
    // 500 rows admit Nat with its generated recursor check but exclude OfNat.
    let (planned, _) = d.command("plan", "Excluded", "excluded.work", 500, &[], 0)?;
    assert!(!dir.join("excluded.work/after.vlist").exists());
    fs::write(dir.join("refused.vlean"), "old")?;
    let (refused, _) = d.command(
        "prove",
        "Excluded",
        "excluded.work",
        500,
        &["-o", "refused.vlean"],
        1,
    )?;
    assert_eq!(planned, refused);
    assert_eq!(fs::read(dir.join("refused.vlean"))?, b"old");
    let (partial, _) = d.command(
        "prove",
        "Excluded",
        "excluded.work",
        500,
        &["--partial", "-o", "partial.vlean"],
        0,
    )?;
    assert_eq!(partial, planned);
    let excl = partial["excluded"].as_array().unwrap();
    let reason = excl.iter().find(|u| u["unit"] == "OfNat").unwrap()["reason"]
        .as_str()
        .unwrap();
    let needed: usize = reason
        .strip_prefix("OfNat cannot be cut: it needs ")
        .and_then(|s| s.split_once(" rule rows"))
        .unwrap_or_else(|| panic!("missing OfNat row count in {reason}"))
        .0
        .parse()?;
    assert!(needed > 500 && reason.contains("within a budget of 500 rows / 4096 MiB"));
    assert!(reason.contains(&format!("--rows {needed} --memory-mib 4096")));
    assert!(excl.iter().any(|u| u["unit"] == "hiddenLiteral"
        && u["reason"].as_str().unwrap().starts_with("dependency: ")));
    let kept = rows(&dir.join("partial.vlean"))?;
    for u in excl {
        for name in u["members"].as_array().unwrap() {
            assert!(kept.iter().all(|r| &r["name"] != name));
        }
    }
    let (q, _) = d.command(
        "prove",
        "QuotBase",
        "quot.work",
        4096,
        &["-o", "quot.vlean"],
        0,
    )?;
    assert_eq!(q["excluded"], json!([]));
    invoke(
        dir,
        &[
            "open",
            "quot.vlean",
            "Eq",
            "Eq.refl",
            "Eq.rec",
            "Quot",
            "Quot.mk",
            "Quot.lift",
            "Quot.ind",
            "-o",
            "quot.vclaim",
        ],
        0,
    )?;
    let quot_export = root.join("tests/lean/QuotBase.ndjson");
    let quot = exported_address(dir, &quot_export, "Quot")?;
    invoke(
        dir,
        &[
            "verify",
            "quot.vclaim",
            "--allow-any-axioms",
            "--address",
            &quot,
        ],
        0,
    )?;
    invoke(
        dir,
        &[
            "verify",
            "quot.vclaim",
            "--allow-any-axioms",
            "--address",
            &quot,
            "--strict-publication",
            "quot.vlean",
            "--export",
            root.join("tests/lean/QuotBase.ndjson").to_str().unwrap(),
        ],
        0,
    )?;
    // Admit the complete Eq block but export only its two missing members.
    let mut eq = rows(&dir.join("quot.vlean"))?
        .into_iter()
        .find(|r| r["name"] == "Eq")
        .unwrap();
    eq["set"] = 0.into();
    let word =
        |field: &str| -> Result<_> { Ok(eq[field].as_str().unwrap().parse::<Hex>()?.digest()) };
    let hash = Hex::from(h::leaf(&h::core(
        &word("address")?,
        &word("info")?,
        &h::axiom_set(&[])?,
    )));
    save_rows(
        &dir.join("eq.vlist"),
        &[
            serde_json::to_value(Record::header(Kind::List, Hex::empty(), hash))?,
            json!({"k":"set","id":0,"axioms":[]}),
            eq,
        ],
    )?;
    let (subset, _) = d.command(
        "plan",
        "QuotBase",
        "subset.work",
        4096,
        &["--initial", "eq.vlist"],
        0,
    )?;
    assert_eq!(subset["excluded"], json!([]));
    let planned = rows(&dir.join("subset.work/after.vlist"))?;
    for name in ["Eq", "Eq.refl", "Eq.rec"] {
        assert_eq!(planned.iter().filter(|r| r["name"] == name).count(), 1);
    }
    d.command(
        "prove",
        "QuotBase",
        "subset.work",
        4096,
        &["--initial", "eq.vlist", "-o", "subset.vlean"],
        0,
    )?;
    invoke(
        dir,
        &["open", "subset.vlean", "Eq.refl", "-o", "subset.vclaim"],
        0,
    )?;
    let refl = exported_address(dir, &quot_export, "Eq.refl")?;
    invoke(
        dir,
        &[
            "verify",
            "subset.vclaim",
            "--allow-any-axioms",
            "--address",
            &refl,
            "--export",
            quot_export.to_str().unwrap(),
            "--initial",
            "eq.vlist",
        ],
        0,
    )?;
    Ok(())
}

#[test]
fn rejected_recording_excludes_its_dependents() -> Result<()> {
    support::in_scratch(|dir| {
        let fixture = include_str!("../../../../tests/lean/PhaseA.ndjson");
        let input = dir.join("bad-proof.ndjson");
        let mut export = fixture.replace(
            r#""name":10,"type":9,"value":18"#,
            r#""name":10,"type":9,"value":1"#,
        );
        assert_ne!(export, fixture);
        export.push_str(concat!(
            r#"{"in":16,"str":{"pre":0,"str":"badChild"}}"#,
            "\n",
            r#"{"const":{"name":10,"us":[]},"ie":23}"#,
            "\n",
            r#"{"thm":{"all":[16],"levelParams":[],"name":16,"type":9,"value":23}}"#,
            "\n",
        ));
        fs::write(&input, export)?;
        let command = |action: &str, extra: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_vlean"))
                .current_dir(&dir)
                .arg(action)
                .arg(&input)
                .args([
                    "--rows",
                    "380",
                    "--memory-mib",
                    "4096",
                    "--work-dir",
                    "work",
                    "--json",
                ])
                .args(extra)
                .output()
        };
        let output = command("plan", &[])?;
        ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report: Value = serde_json::from_slice(&output.stdout)?;
        assert!(report["covered"]
            .as_array()
            .unwrap()
            .contains(&json!("useAxiom")));
        let excluded = report["excluded"].as_array().unwrap();
        assert!(excluded.iter().any(|entry| {
            entry["unit"] == "idProof"
                && entry["reason"]
                    .as_str()
                    .unwrap()
                    .starts_with("kernel-reject: native-rejection")
        }));
        assert!(excluded.iter().any(|entry| {
            entry["unit"] == "badChild" && entry["reason"] == "dependency: idProof"
        }));
        let output = command("prove", &["-o", "strict.vlean"])?;
        assert_eq!(output.status.code(), Some(1));
        assert!(!dir.join("strict.vlean").exists());
        Ok(())
    })
}

#[test]
fn a_fresh_run_saves_its_cut_plan_before_proving_a_rearrange() -> Result<()> {
    support::in_scratch(|dir| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .canonicalize()?;
        let driver = Driver {
            binary: Path::new(env!("CARGO_BIN_EXE_vlean")),
            root: &root,
            dir: &dir,
        };
        let options = ["-o", "cut.vlean"];
        let (_, stderr) = driver.command("prove", "IdProof", "work", 12, &options, 0)?;
        assert_eq!(
            support::jobs(&stderr)[..3],
            [
                ("Started", "plan"),
                ("Finished", "plan"),
                ("Started", "kernel 0")
            ]
        );
        let plan = vlean_plan::pipeline::read_plan(&dir.join("work"))?;
        assert!(plan.pieces.len() > 1 && !plan.prunes.is_empty());
        let doc = vlean_verify::wire::Document::load(&dir.join("cut.vlean"))?;
        vlean_verify::Verifier::local()?.authenticate(&doc)?;
        // Planning alone saves the same files.
        driver.command("plan", "IdProof", "planned", 12, &[], 0)?;
        for file in ["plan.json", "manifest.json", "plan.sha256", "after.vlist"] {
            assert_eq!(
                fs::read(dir.join("work").join(file))?,
                fs::read(dir.join("planned").join(file))?,
                "{file}"
            );
        }
        Ok(())
    })
}

fn aggregate_layers(d: &Driver<'_>, ext: &[Value]) -> Result<()> {
    let run = |args: &[&str], code| -> Result<String> {
        let result = Command::new("timeout")
            .current_dir(d.dir)
            .arg("900")
            .arg(d.binary)
            .args(args)
            .output()?;
        let err = String::from_utf8(result.stderr)?;
        ensure!(
            result.status.code() == Some(code),
            "{args:?}: {} {err}",
            result.status
        );
        Ok(if code == 0 {
            String::from_utf8(result.stdout)?
        } else {
            err
        })
    };
    let join = |a, b, c| run(&["aggregate", a, b, "--output", c, "--json"], 0);
    let agg_args = ["aggregate", "base.vlean", "ext.vlean", "-o", "closed.vlean"];
    let mut aggregate = Command::new(d.binary);
    aggregate.current_dir(d.dir).args(agg_args);
    support::interrupt(&mut aggregate, 9, |line| line == "Started aggregate")?;
    assert!(!d.dir.join("closed.vlean").exists());
    join("base.vlean", "ext.vlean", "closed.vlean")?;
    let closed = rows(&d.dir.join("closed.vlean"))?;
    assert_eq!(&closed[1..closed.len() - 1], &ext[1..ext.len() - 1]);
    assert_eq!(closed[0]["before"], json!(Hex::empty()));
    assert_eq!(closed[0]["after"], ext[0]["after"]);
    let base_bytes = fs::read(d.dir.join("base.vlean"))?;
    assert!(run(&["open", "ext.vlean", "baseP", "-o", "base.vlean"], 2)?.contains("is input"));
    let (_, err) = d.command(
        "prove",
        "PhaseThird",
        "alias.work",
        256,
        &["--initial", "ext.vlean", "-o", "base.vlean"],
        2,
    )?;
    assert!(err.contains("is input"));
    assert!(!d.dir.join("alias.work").exists());
    assert_eq!(fs::read(d.dir.join("base.vlean"))?, base_bytes);
    let open = |src, name| run(&["open", src, name, "-o", "agg.vclaim"], 0);
    let phase = d.root.join("tests/lean/PhaseA.ndjson");
    let base_p = exported_address(d.dir, &phase, "baseP")?;
    let use_axiom = exported_address(d.dir, &phase, "useAxiom")?;
    let top_p = exported_address(d.dir, &d.root.join("tests/lean/PhaseThird.ndjson"), "topP")?;
    for (name, address) in [("baseP", &base_p), ("useAxiom", &use_axiom)] {
        open("closed.vlean", name)?;
        assert!(run(
            &[
                "verify",
                "agg.vclaim",
                "--allow-any-axioms",
                "--address",
                address
            ],
            0
        )?
        .contains("Initial: empty accumulator"));
    }
    run(
        &[
            "comparator",
            "--config",
            d.root
                .join("tests/lean/PhaseA.comparator.json")
                .to_str()
                .unwrap(),
            "--challenge-from-export",
            d.root.join("tests/lean/PhaseA.ndjson").to_str().unwrap(),
            "--claim",
            "agg.vclaim",
        ],
        0,
    )?;
    run(
        &[
            "verify",
            "agg.vclaim",
            "--allow-any-axioms",
            "--address",
            &use_axiom,
            "--strict-publication",
            "closed.vlean",
            "--export",
            d.root.join("tests/lean/PhaseA.ndjson").to_str().unwrap(),
        ],
        0,
    )?;
    d.command(
        "prove",
        "PhaseThird",
        "third.work",
        256,
        &["--initial", "ext.vlean", "-o", "third.vlean"],
        0,
    )?;
    open("third.vlean", "topP")?;
    fs::create_dir(d.dir.join("detached"))?;
    fs::copy(d.dir.join("ext.vlean"), d.dir.join("detached/ext.vlean"))?;
    assert!(run(
        &[
            "verify",
            "agg.vclaim",
            "--allow-any-axioms",
            "--address",
            &top_p,
            "--initial",
            "detached/ext.vlean",
            "--base",
            "base.vlean"
        ],
        0
    )?
    .contains("conditional"));
    assert!(run(
        &[
            "verify",
            "agg.vclaim",
            "--allow-any-axioms",
            "--address",
            &top_p,
            "--initial",
            "detached/ext.vlean"
        ],
        1
    )?
    .contains("supply --base"));
    // All three single-batch publications finish at J0. The nested joins lift
    // SECOND on the left association and FIRST on the right association.
    for name in ["base.work", "ext.work", "third.work"] {
        let p: Plan = vlean_plan::pipeline::read_plan(&d.dir.join(name))?;
        assert_eq!(p.nodes.last().unwrap().layer, 1);
    }
    assert!(run(
        &[
            "aggregate",
            "closed.vlean",
            "third.vlean",
            "-o",
            "base.vlean"
        ],
        2
    )?
    .contains("is input"));
    assert_eq!(fs::read(d.dir.join("base.vlean"))?, base_bytes);
    assert!(!d.dir.join("base.vlean.work").exists());
    join("closed.vlean", "third.vlean", "left.vlean")?;
    join("ext.vlean", "third.vlean", "bc.vlean")?;
    let cached = fs::read_dir(d.dir.join("closed.vlean.work"))?
        .filter_map(|entry| entry.ok())
        .map(|e| e.path())
        .find(|p| p.is_dir())
        .unwrap()
        .join("aggregate.proof");
    let other = Document::load(&d.dir.join("bc.vlean"))?;
    for replacement in [other.proof_bytes()?, b"broken"] {
        fs::write(&cached, replacement)?;
        join("base.vlean", "ext.vlean", "closed.vlean")?;
        assert_ne!(fs::read(&cached)?, replacement);
        let repaired = Document::load(&d.dir.join("closed.vlean"))?;
        assert_eq!(
            (repaired.before, repaired.after),
            (Hex::empty(), ext[0]["after"].as_str().unwrap().parse()?)
        );
    }
    open("bc.vlean", "topP")?;
    assert!(run(
        &[
            "verify",
            "agg.vclaim",
            "--allow-any-axioms",
            "--address",
            &top_p,
            "--initial",
            "base.vlean"
        ],
        0
    )?
    .contains("conditional on 2"));
    join("base.vlean", "bc.vlean", "right.vlean")?;
    assert_eq!(
        rows(&d.dir.join("left.vlean"))?[0],
        rows(&d.dir.join("right.vlean"))?[0]
    );
    for publication in ["left.vlean", "right.vlean"] {
        open(publication, "baseP")?;
        assert!(run(
            &[
                "verify",
                "agg.vclaim",
                "--allow-any-axioms",
                "--address",
                &base_p
            ],
            0
        )?
        .contains("Initial: empty accumulator"));
    }
    let mut ax = rows(&d.dir.join("base.vlean"))?
        .into_iter()
        .find(|r| r["name"] == "baseP")
        .unwrap();
    ax["set"] = json!(0);
    let digest = |k: &str| -> Result<_> { Ok(ax[k].as_str().unwrap().parse::<Hex>()?.digest()) };
    let root = Hex::from(h::leaf(&h::core(
        &digest("address")?,
        &digest("info")?,
        &h::axiom_set(&[])?,
    )));
    let address = ax["address"].as_str().unwrap().to_owned();
    save_rows(
        &d.dir.join("missing-self.vlist"),
        &[
            serde_json::to_value(Record::header(Kind::List, Hex::empty(), root))?,
            json!({"k":"set","id":0,"axioms":[]}),
            ax,
        ],
    )?;
    d.command(
        "prove",
        "PhaseThird",
        "missing-self.work",
        256,
        &[
            "--initial",
            "missing-self.vlist",
            "-o",
            "missing-self.vlean",
        ],
        0,
    )?;
    open("missing-self.vlean", "topP")?;
    assert!(run(
        &[
            "verify",
            "agg.vclaim",
            "--allow-any-axioms",
            "--address",
            &top_p,
            "--initial",
            "missing-self.vlist"
        ],
        0
    )?
    .contains(&format!("Trusted axioms missing self: [{address}]")));
    let mut bad = ext.to_vec();
    bad[0]["before"] = json!(Hex::empty());
    save_rows(&d.dir.join("header.vlean"), &bad)?;
    let mut wrong_proof = ext.to_vec();
    *wrong_proof.last_mut().unwrap() = closed.last().unwrap().clone();
    save_rows(&d.dir.join("proof.vlean"), &wrong_proof)?;
    bad[0]["after"] = bad[0]["before"].clone();
    save_rows(&d.dir.join("layout.vlean"), &bad)?;
    let mut first = rows(&d.dir.join("base.vlean"))?;
    *first.last_mut().unwrap() = ext.last().unwrap().clone();
    save_rows(&d.dir.join("first-proof.vlean"), &first)?;
    first[0]["after"] = json!(Hex::empty());
    save_rows(&d.dir.join("first-layout.vlean"), &first)?;
    // Substitute the complete base layout and its valid after root under SECOND's proof.
    let mut swapped = rows(&d.dir.join("base.vlean"))?;
    swapped[0]["before"] = ext[0]["before"].clone();
    *swapped.last_mut().unwrap() = ext.last().unwrap().clone();
    save_rows(&d.dir.join("second-layout.vlean"), &swapped)?;
    for (a, b, reason) in [
        ("first-proof.vlean", "ext.vlean", "root mismatch"),
        ("first-layout.vlean", "ext.vlean", "layout root"),
        ("base.vlean", "second-layout.vlean", "after root mismatch"),
        (
            "base.vlean",
            "base.work/after.vlist",
            "expected publication",
        ),
        ("base.vlean", "base.vlean", "differs"),
        ("base.vlean", "third.vlean", "differs"),
        ("ext.vlean", "base.vlean", "differs"),
        ("base.vlean", "proof.vlean", "before root mismatch"),
        ("base.vlean", "layout.vlean", "layout root"),
        (
            "base.work/after.vlist",
            "ext.vlean",
            "expected publication, found list",
        ),
        (
            "base.vlean",
            "agg.vclaim",
            "expected publication, found claim",
        ),
    ] {
        assert!(run(&["aggregate", a, b, "-o", "failed.vlean"], 1)?.contains(reason));
        assert!(!d.dir.join("failed.vlean").exists());
    }
    assert!(run(
        &["aggregate", "base.vlean", "ext.vlean", "-o", "ext.vlean"],
        2
    )?
    .contains("is input"));
    Ok(())
}

#[test]
fn preflight() -> Result<()> {
    support::in_scratch(check_preflight)
}
fn check_preflight(dir: PathBuf) -> Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    fs::copy(
        root.join("tests/lean/PhaseBase.ndjson"),
        dir.join("in.ndjson"),
    )?;
    for (mib, reason) in [
        (
            "1024",
            "1700 MiB plus a planning reserve of 1,000,000 cells",
        ),
        ("18446744073709551615", "machine memory"),
    ] {
        assert!(
            invoke_output(&dir, &["plan", "in.ndjson", "--memory-mib", mib], 2)?
                .1
                .contains(reason)
        );
    }
    assert!(
        invoke_output(&dir, &["prove", "in.ndjson", "-o", "in.ndjson"], 2)?
            .1
            .contains("input")
    );
    assert!(
        invoke_output(&dir, &["prove", "in.ndjson", "-o", "absent/out.vlean"], 2)?
            .1
            .contains("absent")
    );
    fs::write(dir.join("broken.ndjson"), "broken")?;
    let (_, error) = invoke_output(&dir, &["plan", "broken.ndjson"], 1)?;
    assert_eq!(
        error.trim_end(),
        "read broken.ndjson: line 1: expected value (column 1)"
    );
    assert!(!dir.join("broken.ndjson.work").exists());
    fs::write(
        dir.join("config.json"),
        r#"{"solution_module":"Solution","challenge_module":"Challenge","permitted_axioms":[],"theorem_names":["A"]}"#,
    )?;
    for args in [
        vec!["hash", "A", "--export", "broken.ndjson"],
        vec![
            "comparator",
            "--config",
            "config.json",
            "--challenge-from-export",
            "broken.ndjson",
            "--claim",
            "in.ndjson",
        ],
    ] {
        assert_eq!(invoke_output(&dir, &args, 1)?.1, error);
    }
    fs::write(
        dir.join("cycle.ndjson"),
        r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":0,"str":"B"}}
{"in":3,"str":{"pre":0,"str":"C"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":2,"us":[]}}
{"ie":2,"const":{"name":1,"us":[]}}
{"thm":{"name":1,"type":1,"value":1,"levelParams":[]}}
{"thm":{"name":2,"type":2,"value":2,"levelParams":[]}}
{"thm":{"name":3,"type":2,"value":2,"levelParams":[]}}
"#,
    )?;
    let report = invoke(&dir, &["plan", "cycle.ndjson", "--json"], 0)?;
    let report: Value = serde_json::from_str(&report)?;
    assert_eq!(
        report["excluded"][0]["reason"],
        r#"cyclic declaration address at "B""#
    );
    assert_eq!(
        report["excluded"][2]["reason"],
        "unaddressable dependency A"
    );
    assert!(invoke(&dir, &["plan", "cycle.ndjson"], 0)?.contains("To prove: none"));
    let mut unsafe_export = fs::read_to_string(dir.join("in.ndjson"))?;
    unsafe_export.push_str(
        r#"{"in":3,"str":{"pre":0,"str":"u"}}
{"axiom":{"isUnsafe":true,"levelParams":[],"name":3,"type":0}}
"#,
    );
    fs::write(dir.join("unsafe.ndjson"), unsafe_export)?;
    let (report, _) = invoke_output(&dir, &["plan", "unsafe.ndjson"], 0)?;
    assert!(report.contains("u [u]: unsafe axiom"), "{report}");
    for args in [
        vec!["open", "in.ndjson", "baseP", "-o", "absent/out"],
        vec!["aggregate", "in.ndjson", "in.ndjson", "-o", "absent/out"],
    ] {
        assert!(invoke_output(&dir, &args, 2)?.1.contains("absent"));
    }
    fs::create_dir(dir.join("busy"))?;
    let lock = fs::File::create(dir.join("busy/run.lock"))?;
    lock.lock()?;
    assert!(invoke_output(
        &dir,
        &[
            "aggregate",
            "in.ndjson",
            "in.ndjson",
            "-o",
            "unused",
            "--work-dir",
            "busy"
        ],
        1
    )?
    .1
    .contains("already active"));
    Ok(())
}

#[test]
fn an_interrupted_run_keeps_the_publication_and_resumes() -> Result<()> {
    support::in_scratch(|dir| {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        fs::copy(input, dir.join("in.ndjson"))?;
        fs::write(dir.join("out.vlean"), "previous publication")?;
        let (term, int, kill) = (15, 2, 9);
        for (signal, job) in [(int, "plan"), (term, "kernel 0"), (kill, "kernel 0")] {
            let mut prove = Command::new(env!("CARGO_BIN_EXE_vlean"));
            prove
                .current_dir(&dir)
                .args(["prove", "in.ndjson", "-o", "out.vlean"]);
            let log = support::interrupt(&mut prove, signal, |line| {
                support::jobs(line) == [("Started", job)]
            })?;
            // Only the first run has to plan.
            assert_eq!(log.contains("Started plan\n"), signal != kill, "{log}");
            let work = dir.join("in.ndjson.work");
            fs::File::open(work.join("run.lock"))?.try_lock()?;
            assert_eq!(work.join("plan.sha256").exists(), job != "plan");
            for file in ["recovery.json", "after.vlist", "final.proof"] {
                assert!(!work.join(file).exists(), "unexpected {file}");
            }
            assert_eq!(fs::read(dir.join("out.vlean"))?, b"previous publication");
        }
        invoke(&dir, &["plan", "in.ndjson"], 0)?;
        Ok(())
    })
}

#[test]
fn damaged_job_files_require_refreshing_the_pinned_plan() -> Result<()> {
    support::in_scratch(|dir| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let d = Driver {
            binary: Path::new(env!("CARGO_BIN_EXE_vlean")),
            root: &root,
            dir: &dir,
        };
        let work = dir.join("repair-jobs");
        let (expected, _) = d.command("plan", "PhaseA", "repair-jobs", 65, &[], 0)?;
        let index = fs::read(work.join("plan.json"))?;
        let plan: Value = serde_json::from_slice(&index)?;
        let job = work
            .join("jobs")
            .join(plan["jobs"]["batches"][0].as_str().unwrap());
        let original = fs::read(&job)?;
        fs::write(&job, b"damaged")?;
        let (_, diagnostics) = d.command(
            "prove",
            "PhaseA",
            "repair-jobs",
            65,
            &["-o", "damaged.vlean"],
            1,
        )?;
        assert!(
            diagnostics.contains("cannot load pinned plan")
                && diagnostics.contains("Repeat plan or choose another --work-dir")
                && diagnostics.contains(job.file_name().unwrap().to_str().unwrap()),
            "{diagnostics}"
        );
        assert!(!dir.join("damaged.vlean").exists());

        let (replanned, _) = d.command("plan", "PhaseA", "repair-jobs", 65, &[], 0)?;
        assert_eq!(replanned, expected);
        assert_eq!(fs::read(work.join("plan.json"))?, index);
        assert_eq!(fs::read(job)?, original);
        Ok(())
    })
}

#[test]
fn plan_from_one_recording() -> Result<()> {
    support::in_scratch(|dir| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let input = root.join("tests/lean/PhaseA.ndjson");
        let raw = root.join("crates/vlean-dag/tests/data/PhaseA-3.vreg");
        let recording = dir.join("phase.vreg");
        let export = fs::read(&input)?;
        vlean_record::dag::write_standalone(&recording, &export, fs::File::open(&raw)?)?;
        let plan = invoke(&dir, &["plan", "phase.vreg", "--json"], 0)?;
        let paired = invoke(
            &dir,
            &[
                "plan",
                input.to_str().unwrap(),
                "--registry",
                raw.to_str().unwrap(),
                "--work-dir",
                "paired",
                "--json",
            ],
            0,
        )?;
        assert_eq!(plan, paired);
        for file in ["export.ndjson", "after.vlist"] {
            assert_eq!(
                fs::read(dir.join("phase.vreg.work").join(file))?,
                fs::read(dir.join("paired").join(file))?
            );
        }
        let (_, error) = invoke_output(&dir, &["plan", raw.to_str().unwrap()], 1)?;
        assert!(error.contains("needs its original export"), "{error}");
        let (_, error) = invoke_output(
            &dir,
            &["plan", "phase.vreg", "--registry", raw.to_str().unwrap()],
            1,
        )?;
        assert!(error.contains("already contains"), "{error}");
        invoke(&dir, &["prove", "phase.vreg", "-o", "phase.vreg"], 2)?;

        // A recording can have any name, even the one the planner would use
        // for its export snapshot. Never replace the recording with that snapshot.
        fs::create_dir(dir.join("collision"))?;
        for alias in ["collision/export.ndjson", "collision/planner-graph.vreg"] {
            fs::copy(&recording, dir.join(alias))?;
            let (_, error) = invoke_output(&dir, &["plan", alias, "--work-dir", "collision"], 1)?;
            assert!(error.contains("work artifact"), "{error}");
            assert_eq!(fs::read(dir.join(alias))?, fs::read(&recording)?);
        }

        // Keep the footer and embedded export unchanged. A cached plan must
        // still reject a damaged graph, before beginning any proof.
        let mut bytes = fs::read(&recording)?;
        let i = bytes.len() - 33;
        bytes[i] ^= 1;
        fs::write(&recording, bytes)?;
        for args in [
            &["plan", "phase.vreg"][..],
            &["prove", "phase.vreg", "-o", "bad.vlean"],
        ] {
            let (_, error) = invoke_output(&dir, args, 1)?;
            assert!(error.contains("checksum"), "{error}");
        }
        assert!(!dir.join("bad.vlean").exists());
        Ok(())
    })
}

#[test]
fn plan_pins_the_requested_registry() -> Result<()> {
    support::in_scratch(|dir| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let driver = Driver {
            binary: Path::new(env!("CARGO_BIN_EXE_vlean")),
            root: &root,
            dir: &dir,
        };
        let (recorder, _) =
            vlean_record::Recorder::load(fs::File::open(root.join("tests/lean/PhaseA.ndjson"))?)?;
        let path = dir.join("phase.vreg");
        recorder.export(&path, 2)?;
        let options = ["--registry", "phase.vreg"];
        let (first, _) = driver.command("plan", "PhaseA", "work", 65, &options, 0)?;
        let (second, _) = driver.command("plan", "PhaseA", "work", 65, &options, 0)?;
        assert_eq!(first, second);

        // Different trees can still publish the same declarations, including
        // addresses, information digests and complete axiom sets.
        driver.command("plan", "PhaseA", "plain", 65, &[], 0)?;
        assert_eq!(
            fs::read(dir.join("plain/planner-graph.vreg"))?,
            fs::read(&path)?
        );
        let entries = |work: &str| -> Result<_> {
            let plan = vlean_plan::pipeline::read_plan(&dir.join(work))?;
            let mut entries: Vec<_> = plan.manifest.batches.into_iter().flatten().collect();
            entries.sort_by(|a, b| a.name.cmp(&b.name));
            Ok(serde_json::to_value(entries)?)
        };
        assert_eq!(entries("work")?, entries("plain")?);

        // A cached plan still needs a valid graph, even if its footer is intact.
        let mut bytes = fs::read(&path)?;
        let i = bytes.len() - 33;
        bytes[i] ^= 1;
        fs::write(&path, bytes)?;
        let (_, err) = driver.command("plan", "PhaseA", "work", 65, &options, 1)?;
        assert!(err.contains("checksum"), "{err}");

        // A different valid graph at the same path cannot reuse a pinned layout.
        fs::remove_file(&path)?;
        recorder.export_partitioned(&path, 2, 3, u64::MAX)?;
        let (_, err) = driver.command(
            "prove",
            "PhaseA",
            "work",
            65,
            &["--registry", "phase.vreg", "-o", "result.vlean"],
            1,
        )?;
        assert!(
            err.contains("different") && err.contains("registry"),
            "{err}"
        );
        assert!(!dir.join("result.vlean").exists());
        Ok(())
    })
}

#[test]
fn partial_workflow_does_not_stamp_a_failed_plan() -> Result<()> {
    support::in_scratch(|dir| {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let work = dir.join("failed.work");
        let publication = dir.join("partial.vlean");
        // Planning cannot save its job files.
        fs::create_dir(&work)?;
        fs::write(work.join("jobs"), "")?;
        let out = Command::new("timeout")
            .current_dir(&dir)
            .arg("60")
            .arg(env!("CARGO_BIN_EXE_vlean"))
            .arg("prove")
            .arg(input)
            .args(["--partial", "--rows", "250000", "--memory-mib", "4096"])
            .arg("--work-dir")
            .arg(&work)
            .arg("-o")
            .arg(&publication)
            .output()?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{stderr}");
        assert_eq!(
            support::jobs(&stderr),
            [("Started", "plan"), ("Failed", "plan")],
            "{stderr}"
        );
        for file in ["plan.json", "plan.sha256", "after.vlist", "recovery.json"] {
            assert!(!work.join(file).exists(), "unexpected {file}");
        }
        assert!(!publication.exists());
        Ok(())
    })
}

#[test]
fn partial_workflow_does_not_isolate_after_an_operational_failure() -> Result<()> {
    use sha2::{Digest, Sha256};
    support::in_scratch(|dir| {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseBase.ndjson");
        let work = dir.join("work");
        fs::create_dir(&work)?;
        // The K proof of a fresh plan cannot be saved.
        fs::write(work.join("kernel"), "")?;
        fs::write(dir.join("out.vlean"), "previous publication")?;
        let (stdout, stderr) = invoke_output(
            &dir,
            &[
                "prove",
                input.to_str().unwrap(),
                "--partial",
                "--json",
                "--work-dir",
                "work",
                "-o",
                "out.vlean",
            ],
            1,
        )?;
        assert!(stdout.is_empty(), "{stdout}");
        assert_eq!(
            support::jobs(&stderr),
            [
                ("Started", "plan"),
                ("Finished", "plan"),
                ("Started", "kernel 0"),
                ("Failed", "kernel 0")
            ],
            "{stderr}"
        );
        assert!(!work.join("recovery.json").exists());
        let stamp: Value = serde_json::from_slice(&fs::read(work.join("plan.sha256"))?)?;
        let plan = Sha256::digest(fs::read(work.join("plan.json"))?);
        assert_eq!(stamp["plan"], format!("{plan:x}"));
        assert_eq!(stamp["recovery"], json!({"isolated": [], "failed": {}}));
        assert_eq!(fs::read(dir.join("out.vlean"))?, b"previous publication");
        Ok(())
    })
}
