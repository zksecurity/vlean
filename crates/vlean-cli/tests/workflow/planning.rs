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
            assert_eq!(
                timing["batches"].as_u64().unwrap() as usize,
                json["batches"].as_array().unwrap().len()
            );
            if code == 0 {
                assert!(
                    timing["estimated_singleton_rows_per_second"]
                        .as_f64()
                        .unwrap()
                        > 0.0
                );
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
    assert!(!resume.contains("\"created\":true"));
    assert_eq!(
        fs::read(dir.join("ext.vlean"))?,
        fs::read(dir.join("list.vlean"))?
    );
    // Omit one certificate in a copy. The other artifacts still verify at their original boundaries.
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
    assert!(trace.contains("\"created\":true") && cert.is_file());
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
    // 500 rows admit Nat (415 with its generated recursor check) but not OfNat (587).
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
    assert!(excl.iter().any(|u| u["unit"] == "OfNat"
        && u["reason"] == "certificate needs 587 rows within a 500-row budget"));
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
                .env("VLEAN_PLAN_WORKERS", "4")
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
fn reproducible_kernel_failure_and_interrupted_isolation() -> Result<()> {
    support::in_scratch(check_kernel_failure)
}

#[test]
fn queue_prefers_operational_failure_and_orders_witness_failures() -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    support::in_scratch(|dir| {
        let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let bin = env!("CARGO_BIN_EXE_vlean");
        let wrapper = dir.join("systemd-run");
        fs::write(
            &wrapper,
            r#"#!/bin/sh
for arg do stage=$last; last=$arg; done
case "$stage:$last" in
    kernel:0)
        i=0
        until [ -e "$HIGH_FINISHED" ] || [ "$i" -ge 120 ]; do
            i=$((i + 1))
            sleep .05
        done
        sleep .5
        echo "lower job failed" >&2
        exit "$LOWER_STATUS"
        ;;
    kernel:*)
        touch "$HIGH_FINISHED"
        echo "higher job failed" >&2
        exit 71
        ;;
esac
exec "$SYSTEMD_RUN" "$@"
"#,
        )?;
        fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
        let search = std::env::var_os("PATH").unwrap();
        let real = std::env::split_paths(&search)
            .map(|path| path.join("systemd-run"))
            .find(|path| path.is_file())
            .unwrap();
        let path = std::env::join_paths(
            std::iter::once(dir.clone()).chain(std::env::split_paths(&search)),
        )?;
        let invoke = |action: &str, work: &str, lower: &str| {
            let mut cmd = Command::new("timeout");
            cmd.current_dir(&dir)
                .args(["--kill-after=5s", "180", bin, action])
                .arg(&export)
                .args(["--rows", "65", "--memory-mib", "4096", "--work-dir", work])
                .env("SYSTEMD_RUN", &real)
                .env("PATH", &path)
                .env("HIGH_FINISHED", dir.join(format!("{work}.high")))
                .env("LOWER_STATUS", lower)
                .env("VLEAN_MACHINE_MEMORY_MIB", "8192")
                .env("VLEAN_JOBS", "2")
                .env("VLEAN_CPU_SLOTS", "4")
                .env("VLEAN_KERNEL_THREADS", "2")
                .env("RAYON_NUM_THREADS", "4");
            if action == "prove" {
                cmd.args(["--partial", "-o", "result.vlean"]);
            }
            cmd.output()
        };
        for (lower, work) in [("75", "operational.work"), ("71", "witness.work")] {
            let planned = invoke("plan", work, lower)?;
            ensure!(
                planned.status.success(),
                "{}",
                String::from_utf8_lossy(&planned.stderr)
            );
            let result = invoke("prove", work, lower)?;
            let stderr = String::from_utf8(result.stderr)?;
            assert_eq!(result.status.code(), Some(1), "{stderr}");
            let failures: Vec<Value> = stderr
                .lines()
                .filter_map(|line| serde_json::from_str::<Value>(line).ok())
                .filter(|event| event["event"] == "job_finish" && event["stage"] == "kernel")
                .collect();
            assert!(
                failures.len() >= 2 && failures[0]["index"].as_u64().unwrap() > 0,
                "{stderr}"
            );
            assert_eq!(failures.last().unwrap()["index"], 0, "{stderr}");
            let expected = if lower == "75" {
                "kernel worker 0 failed"
            } else {
                "K rejected the witness for batch 0"
            };
            assert!(
                stderr.contains(expected) && stderr.contains("lower job failed"),
                "{stderr}"
            );
            assert!(!dir.join(work).join("recovery.json").exists(), "{stderr}");
            assert!(!dir.join("result.vlean").exists());
        }
        Ok(())
    })
}

fn check_kernel_failure(dir: PathBuf) -> Result<()> {
    use std::os::unix::fs::PermissionsExt;
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()?;
    let wrapper = dir.join("systemd-run");
    // Inject worker exit statuses only. The scanner, planner, scoped certificate
    // workers, retry logic and dependency propagation run through the normal CLI.
    fs::write(
        &wrapper,
        r#"#!/bin/sh
for arg do
    stage=$last
    last=$arg
done
if [ "$stage" = kernel ]; then
    echo "$last" >> "$KERNEL_LOG"
    if [ -e "$SIGNAL" ]; then kill -TERM $$; fi
    if [ -e "$TRANSIENT" ] && [ "$(wc -l < "$KERNEL_LOG")" -gt 1 ]; then
        exec "$SYSTEMD_RUN" "$@"
    fi
    if [ -e "$CHANGED" ] && [ "$(wc -l < "$KERNEL_LOG")" -gt 1 ]; then
        echo "different witness diagnostic" >&2
        exit 71
    fi
    echo "witness failed" >&2
    if [ -e "$INTERRUPT" ] && [ "$(wc -l < "$KERNEL_LOG")" -eq 3 ]; then exit 75; fi
    exit 71
fi
if [ "$stage" = recover-plan ] && [ -e "$PLAN_INTERRUPT" ]; then exit 75; fi
exec "$SYSTEMD_RUN" "$@"
"#,
    )?;
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))?;
    let search = std::env::var_os("PATH").unwrap();
    let real = std::env::split_paths(&search)
        .map(|p| p.join("systemd-run"))
        .find(|p| p.is_file())
        .unwrap();
    let path =
        std::env::join_paths(std::iter::once(dir.clone()).chain(std::env::split_paths(&search)))?;
    let call = |action: &str, work: &str, log: &str| -> Result<std::process::Output> {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_vlean"));
        cmd.current_dir(&dir)
            .env("PATH", &path)
            .env("SYSTEMD_RUN", &real)
            .env("KERNEL_LOG", dir.join(log))
            .env("INTERRUPT", dir.join("interrupt"))
            .env("SIGNAL", dir.join("signal"))
            .env("PLAN_INTERRUPT", dir.join("interrupt-planner"))
            .env("TRANSIENT", dir.join("transient"))
            .env("CHANGED", dir.join("changed"))
            .arg(action)
            .arg(root.join("tests/lean/PhaseBase.ndjson"))
            .args(["--work-dir", work, "--json", "--memory-mib", "4096"]);
        if action == "prove" {
            if work != "strict" {
                cmd.arg("--partial");
            }
            cmd.args(["-o", "unexpected.vlean"]);
        }
        Ok(cmd.output()?)
    };
    ensure!(
        call("plan", "pinned", "pinned.log")?.status.success(),
        "pinned plan"
    );
    let pinned = call("prove", "pinned", "pinned.log")?;
    assert_eq!(pinned.status.code(), Some(1));
    assert!(pinned.stdout.is_empty());
    assert_eq!(
        fs::read_to_string(dir.join("pinned.log"))?.lines().count(),
        1
    );
    let strict = call("prove", "strict", "strict.log")?;
    let err = String::from_utf8(strict.stderr)?;
    assert_eq!(strict.status.code(), Some(1));
    assert!(
        err.contains("--partial") && err.contains("baseProof") && err.contains("witness failed")
    );
    assert_eq!(
        fs::read_to_string(dir.join("strict.log"))?.lines().count(),
        1
    );
    fs::write(dir.join("signal"), "")?;
    let signaled = call("prove", "signal.work", "signal.log")?;
    assert_eq!(signaled.status.code(), Some(1));
    assert!(String::from_utf8(signaled.stderr)?.contains("signal"));
    assert!(!dir.join("signal.work/recovery.json").exists());
    fs::rename(dir.join("signal"), dir.join("signal.done"))?;
    fs::write(dir.join("interrupt"), "")?;
    let interrupted = call("prove", "resume", "kernel.log")?;
    assert_eq!(interrupted.status.code(), Some(1));
    assert!(interrupted.stdout.is_empty());
    fs::rename(dir.join("interrupt"), dir.join("interrupted"))?;
    let resumed = call("prove", "resume", "kernel.log")?;
    assert_eq!(resumed.status.code(), Some(1));
    let report: Value = serde_json::from_slice(&resumed.stdout)?;
    assert_eq!(report["batches"], json!([]));
    let failures = report["excluded"].as_array().unwrap();
    assert!(failures
        .iter()
        .any(|x| x["unit"] == "baseP" && x["reason"].as_str().unwrap().contains("witness failed")));
    assert!(failures
        .iter()
        .any(|x| x["unit"] == "baseProof" && x["reason"] == "dependency: baseP"));
    let state: Value = serde_json::from_slice(&fs::read(dir.join("resume/plan.sha256"))?)?;
    assert_eq!(state["recovery"]["isolated"].as_array().unwrap().len(), 2);

    fs::write(dir.join("interrupt-planner"), "")?;
    let interrupted = call("prove", "resume-planner", "planner.log")?;
    assert_eq!(interrupted.status.code(), Some(1));
    assert!(interrupted.stdout.is_empty());
    assert!(dir.join("resume-planner/recovery.json").exists());
    fs::rename(
        dir.join("interrupt-planner"),
        dir.join("planner-interrupted"),
    )?;
    let resumed = call("prove", "resume-planner", "planner.log")?;
    assert_eq!(resumed.status.code(), Some(1));
    let first = String::from_utf8_lossy(&resumed.stderr)
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .find(|event| event["event"] == "job_start");
    assert_eq!(first.unwrap()["stage"], "recover-plan");
    assert_eq!(
        serde_json::from_slice::<Value>(&resumed.stdout)?["batches"],
        json!([])
    );
    assert!(!dir.join("unexpected.vlean").exists());
    fs::write(dir.join("changed"), "")?;
    let changed = call("prove", "changed.work", "changed.log")?;
    assert_eq!(changed.status.code(), Some(1));
    assert!(String::from_utf8(changed.stderr)?.contains("K failure did not reproduce"));
    assert!(!dir.join("changed.work/recovery.json").exists());
    fs::rename(dir.join("changed"), dir.join("changed.done"))?;

    fs::write(dir.join("transient"), "")?;
    let transient = call("prove", "transient.work", "transient.log")?;
    ensure!(
        transient.status.success(),
        "{}",
        String::from_utf8_lossy(&transient.stderr)
    );
    assert!(!dir.join("transient.work/recovery.json").exists());
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(
            fs::read(dir.join("transient.work").join(file))?,
            fs::read(dir.join("pinned").join(file))?
        );
    }
    Ok(())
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
    kill_worker(d.dir, &agg_args, b"aggregate")?;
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
fn preflight_and_worker_lifetime() -> Result<()> {
    support::in_scratch(check_worker_lifetime)
}
fn check_worker_lifetime(dir: PathBuf) -> Result<()> {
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
        invoke_output(&dir, &["worker", "in.ndjson", "work", "kernel", "0"], 2)?
            .1
            .contains("started by vlean")
    );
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
    kill_worker(&dir, &["prove", "in.ndjson", "-o", "out.vlean"], b"kernel")?;
    invoke(&dir, &["plan", "in.ndjson"], 0)?;
    Ok(())
}

fn kill_worker(dir: &Path, args: &[&str], stage: &[u8]) -> Result<()> {
    use std::{
        thread,
        time::{Duration, Instant},
    };
    let mut parent = Command::new(env!("CARGO_BIN_EXE_vlean"))
        .current_dir(dir)
        .args(args)
        .spawn()?;
    let deadline = Instant::now() + Duration::from_secs(120);
    let pid = loop {
        let mut worker = None;
        for task in fs::read_dir(format!("/proc/{}/task", parent.id()))? {
            let children = fs::read_to_string(task?.path().join("children")).unwrap_or_default();
            for pid in children.split_whitespace() {
                let args = fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
                if args.split(|&b| b == 0).any(|a| a == stage)
                    && fs::read_link(format!("/proc/{pid}/exe")).ok()
                        == fs::read_link(format!("/proc/{}/exe", parent.id())).ok()
                {
                    worker = Some(pid.to_owned());
                }
            }
        }
        if let Some(pid) = worker {
            break pid;
        }
        ensure!(
            parent.try_wait()?.is_none() && Instant::now() < deadline,
            "worker for {args:?} did not start"
        );
        thread::sleep(Duration::from_millis(30));
    };
    parent.kill()?;
    parent.wait()?;
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        let stat = fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
        if stat.is_empty() || stat.contains(") Z ") {
            break;
        }
        ensure!(
            Instant::now() < deadline,
            "worker {pid} survived its parent"
        );
        thread::sleep(Duration::from_millis(20));
    }
    Ok(())
}

#[test]
fn fresh_prove_replays_the_interrupted_stream() -> Result<()> {
    use sha2::{Digest, Sha256};
    use std::{
        process::Stdio,
        thread,
        time::{Duration, Instant},
    };

    support::in_scratch(|dir| {
        let shim = dir.join("certificate_io.so");
        let source =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../vlean-plan/tests/data/certificate_io.c");
        // Pause the real planner after publication of the batch events and
        // before publication of plan.json.
        let compiled = Command::new("cc")
            .args(["-shared", "-fPIC", "-o"])
            .arg(&shim)
            .arg(source)
            .arg("-ldl")
            .output()?;
        ensure!(
            compiled.status.success(),
            "build fault shim: {}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let binary = dir.join("vlean");
        fs::copy(env!("CARGO_BIN_EXE_vlean"), &binary)?;
        let prove = || {
            let mut cmd = Command::new(&binary);
            cmd.current_dir(&dir)
                .env("RAYON_NUM_THREADS", "4")
                .env("VLEAN_CPU_SLOTS", "4")
                .env("VLEAN_JOBS", "2")
                .env("VLEAN_MACHINE_MEMORY_MIB", "12288")
                .env_remove("VLEAN_PLAN_IN_ORDER")
                .arg("prove")
                .arg(&input)
                .args([
                    "--work-dir",
                    "work",
                    "--rows",
                    "380",
                    "--memory-mib",
                    "4096",
                    "-o",
                    "proof.vlean",
                    "--json",
                ]);
            cmd
        };
        let work = dir.join("work");
        let prefix_file = work.join("stream-replay/0/prefix");
        let ready = dir.join("publication-held");
        let diagnostics = dir.join("interrupted.stderr");
        let mut parent = prove()
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "publication-hold")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &dir)
            .stdout(Stdio::null())
            .stderr(fs::File::create(&diagnostics)?)
            .spawn()?;
        let interrupted = (|| {
            let deadline = Instant::now() + Duration::from_secs(120);
            while !ready.exists()
                || !fs::read_to_string(&prefix_file)
                    .is_ok_and(|s| s.ends_with('\n') && s.lines().count() > 1)
                || !fs::read_dir(work.join("kernel")).is_ok_and(|mut entries| {
                    entries.any(|entry| {
                        entry.is_ok_and(|entry| {
                            entry.path().extension().is_some_and(|ext| ext == "proof")
                        })
                    })
                })
            {
                ensure!(
                    parent.try_wait()?.is_none() && Instant::now() < deadline,
                    "no checkpoint and kernel before interruption: {}",
                    fs::read_to_string(&diagnostics)?
                );
                thread::sleep(Duration::from_millis(20));
            }
            ensure!(
                !work.join("plan.sha256").exists(),
                "plan was committed early"
            );
            let prefix = fs::read_to_string(&prefix_file)?;
            let saved = prefix
                .lines()
                .skip(1)
                .map(str::to_owned)
                .collect::<Vec<_>>();
            ensure!(
                Command::new("kill")
                    .args(["-TERM", &parent.id().to_string()])
                    .status()?
                    .success(),
                "signal first prove"
            );
            assert!(!parent.wait()?.success());
            Ok::<_, eyre::Report>(saved)
        })();
        if interrupted.is_err() {
            let _ = parent.kill();
            let _ = parent.wait();
        }
        let mut saved = interrupted?;
        assert!(saved.len() >= 3);
        // Keep only a prefix, as if the last descriptor had not yet
        // reached durable storage. The next planner must finish the rest.
        saved.pop();
        let header = fs::read_to_string(&prefix_file)?;
        fs::write(
            &prefix_file,
            format!("{}\n{}\n", header.lines().next().unwrap(), saved.join("\n")),
        )?;
        assert!(!work.join("plan.sha256").exists());
        assert!(!dir.join("proof.vlean").exists());
        // Prove can recover from job files alone and ignores a torn record.
        assert!(!work.join("plan.json").exists());
        use std::io::Write;
        fs::File::options()
            .append(true)
            .open(&prefix_file)?
            .write_all(b"partial descriptor ID")?;
        let resumed = prove().output()?;
        let stderr = String::from_utf8(resumed.stderr)?;
        ensure!(resumed.status.success(), "fresh prove failed: {stderr}");
        assert!(stderr.contains(&format!(
            "Replaying {} published batch descriptors",
            saved.len()
        )));
        assert!(!stderr.contains("Replanning without the saved streaming prefix"));
        let plan: Value = serde_json::from_slice(&fs::read(work.join("plan.json"))?)?;
        assert!(plan["jobs"]["batches"].as_array().unwrap().len() > saved.len());
        assert!(plan["jobs"]["batches"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| id.as_str().unwrap())
            .take(saved.len())
            .eq(saved.iter().map(String::as_str)));
        assert!(
            stderr
                .lines()
                .filter_map(|line| serde_json::from_str::<Value>(line).ok())
                .any(|event| {
                    event["event"] == "job"
                        && event["stage"] == "kernel"
                        && event["created"] == false
                }),
            "{stderr}"
        );
        assert!(dir.join("proof.vlean").is_file());

        // A self-consistent descriptor can still disagree with the planner.
        // Re-hash a modified descriptor and put it in a fresh replay candidate.
        let original = fs::read(work.join("jobs").join(&saved[0]))?;
        for generation in [2, 5] {
            let mut job: Value = serde_json::from_slice(&original)?;
            if generation == 2 {
                job["rows"] = json!(job["rows"].as_u64().unwrap() + 1);
            } else {
                // Unit 1 needs unit 0. Only the planner can detect that
                // this descriptor is impossible to re-admit.
                job["indices"] = json!([1]);
            }
            let data = serde_json::to_vec(&job)?;
            let id = format!("{:x}", Sha256::digest(&data));
            fs::write(work.join("jobs").join(&id), data)?;
            let candidate = work.join(format!("stream-replay/{generation}"));
            fs::create_dir(&candidate)?;
            fs::write(
                candidate.join("prefix"),
                format!("{}\n{id}\n", header.lines().next().unwrap()),
            )?;
            fs::remove_file(work.join("plan.sha256"))?;
            fs::remove_file(work.join("after.vlist"))?;
            let recovered = prove().output()?;
            let stderr = String::from_utf8(recovered.stderr)?;
            ensure!(
                recovered.status.success(),
                "fallback prove failed: {stderr}"
            );
            assert_eq!(
                stderr
                    .matches("Replanning without the saved streaming prefix")
                    .count(),
                1
            );
            let plan: Value = serde_json::from_slice(&fs::read(work.join("plan.json"))?)?;
            assert_ne!(plan["jobs"]["batches"][0], id);
        }
        Ok(())
    })
}

#[test]
fn interrupt_stops_the_named_scope_after_reaping() -> Result<()> {
    use std::{
        os::unix::fs::PermissionsExt,
        process::Stdio,
        thread,
        time::{Duration, Instant},
    };
    support::in_scratch(|dir| {
        let run = dir.join("systemd-run");
        let control = dir.join("systemctl");
        fs::write(
            &run,
            r#"#!/bin/sh
while [ "$1" != --unit ]; do [ "$#" -gt 1 ] || exit 99; shift; done
printf '%s %s\n' "$$" "$2" > "$SCOPE_LAUNCH"
exec sleep 30
"#,
        )?;
        fs::write(
            &control,
            r#"#!/bin/sh
read -r launcher unit < "$SCOPE_LAUNCH"
if kill -0 "$launcher" 2>/dev/null; then state=live; else state=reaped; fi
printf '%s\n' "$*" "$state" > "$SCOPE_STOP"
exit 5
"#,
        )?;
        for shim in [run, control] {
            fs::set_permissions(shim, fs::Permissions::from_mode(0o700))?;
        }
        let path = std::env::join_paths(
            std::iter::once(dir.clone()).chain(
                std::env::var_os("PATH")
                    .iter()
                    .flat_map(std::env::split_paths),
            ),
        )?;
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        for (command, signal) in [("prove", "TERM"), ("plan", "INT")] {
            let launch = dir.join(format!("{command}.launch"));
            let stop = dir.join(format!("{command}.stop"));
            let diagnostics = dir.join(format!("{command}.stderr"));
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_vlean"));
            cmd.current_dir(&dir)
                .arg(command)
                .arg(&input)
                .args(["--work-dir", command])
                .env("PATH", &path)
                .env("SCOPE_LAUNCH", &launch)
                .env("SCOPE_STOP", &stop)
                .env_remove("VLEAN_WORKER_SLICE")
                .stdout(Stdio::null())
                .stderr(fs::File::create(&diagnostics)?);
            if command == "prove" {
                cmd.args(["-o", "proof.vlean"]);
            }
            let mut parent = cmd.spawn()?;
            let check = (|| -> Result<()> {
                let deadline = Instant::now() + Duration::from_secs(10);
                while fs::read_to_string(&launch).map_or(true, |s| !s.ends_with('\n')) {
                    ensure!(
                        parent.try_wait()?.is_none() && Instant::now() < deadline,
                        "{command} did not launch its scope: {}",
                        fs::read_to_string(&diagnostics)?
                    );
                    thread::sleep(Duration::from_millis(10));
                }
                let launched = fs::read_to_string(&launch)?;
                let unit = launched.split_whitespace().nth(1).unwrap();
                ensure!(
                    Command::new("kill")
                        .args(["-s", signal, &parent.id().to_string()])
                        .status()?
                        .success(),
                    "signal vlean"
                );
                let deadline = Instant::now() + Duration::from_secs(10);
                let status = loop {
                    if let Some(status) = parent.try_wait()? {
                        break status;
                    }
                    ensure!(Instant::now() < deadline, "{command} did not shut down");
                    thread::sleep(Duration::from_millis(10));
                };
                assert_eq!(status.code(), Some(1));
                assert!(fs::read_to_string(diagnostics)?.contains("proof run interrupted"));
                assert_eq!(
                    fs::read_to_string(stop)?,
                    format!("stop --no-ask-password -- {unit}\nreaped\n")
                );
                fs::File::open(dir.join(command).join("run.lock"))?.try_lock()?;
                Ok(())
            })();
            if check.is_err() {
                let _ = parent.kill();
                let _ = parent.wait();
            }
            check?;
        }
        assert!(!dir.join("proof.vlean").exists());
        Ok(())
    })
}

#[test]
fn invalid_worker_counts_fail_before_creating_a_work_directory() -> Result<()> {
    support::in_scratch(|dir| {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let work = dir.join("work");
        let publication = dir.join("proof.vlean");
        for action in ["plan", "prove"] {
            for value in ["0", "many", "-2"] {
                let mut command = Command::new("timeout");
                command
                    .args(["--kill-after=5s", "180"])
                    .arg(env!("CARGO_BIN_EXE_vlean"))
                    .arg(action)
                    .arg(&input)
                    .arg("--work-dir")
                    .arg(&work)
                    .env("VLEAN_PLAN_WORKERS", value);
                if action == "prove" {
                    command.arg("-o").arg(&publication);
                }
                let output = command.output()?;
                assert_eq!(
                    output.status.code(),
                    Some(2),
                    "{action} with {value}: {output:?}"
                );
                assert!(output.stdout.is_empty());
                assert_eq!(
                    output.stderr,
                    b"error: VLEAN_PLAN_WORKERS must be a positive integer\n"
                );
                assert!(!work.exists());
                assert!(!publication.exists());
            }
        }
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
        assert!(diagnostics.contains("checksums differ"), "{diagnostics}");
        assert!(!dir.join("damaged.vlean").exists());

        let (replanned, _) = d.command("plan", "PhaseA", "repair-jobs", 65, &[], 0)?;
        assert_eq!(replanned, expected);
        assert_eq!(fs::read(work.join("plan.json"))?, index);
        assert_eq!(fs::read(job)?, original);
        Ok(())
    })
}

#[test]
fn parallel_plans_match_the_serial_plan() -> Result<()> {
    support::in_scratch(|dir| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let export = root.join("tests/lean/PhaseA.ndjson");
        for rows in ["65", "12"] {
            let mut baseline = None;
            for workers in [Some(1), Some(2), Some(4), Some(8), Some(16), None] {
                let label = workers.map_or_else(|| "default".into(), |n| n.to_string());
                let work = dir.join(format!("{rows}-{label}"));
                let mut command = Command::new("timeout");
                command
                    .args(["--kill-after=5s", "180"])
                    .arg(env!("CARGO_BIN_EXE_vlean"))
                    .arg("plan")
                    .arg(&export)
                    .arg("--work-dir")
                    .arg(&work)
                    .args(["--rows", rows, "--json"]);
                if let Some(workers) = workers {
                    command.env("VLEAN_PLAN_WORKERS", workers.to_string());
                } else {
                    command.env_remove("VLEAN_PLAN_WORKERS");
                }
                let output = command.output()?;
                let stderr = String::from_utf8_lossy(&output.stderr);
                ensure!(output.status.success(), "{rows}/{label}: {stderr}");
                let timing: Value = stderr
                    .lines()
                    .filter_map(|line| serde_json::from_str::<Value>(line).ok())
                    .find(|value| value["event"] == "plan_timing")
                    .ok_or_else(|| eyre::eyre!("missing scoped planner timing: {stderr}"))?;
                if workers != Some(1)
                    && std::thread::available_parallelism().is_ok_and(|n| n.get() > 1)
                {
                    assert!(
                        timing["planning"]["worker_count"].as_u64().unwrap() > 1,
                        "{stderr}"
                    );
                }
                if rows == "12" {
                    assert!(timing["planning"]["cuts"].as_u64().unwrap() > 0, "{stderr}");
                    let elapsed = |field: &Value| {
                        field["secs"].as_u64().unwrap() + field["nanos"].as_u64().unwrap()
                    };
                    assert!(
                        elapsed(&timing["planning"]["worker"]["cut"]) > 0,
                        "cut did not run in a recorder: {stderr}"
                    );
                    assert_eq!(
                        elapsed(&timing["planning"]["cut"]),
                        0,
                        "coordinator performed the cut: {stderr}"
                    );
                }
                let artifacts = [
                    fs::read(work.join("plan.json"))?,
                    fs::read(work.join("manifest.json"))?,
                    output.stdout,
                ];
                if let Some(expected) = &baseline {
                    ensure!(expected == &artifacts, "{rows}/{label} changed output");
                } else {
                    baseline = Some(artifacts);
                }
            }
        }
        Ok(())
    })
}

#[cfg(debug_assertions)]
#[test]
fn partial_workflow_does_not_stamp_recording_oom() -> Result<()> {
    support::in_scratch(|dir| {
        let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
        let work = dir.join("oom.work");
        let publication = dir.join("partial.vlean");
        // Fail the first recorder and its isolated retry before any batch is
        // offered to the proof scheduler.
        let out = Command::new("timeout")
            .current_dir(&dir)
            .arg("30")
            .arg(env!("CARGO_BIN_EXE_vlean"))
            .arg("prove")
            .arg(input)
            .args(["--partial", "--rows", "250000", "--memory-mib", "4096"])
            .arg("--work-dir")
            .arg(&work)
            .arg("-o")
            .arg(&publication)
            .env("VLEAN_RECORD_MEMORY_MIB", "128")
            .env("VLEAN_PLAN_WORKERS", "1")
            .env(
                "VLEAN_PLAN_TEST_WORKER_FAULT",
                "batch:0:kill,batch-retry:0:oom",
            )
            .output()?;
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{stderr}");
        assert!(stderr.contains("recording-memory:"), "{stderr}");
        assert!(!stderr.contains("\"stage\":\"kernel\""), "{stderr}");
        for file in ["plan.json", "plan.sha256", "after.vlist", "recovery.json"] {
            assert!(!work.join(file).exists(), "unexpected {file}");
        }
        assert!(!publication.exists());
        Ok(())
    })
}
