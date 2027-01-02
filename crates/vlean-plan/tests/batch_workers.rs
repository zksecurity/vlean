mod common;
#[path = "common/planner_fixture.rs"]
mod planner_fixture;

use eyre::{ensure, Result};
use std::{
    fs,
    io::{self, BufWriter, Write},
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = Path::new(env!("CARGO_TARGET_TMPDIR"));
        fs::create_dir_all(root)?;
        let path = root.join(format!(
            "vlean-batch-workers-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson")
}

fn planner(run: &Path) -> Command {
    planner_for(&fixture(), run)
}

fn planner_for(input: &Path, run: &Path) -> Command {
    let mut command = bare_planner(input, run);
    command
        .arg("--coverage")
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/phase-a.ndjson"));
    command
}

fn bare_planner(input: &Path, run: &Path) -> Command {
    let mut command = Command::new(std::env::current_exe().expect("planner test executable"));
    command.arg("plan-fixture").arg(input).arg(run);
    command
}

fn planner_output(command: &mut Command) -> Result<Output> {
    common::planner_output(command, Duration::from_secs(180))
}

fn plan(run: &Path, flags: &[&str]) -> Result<Output> {
    let output = planner_output(planner(run).args(flags))?;
    ensure!(
        output.status.success(),
        "{flags:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(output)
}

fn spooled_cut_archives_match_in_memory_plan() -> Result<()> {
    let dir = TempDir::new()?;
    let ordinary = dir.0.join("ordinary");
    let spooled = dir.0.join("spooled");
    let flags = ["--strict", "--rows", "12"];
    let baseline = plan(&ordinary, &flags)?;
    assert_eq!(timing(&baseline.stderr)?["worker"]["spooled_cuts"], 0);
    let output = planner_output(
        planner(&spooled)
            .args(flags)
            .env("VLEAN_PLAN_TEST_SPOOL_ROWS", "0"),
    )?;
    ensure!(
        output.status.success(),
        "spooled plan failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        timing(&output.stderr)?["worker"]["spooled_cuts"]
            .as_u64()
            .unwrap()
            > 0
    );
    for name in ["plan.json", "manifest.json"] {
        assert_eq!(
            fs::read(ordinary.join(name))?,
            fs::read(spooled.join(name))?
        );
    }
    let index: serde_json::Value =
        serde_json::from_reader(fs::File::open(spooled.join("plan.json"))?)?;
    let pieces: Vec<_> = index["batches"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|b| b["piece"]["source"].as_str())
        .collect();
    assert!(!pieces.is_empty());
    for piece in pieces {
        let path = Path::new("jobs").join(piece);
        assert_eq!(
            fs::read(ordinary.join(&path))?,
            fs::read(spooled.join(&path))?
        );
    }
    Ok(())
}

fn probe_escalation_preserves_plan_bytes() -> Result<()> {
    let tmp = TempDir::new()?;
    let baseline = tmp.0.join("baseline");
    let retry = tmp.0.join("retry");
    let flags = ["--strict", "--rows", "12"];
    let direct = plan(&baseline, &flags)?;
    assert_eq!(timing(&direct.stderr)?["rerecordings"], 0);
    let output = planner_output(
        planner(&retry)
            .args(flags)
            .env("VLEAN_PLAN_TEST_PROBE_ROWS", "1"),
    )?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(output.status.success(), "{stderr}");
    let events = stderr.matches("\"event\":\"plan_extension\"").count();
    assert!(events > 0);
    assert_eq!(timing(&output.stderr)?["rerecordings"], events);
    assert_same_plan(&retry, &baseline)
}

fn explicit_record_limit_still_allows_packing() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("packed");
    let output = plan(
        &run,
        &["--strict", "--rows", "4096", "--record-rows", "4096"],
    )?;
    let stats = timing(&output.stderr)?;
    assert!(stats["refills"].as_u64().unwrap() > 0, "{stats}");
    assert!(vlean_plan::pipeline::read_plan(&run)?
        .inventory
        .excluded
        .is_empty());
    Ok(())
}

fn assert_same_plan(run: &Path, expected: &Path) -> Result<()> {
    for file in ["plan.json", "manifest.json"] {
        ensure!(
            fs::read(run.join(file))? == fs::read(expected.join(file))?,
            "{file} differs"
        );
    }
    Ok(())
}

fn timing(stderr: &[u8]) -> Result<serde_json::Value> {
    let stderr = std::str::from_utf8(stderr)?;
    let line = stderr
        .lines()
        .find(|line| line.starts_with("{\"event\":\"plan_timing\""))
        .ok_or_else(|| eyre::eyre!("missing planner timing in {stderr}"))?;
    Ok(serde_json::from_str::<serde_json::Value>(line)?["planning"].clone())
}

fn plans_are_reproducible() -> Result<()> {
    let tmp = TempDir::new()?;
    let base = tmp.0.join("base");
    plan(&base, &["--strict", "--first", "2", "--rows", "65"])?;
    let base = base.join("manifest.json");
    let base = base.to_str().unwrap();
    // The census entry fits, but the recording of idProof exceeds its limit.
    let optimistic = tmp.0.join("optimistic.ndjson");
    fs::write(
        &optimistic,
        concat!(
            r#"{"name":"idProof","members":["idProof"],"class":"ok","rule_rows":1,"store_rows":{"expressions":1}}"#,
            "\n"
        ),
    )?;
    let optimistic = optimistic.to_str().unwrap();
    // The flags of each case, its exclusions and whether it has cuts.
    type Case<'a> = (&'a str, &'a [&'a str], &'a [(&'a str, &'a str)], bool);
    let cases: &[Case] = &[
        ("default", &["--strict"], &[], false),
        ("packed", &["--strict", "--rows", "65"], &[], false),
        ("cuts", &["--strict", "--rows", "12"], &[], true),
        (
            "named",
            &["--strict", "--name", "idProof", "--name", "letId"],
            &[("baseP", "outside selection")],
            false,
        ),
        (
            "assume",
            &["--assume", "--failed-unit", "baseProof", "--rows", "65"],
            &[("baseProof", "failed proving job")],
            false,
        ),
        (
            "prune",
            &["--strict", "--rows", "12", "--prune-rows", "64"],
            &[],
            true,
        ),
        (
            "record-limit",
            &[
                "--strict",
                "--rows",
                "12",
                "--record-rows",
                "5",
                "--name",
                "baseP",
                "--name",
                "idProof",
                "--coverage",
                optimistic,
            ],
            &[(
                "idProof",
                "certificate: whole derivation of idProof exceeded the --record-rows limit of 5 live rule rows",
            )],
            false,
        ),
        (
            "failed",
            &["--strict", "--failed-unit", "baseProof"],
            &[("baseProof", "failed proving job")],
            false,
        ),
        (
            "missing",
            &[
                "--strict", "--name", "useAxiom", "--name", "idProof", "--name", "letId",
            ],
            &[("useAxiom", "dependency: baseP")],
            false,
        ),
        (
            "base",
            &["--strict", "--base", base, "--rows", "65"],
            &[],
            false,
        ),
    ];
    for &(name, flags, excluded, cuts) in cases {
        let mut baseline = None;
        for threads in ["1", "4"] {
            let run = tmp.0.join(format!("{name}-{threads}"));
            let output = planner_output(
                planner(&run)
                    .args(flags)
                    .arg("--report")
                    .arg(run.join("report.json"))
                    .env("RAYON_NUM_THREADS", threads),
            )?;
            let artifacts = plan_artifacts(&run, output)?;
            let plan = vlean_plan::pipeline::read_plan(&run)?;
            assert_eq!(!plan.pieces.is_empty(), cuts, "{name}");
            for &(unit, reason) in excluded {
                assert!(
                    plan.inventory
                        .excluded
                        .iter()
                        .any(|e| e.unit == unit && e.reason == reason),
                    "{name}: {:?}",
                    plan.inventory.excluded
                );
            }
            let certificates = certificate_bytes(&run, &plan)?;
            let expected =
                baseline.get_or_insert_with(|| (artifacts.clone(), certificates.clone()));
            // Name the changed file rather than print its bytes.
            for ((actual, expected), file) in artifacts.iter().zip(&expected.0).zip([
                "plan.json",
                "manifest.json",
                "stdout",
                "report.json",
            ]) {
                ensure!(actual == expected, "{name} changed {file}");
            }
            ensure!(certificates == expected.1, "{name} changed a certificate");
        }
    }
    Ok(())
}

fn refills_are_reused_on_resume() -> Result<()> {
    let tmp = TempDir::new()?;
    let input = tmp.0.join("refill.ndjson");
    let coverage = tmp.0.join("refill-coverage.ndjson");
    let depth = 200;
    deep_fixture(&input, &coverage, depth)?;
    {
        let mut export = BufWriter::new(fs::OpenOptions::new().append(true).open(&input)?);
        let mut census = fs::OpenOptions::new().append(true).open(&coverage)?;
        let mut value = 24 + depth;
        // Each candidate is large in the expression estimate but leaves
        // sufficient actual rows for a pair to refill under the row cap.
        for id in 17..27 {
            let name = format!("deep{id}");
            let previous = id - 1;
            writeln!(export, r#"{{"in":{id},"str":{{"pre":0,"str":"{name}"}}}}"#)?;
            value += 1;
            writeln!(
                export,
                r#"{{"const":{{"name":{previous},"us":[]}},"ie":{value}}}"#
            )?;
            for next in (value + 1)..=(value + depth) {
                writeln!(export, r#"{{"app":{{"arg":{value},"fn":24}},"ie":{next}}}"#)?;
                value = next;
            }
            writeln!(
                export,
                r#"{{"thm":{{"all":[{id}],"levelParams":[],"name":{id},"type":1,"value":{value}}}}}"#
            )?;
            writeln!(
                census,
                r#"{{"name":"{name}","members":["{name}"],"class":"ok","rule_rows":10,"store_rows":{{"expressions":10}}}}"#
            )?;
        }
        export.flush()?;
    }
    let run = tmp.0.join("refill");
    fs::create_dir(&run)?;
    fs::write(
        run.join("binding.json"),
        br#"{"fixture":"same export and flags"}"#,
    )?;
    let plan = || -> Result<(serde_json::Value, Vec<u8>, Vec<Vec<u8>>)> {
        let output = planner_output(
            planner_for(&input, &run)
                .args(["--strict", "--rows", "4096", "--coverage"])
                .arg(&coverage),
        )?;
        ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        Ok((
            timing(&output.stderr)?,
            fs::read(run.join("plan.json"))?,
            certificate_bytes(&run, &plan)?,
        ))
    };
    let (profile, bytes, certificates) = plan()?;
    assert!(profile["refills"].as_u64().unwrap() >= 3, "{profile}");
    // The recosted union and its retired children must all hit the
    // checkpoint or an accepted refill will be recorded again.
    let (profile, resumed, kept) = plan()?;
    assert_eq!(profile["attempts"], 0, "{profile}");
    assert!(profile["cache_hits"].as_u64().unwrap() > 0, "{profile}");
    assert!(resumed == bytes && kept == certificates);
    Ok(())
}

fn certificate_bytes(run: &Path, plan: &vlean_plan::Plan) -> Result<Vec<Vec<u8>>> {
    let certificates = common::ordinary_certificates(run, plan)?;
    let mut expected = std::collections::BTreeSet::new();
    for (_, path) in &certificates {
        expected.insert(path.clone());
        expected.insert(path.with_extension("check"));
    }
    let saved: serde_json::Value = serde_json::from_reader(fs::File::open(run.join("plan.json"))?)?;
    for &i in plan.pieces.keys() {
        let key = saved["batches"][i]["piece"]["source"].as_str().unwrap();
        expected.insert(run.join("certificates").join(format!("{key}.bin")));
    }
    let files = fs::read_dir(run.join("certificates"))?
        .map(|entry| entry.map(|entry| entry.path()))
        .filter(|entry| entry.as_ref().is_ok_and(|path| path.is_file()))
        .collect::<io::Result<std::collections::BTreeSet<_>>>()?;
    assert_eq!(files, expected);
    certificates
        .into_iter()
        .map(|(_, path)| Ok(fs::read(path)?))
        .collect()
}

fn artifact_worker(
    input: &Path,
    run: &Path,
    stage: &str,
    index: usize,
) -> Result<serde_json::Value> {
    let plan: serde_json::Value = serde_json::from_reader(fs::File::open(run.join("plan.json"))?)?;
    let id = plan["jobs"]["batches"][index].as_str().unwrap();
    let output = planner_output(
        Command::new("systemd-run")
            .args([
                "--scope",
                "-q",
                "-p",
                "MemoryMax=10G",
                "-p",
                "MemorySwapMax=0",
            ])
            .arg(std::env::current_exe()?)
            .arg("artifact-worker")
            .arg(input)
            .arg(run)
            .arg(stage)
            .arg(index.to_string())
            .arg(id),
    )?;
    ensure!(
        output.status.success(),
        "{stage} {index}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(serde_json::from_slice(&output.stdout)?)
}

fn check_fresh_certificate(
    input: &Path,
    run: &Path,
    index: usize,
    path: &Path,
    bytes: &[u8],
) -> Result<()> {
    fs::remove_file(path)?;
    assert_eq!(
        artifact_worker(input, run, "certificate", index)?["created"],
        true
    );
    ensure!(
        fs::read(path)? == bytes,
        "recording changed certificate {index}"
    );
    Ok(())
}

fn retained_certificates_match_fresh_recordings_with_base_and_pieces() -> Result<()> {
    let tmp = TempDir::new()?;
    let base_run = tmp.0.join("base");
    plan(&base_run, &["--strict", "--first", "2", "--rows", "65"])?;
    let base = base_run.join("manifest.json");
    let run = tmp.0.join("extension");
    let output = plan(
        &run,
        &["--strict", "--base", base.to_str().unwrap(), "--rows", "12"],
    )?;
    let plan: vlean_plan::Plan = vlean_plan::pipeline::read_plan(&run)?;
    let base: vlean_plan::Manifest = serde_json::from_slice(&fs::read(base)?)?;
    assert_eq!(plan.manifest.before_root, base.after_root);
    assert!(!plan.pieces.is_empty());
    let ordinary = common::ordinary_certificates(&run, &plan)?;
    assert!(!ordinary.is_empty());
    let encoded = certificate_bytes(&run, &plan)?;
    let times = timing(&output.stderr)?;
    assert_eq!(times["certificates"]["kept"], ordinary.len());
    assert_eq!(times["certificates"]["missing"], 0);
    assert_eq!(
        times["certificates"]["bytes"],
        encoded.iter().map(Vec::len).sum::<usize>()
    );
    for ((index, path), bytes) in ordinary.iter().zip(&encoded) {
        assert_eq!(
            artifact_worker(&fixture(), &run, "certificate", *index)?["created"],
            false
        );
        fs::remove_file(path.with_extension("check"))?;
        assert_eq!(
            artifact_worker(&fixture(), &run, "certificate", *index)?["created"],
            true
        );
        let check = path.with_extension("check");
        let mut hint: serde_json::Value = serde_json::from_reader(fs::File::open(&check)?)?;
        hint["rows"] = serde_json::json!(plan.budget.rows + 1);
        serde_json::to_writer(fs::File::create(check)?, &hint)?;
        assert_eq!(
            artifact_worker(&fixture(), &run, "certificate", *index)?["created"],
            true
        );
        assert_eq!(fs::read(path)?, *bytes);
        check_fresh_certificate(&fixture(), &run, *index, path, bytes)?;
    }

    let saved: serde_json::Value = serde_json::from_reader(fs::File::open(run.join("plan.json"))?)?;
    for &i in plan.pieces.keys() {
        let key = saved["batches"][i]["piece"]["source"].as_str().unwrap();
        let path = run.join("certificates").join(format!("{key}.bin"));
        let bytes = fs::read(&path)?;
        assert_eq!(
            artifact_worker(&fixture(), &run, "certificate", i)?["created"],
            false
        );
        check_fresh_certificate(&fixture(), &run, i, &path, &bytes)?;
    }
    Ok(())
}

fn deep_fixture(input: &Path, coverage: &Path, depth: usize) -> Result<()> {
    fs::copy(fixture(), input)?;
    let mut export = BufWriter::new(fs::OpenOptions::new().append(true).open(input)?);
    // Append deep : baseP := idProof baseP (... baseProof) using the
    // existing PhaseA name and expression IDs.
    writeln!(export, r#"{{"in":16,"str":{{"pre":0,"str":"deep"}}}}"#)?;
    writeln!(export, r#"{{"const":{{"name":10,"us":[]}},"ie":23}}"#)?;
    writeln!(export, r#"{{"app":{{"arg":1,"fn":23}},"ie":24}}"#)?;
    let mut value = 19;
    for id in 25..25 + depth {
        writeln!(export, r#"{{"app":{{"arg":{value},"fn":24}},"ie":{id}}}"#)?;
        value = id;
    }
    writeln!(
        export,
        r#"{{"thm":{{"all":[16],"levelParams":[],"name":16,"type":1,"value":{value}}}}}"#
    )?;
    export.flush()?;
    fs::write(
        coverage,
        concat!(
            r#"{"name":"deep","members":["deep"],"class":"ok","rule_rows":10,"store_rows":{"expressions":10}}"#,
            "\n"
        ),
    )?;
    Ok(())
}

fn excluded_deep_unit_is_never_recorded() -> Result<()> {
    let tmp = TempDir::new()?;
    let input = tmp.0.join("deep.ndjson");
    let coverage = tmp.0.join("coverage.ndjson");
    // Recording this unit overflows the planner stack.
    deep_fixture(&input, &coverage, 300_000)?;
    for (flag, value, reason) in [
        ("--failed-unit", "idProof", "dependency: idProof"),
        ("--first", "9", "outside selection"),
    ] {
        let run = tmp.0.join(value);
        let output = planner_output(
            planner_for(&input, &run)
                .args(["--strict", flag, value, "--coverage"])
                .arg(&coverage),
        )?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{flag}: {stderr}");
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        assert!(
            plan.excluded
                .iter()
                .any(|entry| entry.name == "deep" && entry.reason == reason),
            "{flag}"
        );
    }
    Ok(())
}

fn failed_certificate_cache_keeps_the_published_plan() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("blocked");
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, &flags)?;
    fs::create_dir(&run)?;
    fs::write(run.join("certificates"), b"blocks certificate storage")?;
    let output = plan(&run, &flags)?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    assert_eq!(
        stderr
            .matches("stopped saving planned certificates:")
            .count(),
        1
    );
    assert_eq!(
        stderr
            .matches("cannot prune unreferenced certificates:")
            .count(),
        1
    );
    assert!(timing(&output.stderr)?["certificates"].is_null());
    assert_eq!(output.stdout, baseline.stdout);
    assert_same_plan(&run, &serial)
}

fn certificate_io_fixture(tmp: &Path) -> Result<Option<PathBuf>> {
    let shim = tmp.join("certificate_io.so");
    let compiler = Command::new("cc")
        .args(["-shared", "-fPIC", "-o"])
        .arg(&shim)
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/certificate_io.c"))
        .arg("-ldl")
        .output();
    let compiler = match compiler {
        Ok(output) => output,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            eprintln!("skipping certificate I/O fault fixture: cc is unavailable");
            return Ok(None);
        }
        Err(error) => return Err(error.into()),
    };
    ensure!(
        compiler.status.success(),
        "certificate I/O fixture: {}",
        String::from_utf8_lossy(&compiler.stderr)
    );
    Ok(Some(shim))
}

fn a_cache_write_failure_keeps_the_plan() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let run = tmp.0.join("failed-cache");
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, &flags)?;
    let output = planner_output(
        planner(&run)
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "space")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .args(flags),
    )?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(output.status.success(), "{stderr}");
    assert_eq!(
        stderr
            .matches("stopped saving planned certificates:")
            .count(),
        1
    );
    assert!(
        timing(&output.stderr)?["certificates"]["missing"]
            .as_u64()
            .unwrap()
            > 0
    );
    assert_eq!(output.stdout, baseline.stdout);
    assert_same_plan(&run, &serial)
}

fn publication_storage_failure_preserves_certificates_for_plan_on_disk() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let run = tmp.0.join("run");
    let reference = tmp.0.join("reference");
    let markers = tmp.0.join("markers");
    fs::create_dir(&markers)?;
    let proposed = ["--strict", "--rows", "128"];
    plan(&reference, &proposed)?;
    plan(&run, &["--strict", "--rows", "65"])?;
    let plan_bytes = fs::read(run.join("plan.json"))?;
    let manifest_bytes = fs::read(run.join("manifest.json"))?;
    let previous = vlean_plan::pipeline::read_plan(&run)?;
    let certificates = common::ordinary_certificates(&run, &previous)?
        .into_iter()
        .map(|(_, path)| {
            let bytes = fs::read(&path)?;
            Ok((path, bytes))
        })
        .collect::<Result<Vec<_>>>()?;
    assert_ne!(plan_bytes, fs::read(reference.join("plan.json"))?);
    let publish = |fault: &str| {
        planner_output(
            planner(&run)
                .args(proposed)
                .env("LD_PRELOAD", &shim)
                .env("VLEAN_CERTIFICATE_IO_FAULT", fault)
                .env("VLEAN_CERTIFICATE_IO_MARKERS", &markers),
        )
    };

    let failed = publish("publication")?;
    assert!(!failed.status.success());
    let stderr = std::str::from_utf8(&failed.stderr)?;
    assert!(
        stderr.contains("plan publication ran out of storage"),
        "{stderr}"
    );
    assert!(
        !stderr.contains("stopped saving planned certificates:"),
        "{stderr}"
    );
    assert_eq!(fs::read(run.join("plan.json"))?, plan_bytes);
    assert_eq!(fs::read(run.join("manifest.json"))?, manifest_bytes);
    for (path, expected) in &certificates {
        assert_eq!(
            &fs::read(path)?,
            expected,
            "previous plan certificate {path:?}"
        );
    }

    fs::remove_file(markers.join("publication-failed"))?;
    let retried = publish("publication-once")?;
    let stderr = std::str::from_utf8(&retried.stderr)?;
    ensure!(retried.status.success(), "{stderr}");
    assert!(
        stderr.contains("plan publication ran out of storage"),
        "{stderr}"
    );
    assert!(
        !stderr.contains("stopped saving planned certificates:"),
        "{stderr}"
    );
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(run.join(file))?, fs::read(reference.join(file))?);
    }
    assert_eq!(timing(&retried.stderr)?["certificates"]["missing"], 0);
    plan(&run, &["--strict", "--rows", "65"])?;
    fs::remove_file(markers.join("publication-failed"))?;
    let failed_manifest = publish("publication-manifest")?;
    assert!(!failed_manifest.status.success());
    let stderr = std::str::from_utf8(&failed_manifest.stderr)?;
    assert!(
        stderr.contains("plan publication ran out of storage"),
        "{stderr}"
    );
    assert!(
        stderr.contains("retry plan publication after storage exhaustion"),
        "{stderr}"
    );
    let bytes = fs::read(run.join("plan.json"))?;
    assert_eq!(bytes, fs::read(reference.join("plan.json"))?);
    assert_eq!(fs::read(run.join("manifest.json"))?, manifest_bytes);
    let plan = vlean_plan::pipeline::read_plan(&run)?;
    assert!(certificate_bytes(&run, &plan)? == certificate_bytes(&reference, &plan)?);
    Ok(())
}

fn cut_witnesses_survive_a_plan_publication_retry() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let run = tmp.0.join("run");
    plan(&run, &["--strict", "--rows", "65"])?;
    let markers = tmp.0.join("markers");
    fs::create_dir(&markers)?;
    let output = planner_output(
        planner(&run)
            .args(["--strict", "--rows", "12"])
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "publication-once")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &markers),
    )?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(
        output.status.success() && stderr.contains("plan publication ran out of storage"),
        "{stderr}"
    );
    let plan = vlean_plan::pipeline::read_plan(&run)?;
    ensure!(
        !plan.pieces.is_empty(),
        "expected cut witnesses in the replacement plan"
    );
    let saved: serde_json::Value = serde_json::from_reader(fs::File::open(run.join("plan.json"))?)?;
    for (i, piece) in plan.pieces {
        let hash = saved["batches"][i]["piece"]["source"].as_str().unwrap();
        let mut witness = Vec::new();
        piece
            .certificate
            .unwrap()
            .write(&mut witness, vlean_cert::Format::Bincode)?;
        assert_eq!(
            fs::read(run.join("certificates").join(format!("{hash}.bin")))?,
            witness
        );
    }
    Ok(())
}

fn planner_leaves_a_symlinked_certificate_cache_untouched() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("run");
    let linked = tmp.0.join("linked");
    fs::create_dir(&run)?;
    fs::create_dir(&linked)?;
    let staged = linked.join("packing/0/0");
    fs::create_dir_all(&staged)?;
    fs::write(staged.join("retained"), b"leave alone")?;
    std::os::unix::fs::symlink(&linked, run.join("certificates"))?;

    let output = plan(&run, &["--strict", "--rows", "65"])?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    assert!(stderr.contains("is a symbolic link"));
    assert_eq!(fs::read(staged.join("retained"))?, b"leave alone");
    assert_eq!(fs::read_dir(linked)?.count(), 1);
    assert!(timing(&output.stderr)?["certificates"].is_null());
    Ok(())
}

fn plan_artifacts(run: &Path, output: Output) -> Result<[Vec<u8>; 4]> {
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok([
        fs::read(run.join("plan.json"))?,
        fs::read(run.join("manifest.json"))?,
        output.stdout,
        fs::read(run.join("report.json"))?,
    ])
}

fn a_large_cut_is_reproducible() -> Result<()> {
    let tmp = TempDir::new()?;
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut baseline = None;
    for threads in ["1", "4"] {
        let run = tmp.0.join(threads);
        let output = planner_output(
            bare_planner(
                &crate_dir.join("../../tests/lean/NatArithmetic.ndjson"),
                &run,
            )
            .args(["--strict", "--rows", "2000", "--first", "90", "--coverage"])
            .arg(crate_dir.join("tests/data/nat-arithmetic-cut.ndjson"))
            .arg("--report")
            .arg(run.join("report.json"))
            .env("RAYON_NUM_THREADS", threads),
        )?;
        let artifacts = plan_artifacts(&run, output)?;
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        assert!(!plan.pieces.is_empty());
        let result = (artifacts, certificate_bytes(&run, &plan)?);
        assert!(baseline.get_or_insert_with(|| result.clone()) == &result);
    }
    Ok(())
}

fn excluded_units_do_not_require_cuts() -> Result<()> {
    let tmp = TempDir::new()?;
    let flags = ["--strict", "--rows", "12", "--failed-unit", "baseP"];
    let output = plan(&tmp.0.join("run"), &flags)?;
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert!(report["excluded"].as_array().unwrap().iter().any(|entry| {
        entry["unit"] == "throughDelta" && entry["reason"] == "dependency: baseP"
    }));
    Ok(())
}

fn stack_limit_and_environment_leave_planning_outcomes_unchanged() -> Result<()> {
    use std::os::unix::{ffi::OsStringExt, process::ExitStatusExt};

    let tmp = TempDir::new()?;
    let flags = ["--strict", "--rows", "65"];
    let serial = tmp.0.join("ordinary");
    let shallow = tmp.0.join("shallow");
    let baseline = plan(&serial, &flags)?;
    let mut command = planner(&shallow);
    command
        .args(flags)
        .env("PLANNER_PADDING", "x".repeat(100_000));
    unsafe {
        command.pre_exec(|| {
            let limit = libc::rlimit {
                rlim_cur: 8 << 20,
                rlim_max: 8 << 20,
            };
            if libc::setrlimit(libc::RLIMIT_STACK, &limit) == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        });
    }
    let output = planner_output(&mut command)?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.stdout, baseline.stdout);

    let input = tmp.0.join("deep.ndjson");
    let coverage = tmp.0.join("coverage.ndjson");
    deep_fixture(&input, &coverage, 300_000)?;
    {
        let run = tmp.0.join("deep");
        let mut command = planner_for(&input, &run);
        command
            .args(["--assume", "--coverage"])
            .arg(&coverage)
            .env("PLANNER_PADDING", "x".repeat(100_000));
        unsafe {
            command.pre_exec(|| {
                let mut stack: libc::rlimit = std::mem::zeroed();
                if libc::getrlimit(libc::RLIMIT_STACK, &mut stack) != 0 {
                    return Err(io::Error::last_os_error());
                }
                stack.rlim_cur = stack.rlim_max;
                let limits = [
                    (libc::RLIMIT_STACK, stack),
                    (
                        libc::RLIMIT_CORE,
                        libc::rlimit {
                            rlim_cur: 0,
                            rlim_max: 0,
                        },
                    ),
                ];
                for (key, limit) in limits {
                    if libc::setrlimit(key, &limit) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                }
                Ok(())
            });
        }
        let output = planner_output(&mut command)?;
        assert!(
            output.status.signal() == Some(libc::SIGABRT) || output.status.code() == Some(1),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!run.join("plan.json").exists());
    }
    let run = tmp.0.join("invalid");
    let invalid = std::ffi::OsString::from_vec(vec![0xff]);
    let output = planner_output(planner_for(Path::new(&invalid), &run).args(flags))?;
    assert_eq!(output.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&output.stderr).contains("os error 2"));
    assert!(!run.join("plan.json").exists());
    Ok(())
}

fn check_dependencies(plan: &vlean_plan::Plan, base: Option<&vlean_plan::Manifest>) -> Result<()> {
    let mut available = std::collections::HashSet::new();
    let batches = base.into_iter().chain([&plan.manifest]);
    let mut batches = batches.flat_map(|manifest| &manifest.batches);
    for entry in batches
        .by_ref()
        .take(base.map_or(0, |b| b.batches.len()))
        .flatten()
    {
        available.insert(entry.core()?);
    }
    // Pieces of one unit share a logical batch and publish it at the end.
    for (i, batch) in plan.batches.iter().enumerate() {
        for import in &batch.imports {
            let core = vlean_hash::from_u32s(import.core);
            ensure!(
                available.contains(&core) || plan.pieces.contains_key(&i),
                "batch {i} imports a later declaration"
            );
        }
        let last = plan
            .batches
            .get(i + 1)
            .is_none_or(|next| next.indices != batch.indices);
        for entry in batches.by_ref().take(usize::from(last)).flatten() {
            available.insert(entry.core()?);
        }
    }
    assert!(batches.next().is_none());
    Ok(())
}

fn registry_batches_are_reproducible() -> Result<()> {
    let tmp = TempDir::new()?;
    let input = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/VectorAttach.ndjson");
    let registry = tmp.0.join("export.vreg");
    let recorder = vlean_record::Recorder::load(fs::File::open(&input)?)?.0;
    recorder.export(&registry, 2)?;
    drop(recorder);
    let planner = |run: &Path| {
        let mut command = bare_planner(&input, run);
        // Two units need a cut.
        command.args(["--strict", "--rows", "5000"]);
        command
    };
    let packed = |run: &Path| {
        let mut command = planner(run);
        command.arg("--registry").arg(&registry);
        command
    };
    let run = |command: &mut Command| -> Result<Output> {
        let output = planner_output(command)?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        ensure!(output.status.success(), "{stderr}");
        Ok(output)
    };
    let read = vlean_plan::pipeline::read_plan;
    let units = |plan: &vlean_plan::Plan| {
        let mut units: Vec<_> = plan
            .batches
            .iter()
            .flat_map(|b| &b.indices)
            .copied()
            .collect();
        units.sort_unstable();
        units.dedup();
        units
    };

    let plain = tmp.0.join("plain");
    run(&mut planner(&plain))?;
    let plain_plan = read(&plain)?;
    let serial = tmp.0.join("serial");
    let output = run(&mut packed(&serial))?;
    let expected = read(&serial)?;
    assert!(!expected.pieces.is_empty());
    assert!(!expected.batches.iter().flat_map(|b| &b.indices).is_sorted());
    assert_eq!(expected.inventory.covered, plain_plan.inventory.covered);
    check_dependencies(&expected, None)?;
    let certificates = certificate_bytes(&serial, &expected)?;
    let ordinary = common::ordinary_certificates(&serial, &expected)?;
    let ((index, path), bytes) = ordinary
        .iter()
        .zip(&certificates)
        .find(|((index, _), _)| expected.batches[*index].indices.len() > 1)
        .expect("an ordinary graph batch with shared derivations");
    check_fresh_certificate(&input, &serial, *index, path, bytes)?;
    let again = tmp.0.join("again");
    assert_eq!(
        run(packed(&again).env("RAYON_NUM_THREADS", "1"))?.stdout,
        output.stdout
    );
    assert_same_plan(&again, &serial)?;
    assert_eq!(certificate_bytes(&again, &read(&again)?)?, certificates);

    // Units of a base take no part in packing.
    let prefix = tmp.0.join("prefix");
    run(planner(&prefix).args(["--first", "60"]))?;
    let base: vlean_plan::Manifest =
        serde_json::from_slice(&fs::read(prefix.join("manifest.json"))?)?;
    let rest = tmp.0.join("rest");
    run(packed(&rest)
        .arg("--base")
        .arg(prefix.join("manifest.json")))?;
    let rest = read(&rest)?;
    assert_eq!(rest.inventory.skipped.len(), 60);
    assert_eq!(
        units(&rest),
        (60..units(&expected).len()).collect::<Vec<_>>()
    );
    check_dependencies(&rest, Some(&base))?;
    Ok(())
}

fn accepted_recordings_survive_interrupted_publication() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    for rows in ["65", "12"] {
        let run = tmp.0.join(format!("interrupted-{rows}"));
        fs::create_dir(&run)?;
        fs::write(
            run.join("binding.json"),
            br#"{"fixture":"same export and flags"}"#,
        )?;
        let flags = ["--strict", "--rows", rows];
        let first = planner_output(
            planner(&run)
                .env("LD_PRELOAD", &shim)
                .env("VLEAN_CERTIFICATE_IO_FAULT", "publication")
                .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
                .args(flags),
        )?;
        assert!(!first.status.success());
        assert!(!run.join("plan.json").exists());
        let events: Vec<serde_json::Value> = std::str::from_utf8(&first.stderr)?
            .lines()
            .filter_map(|line| serde_json::from_str(line).ok())
            .collect();
        let jobs: Vec<_> = events
            .iter()
            .filter(|event| event["event"] == "plan_batch")
            .map(|event| event["job"].as_str().unwrap())
            .collect();
        assert!(jobs.len() > 1);
        assert!(jobs.iter().all(|job| run.join("jobs").join(job).is_file()));

        let resumed = plan(&run, &flags)?;
        let timings = timing(&resumed.stderr)?;
        assert_eq!(timings["attempts"], 0);
        assert!(timings["cache_hits"].as_u64().unwrap() > 0);
        let saved: serde_json::Value = serde_json::from_slice(&fs::read(run.join("plan.json"))?)?;
        assert_eq!(saved["jobs"]["batches"], serde_json::json!(jobs));
        fs::write(
            run.join("binding.json"),
            br#"{"fixture":"different binary"}"#,
        )?;
        let rebound = plan(&run, &flags)?;
        let timings = timing(&rebound.stderr)?;
        assert_eq!(timings["cache_hits"], 0);
        assert!(timings["attempts"].as_u64().unwrap() > 0);
    }
    Ok(())
}

fn run_artifact_worker() -> Result<()> {
    let mut args = std::env::args_os().skip(2);
    let input = PathBuf::from(args.next().unwrap());
    let run = PathBuf::from(args.next().unwrap());
    let stage = args.next().unwrap();
    let index = args.next().unwrap();
    let index: usize = index.to_str().unwrap().parse()?;
    let id = args.next().unwrap();
    vlean_plan::pipeline::timed_worker(
        &input,
        &run,
        stage.to_str().unwrap(),
        index,
        10240,
        &[id.to_str().unwrap().to_owned()],
    )
}

fn main() -> std::process::ExitCode {
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new("artifact-worker")) {
        return match run_artifact_worker() {
            Ok(()) => std::process::ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error:#}");
                std::process::ExitCode::FAILURE
            }
        };
    }
    if std::env::args_os().nth(1).as_deref() == Some(std::ffi::OsStr::new("plan-fixture")) {
        return match std::panic::catch_unwind(planner_fixture::run) {
            Ok(Ok(())) => std::process::ExitCode::SUCCESS,
            Ok(Err(error)) => {
                eprintln!("{error:#}");
                std::process::ExitCode::FAILURE
            }
            Err(_) => {
                eprintln!("planner thread failed");
                std::process::ExitCode::FAILURE
            }
        };
    }
    type TestCase = (&'static str, fn() -> Result<()>, bool);
    let cases: &[TestCase] = &[
        (
            stringify!(registry_batches_are_reproducible),
            registry_batches_are_reproducible,
            false,
        ),
        (
            stringify!(accepted_recordings_survive_interrupted_publication),
            accepted_recordings_survive_interrupted_publication,
            false,
        ),
        (
            stringify!(plans_are_reproducible),
            plans_are_reproducible,
            false,
        ),
        (
            stringify!(refills_are_reused_on_resume),
            refills_are_reused_on_resume,
            false,
        ),
        (
            stringify!(excluded_deep_unit_is_never_recorded),
            excluded_deep_unit_is_never_recorded,
            false,
        ),
        (
            stringify!(a_large_cut_is_reproducible),
            a_large_cut_is_reproducible,
            false,
        ),
        (
            stringify!(excluded_units_do_not_require_cuts),
            excluded_units_do_not_require_cuts,
            false,
        ),
        (
            stringify!(stack_limit_and_environment_leave_planning_outcomes_unchanged),
            stack_limit_and_environment_leave_planning_outcomes_unchanged,
            false,
        ),
        (
            stringify!(retained_certificates_match_fresh_recordings_with_base_and_pieces),
            retained_certificates_match_fresh_recordings_with_base_and_pieces,
            false,
        ),
        (
            stringify!(spooled_cut_archives_match_in_memory_plan),
            spooled_cut_archives_match_in_memory_plan,
            true,
        ),
        (
            stringify!(probe_escalation_preserves_plan_bytes),
            probe_escalation_preserves_plan_bytes,
            true,
        ),
        (
            stringify!(explicit_record_limit_still_allows_packing),
            explicit_record_limit_still_allows_packing,
            false,
        ),
        (
            stringify!(failed_certificate_cache_keeps_the_published_plan),
            failed_certificate_cache_keeps_the_published_plan,
            false,
        ),
        (
            stringify!(a_cache_write_failure_keeps_the_plan),
            a_cache_write_failure_keeps_the_plan,
            false,
        ),
        (
            stringify!(publication_storage_failure_preserves_certificates_for_plan_on_disk),
            publication_storage_failure_preserves_certificates_for_plan_on_disk,
            false,
        ),
        (
            stringify!(cut_witnesses_survive_a_plan_publication_retry),
            cut_witnesses_survive_a_plan_publication_retry,
            false,
        ),
        (
            stringify!(planner_leaves_a_symlinked_certificate_cache_untouched),
            planner_leaves_a_symlinked_certificate_cache_untouched,
            false,
        ),
    ];
    let args = libtest_mimic::Arguments::from_args();
    let trials = cases
        .iter()
        .map(|&(name, run, needs_fault_hooks)| {
            libtest_mimic::Trial::test(name, move || {
                run().map_err(|error| libtest_mimic::Failed::from(format!("{error:#}")))
            })
            .with_ignored_flag(needs_fault_hooks && !cfg!(debug_assertions))
        })
        .collect();
    libtest_mimic::run(&args, trials).exit_code()
}
