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

fn planner(run: &Path, workers: usize) -> Command {
    planner_for(&fixture(), run, workers)
}

fn planner_for(input: &Path, run: &Path, workers: usize) -> Command {
    let mut command = Command::new(std::env::current_exe().expect("planner test executable"));
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    command
        .env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
        .env("VLEAN_PLAN_WORKERS", workers.to_string())
        .arg("plan-fixture")
        .arg(input)
        .arg(run)
        .arg("--coverage")
        .arg(crate_dir.join("tests/data/phase-a.ndjson"));
    command
}

fn planner_output(command: &mut Command) -> Result<Output> {
    common::planner_output(command, Duration::from_secs(180))
}

fn plan(run: &Path, workers: usize, flags: &[&str]) -> Result<Output> {
    let output = planner_output(planner(run, workers).args(flags))?;
    ensure!(
        output.status.success(),
        "{flags:?} with {workers} workers: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(output)
}

fn shrinking_and_growing_a_recording_lease_keeps_the_plan() -> Result<()> {
    use std::{
        io::{BufRead, BufReader},
        process::Stdio,
    };

    let tmp = TempDir::new()?;
    let baseline = tmp.0.join("baseline");
    let elastic = tmp.0.join("elastic");
    let lease = tmp.0.join("scope.lease");
    let unit = format!("vlean-lease-fixture-{}.scope", std::process::id());
    let format = |generation, mib, state| {
        serde_json::json!({
            "generation": generation, "mib": mib, "state": state,
        })
    };
    let publish = |state: serde_json::Value| -> Result<()> {
        let next = lease.with_extension("next");
        fs::write(&next, serde_json::to_vec(&state)?)?;
        fs::rename(next, &lease)?;
        Ok(())
    };
    let resize = |mib| -> Result<()> {
        let status = Command::new("systemctl")
            .args([
                "set-property",
                "--runtime",
                &unit,
                &format!("MemoryMax={mib}M"),
            ])
            .status()?;
        ensure!(status.success(), "resize test scope to {mib} MiB");
        Ok(())
    };
    // Keep this small export in one range so the only growth request comes
    // from the serial retry, not an ordered singleton cut.
    let flags = ["--strict", "--rows", "250000", "--fork-workers"];
    plan(&baseline, 1, &flags)?;
    publish(format(1, 128, "Shrinking"))?;
    let mut scoped = Command::new("systemd-run");
    let mut fixture = planner(&elastic, 4);
    fixture.args(flags);
    scoped
        .args([
            "--scope",
            "--collect",
            "-q",
            "--unit",
            &unit,
            "-p",
            "MemoryMax=256M",
            "-p",
            "MemorySwapMax=0",
            "-p",
            "OOMPolicy=continue",
            "timeout",
            "--kill-after=5s",
            "90s",
        ])
        .arg(fixture.get_program())
        .args(fixture.get_args())
        .envs(
            fixture
                .get_envs()
                .filter_map(|(k, v)| v.map(|value| (k, value))),
        )
        .env("VLEAN_PLANNING_LEASE", &lease)
        .env("VLEAN_PLANNING_MAX_MIB", "8192")
        .stdout(Stdio::piped());
    if cfg!(debug_assertions) {
        scoped.env(
            "VLEAN_PLAN_TEST_WORKER_FAULT",
            "batch:0:kill,batch-retry:0:oom",
        );
    }
    let mut process = scoped.spawn()?;
    let out = process.stdout.take().unwrap();
    let result = (|| -> Result<(bool, bool, bool)> {
        let mut granted = false;
        let mut grown = false;
        let mut released = false;
        for line in BufReader::new(out).lines() {
            let line = line?;
            let Ok(event) = serde_json::from_str::<serde_json::Value>(&line) else {
                continue;
            };
            match event["event"].as_str() {
                Some("plan_lease_ready") if event["generation"] == 1 => {
                    ensure!(event["quiescent"] == true, "shrink with recorder active");
                    resize(128)?;
                    publish(format(2, 128, "Granted"))?;
                    granted = true;
                }
                Some("plan_lease_need") => {
                    let mib = event["mib"].as_u64().unwrap();
                    if mib == 128 {
                        ensure!(granted && !grown, "pin outside the initial retry");
                        continue;
                    }
                    ensure!(
                        granted && !grown && mib == 4224,
                        "unexpected retry growth: {event}"
                    );
                    resize(mib)?;
                    publish(format(3, mib, "Granted"))?;
                    grown = true;
                }
                Some("plan_lease_release") if event["mib"] == 4224 => released = true,
                _ => {}
            }
        }
        Ok((granted, grown, released))
    })();
    if result.is_err() {
        let _ = Command::new("systemctl").args(["stop", &unit]).status();
    }
    let status = process.wait()?;
    let (granted, grown, released) = result?;
    ensure!(status.success(), "lease fixture {status}");
    assert!(granted);
    assert_eq!(grown, cfg!(debug_assertions));
    assert_eq!(released, grown);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(
            fs::read(baseline.join(file))?,
            fs::read(elastic.join(file))?,
            "{file}"
        );
    }
    Ok(())
}

fn exhausted_exclusive_recording_is_not_a_completed_plan() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("exhausted");
    let mut fixture = planner(&run, 4);
    fixture.args(["--strict", "--rows", "250000", "--fork-workers"]);
    let mut command = Command::new("systemd-run");
    command
        .args([
            "--scope",
            "--collect",
            "-q",
            "-p",
            "MemoryMax=128M",
            "-p",
            "MemorySwapMax=0",
            "-p",
            "OOMPolicy=continue",
        ])
        .arg(fixture.get_program())
        .args(fixture.get_args())
        .envs(
            fixture
                .get_envs()
                .filter_map(|(k, v)| v.map(|value| (k, value))),
        )
        .env(
            "VLEAN_PLAN_TEST_WORKER_FAULT",
            "batch:0:kill,batch-retry:0:oom",
        );
    let output = planner_output(&mut command)?;
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "unexpected completed plan");
    for expected in [
        "recording-memory:",
        "emit phase",
        "0 live rule rows",
        "128 MiB",
        "--record-rows",
    ] {
        assert!(error.contains(expected), "missing {expected} in {error}");
    }
    assert!(!run.join("plan.json").exists());
    assert!(!run.join("plan.sha256").exists());
    Ok(())
}

fn unconfirmed_recorder_kill_reports_stage_and_rows() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("killed");
    let output = planner_output(
        planner(&run, 4)
            .args(["--strict", "--rows", "250000", "--fork-workers"])
            .env("VLEAN_PLAN_TEST_WORKER_FAULT", "batch:0:kill")
            .env("VLEAN_PLAN_TEST_KILL_AFTER_EMIT", "1"),
    )?;
    assert!(!output.status.success());
    let error = String::from_utf8_lossy(&output.stderr);
    for expected in [
        "recording-memory:",
        "units starting at",
        "emit phase",
        "SIGKILL",
        "not confirmed by the scope",
    ] {
        assert!(error.contains(expected), "missing {expected} in {error}");
    }
    let rows = error
        .split("at least ")
        .nth(1)
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse::<u64>()?;
    assert!(rows > 0, "{error}");
    assert!(!run.join("plan.json").exists());
    Ok(())
}

fn spooled_cut_archives_match_in_memory_plan() -> Result<()> {
    let dir = TempDir::new()?;
    let ordinary = dir.0.join("ordinary");
    let spooled = dir.0.join("spooled");
    let flags = ["--strict", "--rows", "12", "--fork-workers"];
    let baseline = plan(&ordinary, 3, &flags)?;
    assert_eq!(timing(&baseline.stderr)?["worker"]["spooled_cuts"], 0);
    let output = planner_output(
        planner(&spooled, 3)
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

fn ordered_probe_escalation_preserves_plan_bytes() -> Result<()> {
    let tmp = TempDir::new()?;
    let baseline = tmp.0.join("baseline");
    let flags = ["--strict", "--rows", "12", "--fork-workers"];
    plan(&baseline, 3, &flags)?;
    for (name, headroom) in [("tight", 16_000), ("wide", 64_000), ("killed", 64_000)] {
        let retry = tmp.0.join(name);
        let mut command = planner(&retry, 3);
        command
            .args(flags)
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", headroom.to_string())
            .env("VLEAN_PLAN_TEST_PROBE_ROWS", "1");
        if name == "killed" {
            command.env("VLEAN_PLAN_TEST_WORKER_FAULT", "extended:0:kill");
        }
        let output = planner_output(&mut command)?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{name}: {stderr}");
        let stats = timing(&output.stderr)?;
        assert!(stats["rerecordings"].as_u64().unwrap() > 0);
        assert_eq!(stats["pooled_extensions"] == 0, name == "tight", "{stderr}");
        assert_eq!(stats["retries"] != 0, name == "killed", "{stderr}");
        if name == "wide" {
            let mut concurrent = false;
            for line in stderr.lines().filter(|l| l.contains("\"plan_extension\"")) {
                let event: serde_json::Value = serde_json::from_str(line)?;
                assert!(event["reserved_mib"].as_u64().unwrap() <= headroom);
                concurrent |= event["active"].as_u64().unwrap() > 1;
            }
            assert!(concurrent, "{stderr}");
        }
        for file in ["plan.json", "manifest.json"] {
            assert_eq!(
                fs::read(baseline.join(file))?,
                fs::read(retry.join(file))?,
                "{name} {file}"
            );
        }
    }
    Ok(())
}

fn explicit_record_limit_still_allows_packing() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("packed");
    let output = plan(
        &run,
        1,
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

fn timing(stderr: &[u8]) -> Result<serde_json::Value> {
    let stderr = std::str::from_utf8(stderr)?;
    let line = stderr
        .lines()
        .find(|line| line.starts_with("{\"event\":\"plan_timing\""))
        .ok_or_else(|| eyre::eyre!("missing planner timing in {stderr}"))?;
    Ok(serde_json::from_str::<serde_json::Value>(line)?["planning"].clone())
}

fn batch_plans_match_the_serial_planner() -> Result<()> {
    let tmp = TempDir::new()?;
    let base = tmp.0.join("base");
    plan(&base, 1, &["--strict", "--first", "2", "--rows", "65"])?;
    let base = base.join("manifest.json");
    let base = base.to_str().unwrap();
    // Send idProof to a worker even though it exceeds the recording budget.
    // The coordinator must retry the worker's ordinary error on the cut path.
    let optimistic = tmp.0.join("optimistic.ndjson");
    fs::write(
        &optimistic,
        concat!(
            r#"{"name":"idProof","members":["idProof"],"class":"ok","rule_rows":1,"store_rows":{"expressions":1}}"#,
            "\n"
        ),
    )?;
    let optimistic = optimistic.to_str().unwrap();
    let cases: &[(&str, &[&str])] = &[
        ("default", &["--strict"]),
        ("packed", &["--strict", "--rows", "65"]),
        ("cuts", &["--strict", "--rows", "12"]),
        (
            "named",
            &["--strict", "--name", "idProof", "--name", "letId"],
        ),
        (
            "assume",
            &["--assume", "--failed-unit", "baseProof", "--rows", "65"],
        ),
        ("prune", &["--strict", "--rows", "12", "--prune-rows", "64"]),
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
        ),
        ("failed", &["--strict", "--failed-unit", "baseProof"]),
        (
            "missing",
            &[
                "--strict", "--name", "useAxiom", "--name", "idProof", "--name", "letId",
            ],
        ),
        ("base", &["--strict", "--base", base, "--rows", "65"]),
    ];
    for &(name, flags) in cases {
        let mut outputs = Vec::new();
        let mut certificates = Vec::new();
        for workers in [1, 2, 4] {
            let run = tmp.0.join(format!("{name}-{workers}"));
            let report = run.join("report.json");
            let mut args = flags.to_vec();
            args.extend(["--report", report.to_str().unwrap()]);
            let output = plan(&run, workers, &args)?;
            let timing = timing(&output.stderr)?;
            let width = timing["worker_count"].as_u64().unwrap();
            if workers == 1 {
                assert_eq!(width, 0, "{name}");
            } else if timing["proposed"].as_u64().unwrap() > 1 {
                assert!(width > 1, "{name}, {workers} workers: {timing}");
            }
            if name == "missing" {
                assert!(std::str::from_utf8(&fs::read(run.join("plan.json"))?)?
                    .contains("dependency: "));
            }
            let plan = fs::read(run.join("plan.json"))?;
            if name == "record-limit" {
                assert!(std::str::from_utf8(&plan)?.contains(
                    "whole derivation of idProof exceeded the --record-rows limit of 5 live rule rows"
                ));
            }
            let decoded = vlean_plan::pipeline::read_plan(&run)?;
            certificates.push(certificate_bytes(&run, &decoded)?);
            outputs.push([
                plan,
                fs::read(run.join("manifest.json"))?,
                output.stdout,
                fs::read(report)?,
            ]);
        }
        let serial = &outputs[0];
        for parallel in &certificates[1..] {
            assert_eq!(parallel, &certificates[0], "{name}");
        }
        for (parallel, workers) in outputs[1..].iter().zip([2, 4]) {
            // Use a per-file comparison to identify the first change without
            // printing the raw certificate bytes in a failed assertion.
            for ((actual, expected), file) in parallel.iter().zip(serial).zip([
                "plan.json",
                "manifest.json",
                "stdout",
                "report.json",
            ]) {
                ensure!(
                    actual == expected,
                    "{name}, {workers} workers changed {file}"
                );
            }
        }
    }
    Ok(())
}

fn refills_keep_their_plan_across_fork_counts_and_kills() -> Result<()> {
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
    let mut baseline = None;
    for (workers, mib, kill) in [(1, 32_000, false), (2, 32_000, false), (4, 600, true)] {
        let run = tmp.0.join(format!("refill-{workers}-{mib}"));
        fs::create_dir(&run)?;
        fs::write(
            run.join("binding.json"),
            br#"{"fixture":"same export and flags"}"#,
        )?;
        let mut cmd = planner_for(&input, &run, workers);
        cmd.args(["--strict", "--fork-workers", "--rows", "4096", "--coverage"])
            .arg(&coverage)
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", mib.to_string());
        if kill && cfg!(debug_assertions) {
            cmd.env("VLEAN_PLAN_TEST_WORKER_FAULT", "refill:*:kill");
        }
        let output = planner_output(&mut cmd)?;
        ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let profile = timing(&output.stderr)?;
        assert!(profile["refills"].as_u64().unwrap() >= 3, "{profile}");
        if workers == 1 {
            assert_eq!(profile["worker_count"], 1, "{profile}");
        }
        if kill && cfg!(debug_assertions) {
            assert!(profile["retries"].as_u64().unwrap() >= 1, "{profile}");
            assert!(
                profile["worker_count"].as_u64().unwrap() < workers as u64,
                "{profile}"
            );
        }
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        let result = (
            fs::read(run.join("plan.json"))?,
            fs::read(run.join("manifest.json"))?,
            certificate_bytes(&run, &plan)?,
        );
        if let Some(expected) = &baseline {
            assert!(
                expected == &result,
                "refill differed with {workers} workers"
            );
        } else {
            baseline = Some(result);
        }
        if workers == 1 {
            // Restart from the same binding with no prior fork schedule.
            // The recosted union and its retired children must all hit the
            // checkpoint or an accepted refill will be recorded again.
            let resumed = planner_output(&mut cmd)?;
            ensure!(
                resumed.status.success(),
                "{}",
                String::from_utf8_lossy(&resumed.stderr)
            );
            let profile = timing(&resumed.stderr)?;
            assert_eq!(profile["attempts"], 0, "{profile}");
            assert!(profile["cache_hits"].as_u64().unwrap() > 0, "{profile}");
            assert_eq!(
                fs::read(run.join("plan.json"))?,
                baseline.as_ref().unwrap().0
            );
        }
    }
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
    plan(&base_run, 1, &["--strict", "--first", "2", "--rows", "65"])?;
    let base = base_run.join("manifest.json");
    let run = tmp.0.join("extension");
    let output = plan(
        &run,
        4,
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

fn memory_limited_recording_keeps_serial_certificates() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let run = tmp.0.join("limited");
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, 1, &flags)?;
    let memory = tmp.0.join("meminfo");
    fs::write(&memory, "MemTotal: 32768000 kB\nMemAvailable: 1024 kB\n")?;
    let output = planner_output(
        planner(&run, 4)
            .env_remove("VLEAN_PLAN_TEST_HEADROOM_MIB")
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "memory")
            .env("VLEAN_CERTIFICATE_IO_HOST_MEMORY", &memory)
            .args(flags),
    )?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(
        output.status.success()
            && stderr.contains("batch recording workers requested 4, using 1: available memory"),
        "{stderr}"
    );
    assert_eq!(timing(&output.stderr)?["worker_count"], 1);
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
    }
    let read = vlean_plan::pipeline::read_plan;
    assert_eq!(
        certificate_bytes(&run, &read(&run)?)?,
        certificate_bytes(&serial, &read(&serial)?)?
    );
    Ok(())
}

fn stopped_or_killed_recorder_retries_the_batch() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, 1, &flags)?;
    for signal in ["stop", "kill"] {
        let run = tmp.0.join(signal);
        let output = planner_output(
            planner(&run, 4)
                .args(flags)
                .env("VLEAN_PLAN_TEST_WORKER_FAULT", format!("batch:0:{signal}")),
        )?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(
            output.status.success() && stderr.contains("retrying alone"),
            "{stderr}"
        );
        assert_eq!(timing(&output.stderr)?["retries"], 1);
        assert_eq!(output.stdout, baseline.stdout);
        for file in ["plan.json", "manifest.json"] {
            assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
        }
        let read_plan =
            |dir: &Path| -> Result<vlean_plan::Plan> { vlean_plan::pipeline::read_plan(dir) };
        assert_eq!(
            certificate_bytes(&run, &read_plan(&run)?)?,
            certificate_bytes(&serial, &read_plan(&serial)?)?
        );
    }
    let dead = planner_output(planner(&tmp.0.join("exclusive-death"), 4).args(flags).env(
        "VLEAN_PLAN_TEST_WORKER_FAULT",
        "batch:0:kill,batch-retry:0:kill",
    ))?;
    assert!(!dead.status.success());
    let stderr = std::str::from_utf8(&dead.stderr)?;
    assert!(
        stderr.contains("retrying alone")
            && stderr.contains("recording-memory:")
            && stderr.contains("recorder was killed by SIGKILL")
            && stderr.contains("was not confirmed by the scope"),
        "{stderr}"
    );
    assert!(stderr.contains("MiB planning scope"), "{stderr}");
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

fn speculative_deep_unit_does_not_change_selection() -> Result<()> {
    let tmp = TempDir::new()?;
    let input = tmp.0.join("deep.ndjson");
    let coverage = tmp.0.join("coverage.ndjson");
    deep_fixture(&input, &coverage, 300_000)?;
    for (flag, value, reason) in [
        ("--failed-unit", "idProof", "dependency: idProof"),
        ("--first", "9", "outside selection"),
    ] {
        let mut baseline = None;
        for workers in [1, 2, 4, 8, 16] {
            let run = tmp.0.join(format!("{value}-{workers}"));
            let mut command = planner_for(&input, &run, workers);
            command
                .args(["--strict", flag, value, "--coverage"])
                .arg(&coverage);
            let output = planner_output(&mut command)?;
            let stderr = std::str::from_utf8(&output.stderr)?;
            ensure!(
                output.status.success(),
                "{flag} with {workers} workers: {stderr}"
            );
            let plan = fs::read(run.join("plan.json"))?;
            let json: serde_json::Value = serde_json::from_slice(&plan)?;
            assert!(
                json["excluded"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|entry| entry["name"] == "deep" && entry["reason"] == reason),
                "{flag}"
            );
            let payload = (output.stdout, plan, fs::read(run.join("manifest.json"))?);
            if let Some(expected) = &baseline {
                ensure!(
                    &payload == expected,
                    "{flag} with {workers} workers changed the plan"
                );
            } else {
                baseline = Some(payload);
            }
        }
    }
    Ok(())
}

fn failed_certificate_cache_keeps_the_published_plan() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("blocked");
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, 1, &flags)?;
    fs::create_dir(&run)?;
    fs::write(run.join("certificates"), b"blocks certificate storage")?;
    let output = plan(&run, 2, &flags)?;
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
    assert_eq!(
        fs::read(run.join("plan.json"))?,
        fs::read(serial.join("plan.json"))?
    );
    assert_eq!(
        fs::read(run.join("manifest.json"))?,
        fs::read(serial.join("manifest.json"))?
    );
    Ok(())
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

fn forked_recorders_keep_the_plan_on_a_cache_write_failure() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let run = tmp.0.join("failed-cache");
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, 1, &flags)?;
    let output = planner_output(
        planner(&run, 4)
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
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
    }
    Ok(())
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
    plan(&reference, 1, &proposed)?;
    plan(&run, 1, &["--strict", "--rows", "65"])?;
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
            planner(&run, 1)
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
    plan(&run, 1, &["--strict", "--rows", "65"])?;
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
    plan(&run, 1, &["--strict", "--rows", "65"])?;
    let markers = tmp.0.join("markers");
    fs::create_dir(&markers)?;
    let output = planner_output(
        planner(&run, 1)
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

    let output = plan(&run, 2, &["--strict", "--rows", "65"])?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    assert!(stderr.contains("is a symbolic link"));
    assert_eq!(fs::read(staged.join("retained"))?, b"leave alone");
    assert_eq!(fs::read_dir(linked)?.count(), 1);
    assert!(timing(&output.stderr)?["certificates"].is_null());
    Ok(())
}

fn nat_planner(run: &Path, workers: usize, rows: &str) -> Command {
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut command = Command::new(std::env::current_exe().expect("planner test executable"));
    command
        .env("VLEAN_PLAN_WORKERS", workers.to_string())
        .arg("plan-fixture")
        .arg(crate_dir.join("../../tests/lean/NatArithmetic.ndjson"))
        .arg(run)
        .args(["--strict", "--rows", rows])
        .arg("--coverage")
        .arg(crate_dir.join("tests/data/nat-arithmetic-cut.ndjson"));
    command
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

fn cuts_match_serial_planner() -> Result<()> {
    let tmp = TempDir::new()?;
    for label in ["phase-a", "nat"] {
        let mut baseline = None;
        for count in [1, 4] {
            let run = tmp.0.join(format!("cuts-{label}-{count}"));
            let mut command = if label == "nat" {
                let mut command = nat_planner(&run, count, "2000");
                command.args(["--first", "90"]);
                command
            } else {
                let mut command = planner(&run, count);
                command.args(["--strict", "--rows", "12"]);
                command
            };
            let output = planner_output(
                command
                    .env("RAYON_NUM_THREADS", "1")
                    .arg("--report")
                    .arg(run.join("report.json")),
            )?;
            let artifacts = plan_artifacts(&run, output)?;
            let plan = vlean_plan::pipeline::read_plan(&run)?;
            assert!(!plan.pieces.is_empty(), "{label}");
            let certificates = certificate_bytes(&run, &plan)?;
            if let Some((serial_artifacts, serial_certificates)) = &baseline {
                assert_eq!(&artifacts, serial_artifacts, "{label}");
                assert_eq!(&certificates, serial_certificates, "{label}");
            } else {
                baseline = Some((artifacts, certificates));
            }
        }
    }
    Ok(())
}

fn excluded_units_do_not_require_cuts() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let parallel = tmp.0.join("parallel");
    let flags = ["--strict", "--rows", "12", "--failed-unit", "baseP"];
    let baseline = plan(&serial, 1, &flags)?;
    let output = plan(&parallel, 16, &flags)?;
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert!(report["excluded"].as_array().unwrap().iter().any(|entry| {
        entry["unit"] == "throughDelta" && entry["reason"] == "dependency: baseP"
    }));
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(parallel.join(file))?, fs::read(serial.join(file))?);
    }
    Ok(())
}

fn stack_limit_and_environment_leave_planning_outcomes_unchanged() -> Result<()> {
    use std::os::unix::{ffi::OsStringExt, process::ExitStatusExt};

    let tmp = TempDir::new()?;
    let flags = ["--strict", "--rows", "65"];
    let serial = tmp.0.join("shallow-serial");
    let shallow = tmp.0.join("shallow-parallel");
    let baseline = plan(&serial, 1, &flags)?;
    let mut command = planner(&shallow, 4);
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
    for workers in [1, 4] {
        let run = tmp.0.join(format!("deep-{workers}"));
        let mut command = planner_for(&input, &run, workers);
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
            "{workers}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!run.join("plan.json").exists());
    }
    for workers in [1, 4] {
        let run = tmp.0.join(format!("panic-{workers}"));
        let invalid = std::ffi::OsString::from_vec(vec![0xff]);
        let output = planner_output(planner_for(Path::new(&invalid), &run, workers).args(flags))?;
        assert_eq!(output.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&output.stderr).contains("os error 2"));
        assert!(!run.join("plan.json").exists());
    }
    Ok(())
}

fn recording_completion_order_does_not_change_the_plan() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let serial = tmp.0.join("serial");
    let parallel = tmp.0.join("parallel");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, 1, &flags)?;
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(serial.join("plan.json"))?)?;
    let key = saved["batches"][0]["key"].as_str().unwrap();
    let output = planner_output(
        planner(&parallel, 4)
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "reorder")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env("VLEAN_CERTIFICATE_IO_DELAY_KEY", key)
            .args(flags),
    )?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(output.status.success(), "{stderr}");
    assert!(tmp.0.join("delayed-recording").is_file());
    assert!(timing(&output.stderr)?["out_of_order"].as_u64().unwrap() > 0);
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(parallel.join(file))?, fs::read(serial.join(file))?);
    }
    let read = vlean_plan::pipeline::read_plan;
    let plan = read(&parallel)?;
    assert!(plan
        .batches
        .iter()
        .flat_map(|b| b.indices.iter())
        .is_sorted());
    assert_eq!(
        certificate_bytes(&parallel, &plan)?,
        certificate_bytes(&serial, &read(&serial)?)?
    );
    Ok(())
}

fn streaming_matches_serial_coverage_after_transitive_refusals() -> Result<()> {
    use serde_json::json;
    use vlean_plan::pipeline::read_plan;

    let tmp = TempDir::new()?;
    let input = tmp.0.join("graph.ndjson");
    let coverage = tmp.0.join("coverage.ndjson");
    let mut export = BufWriter::new(fs::File::create(&input)?);
    let mut records = BufWriter::new(fs::File::create(&coverage)?);
    writeln!(
        export,
        "{}",
        fs::read_to_string(fixture())?.lines().next().unwrap()
    )?;
    writeln!(export, "{}", json!({"ie":0, "sort":0}))?;
    // Each definition names the implication of two earlier propositions.
    // Track reachability independently of the importer's dependency graph.
    let mut seed = 41_u32;
    let mut choose = |limit: usize| {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        seed as usize % limit
    };
    let mut expressions = Vec::new();
    let mut parents = Vec::new();
    let mut blocked = Vec::new();
    let mut ie = 0;
    for i in 0..128 {
        let name = format!("node{i}");
        let id = i + 1;
        writeln!(export, "{}", json!({"in":id,"str":{"pre":0,"str":name}}))?;
        let edges = if i < 16 || i % 7 == 0 {
            writeln!(
                export,
                "{}",
                json!({"axiom":{"isUnsafe":false,"levelParams":[],"name":id,"type":0}})
            )?;
            vec![]
        } else {
            let (a, b) = (choose(i), choose(i));
            ie += 1;
            writeln!(
                export,
                "{}",
                json!({"ie":ie,"forallE":{"binderInfo":"default","body":expressions[b],"name":0,"type":expressions[a]}})
            )?;
            writeln!(
                export,
                "{}",
                json!({"def":{"all":[id],"hints":{"regular":id},"levelParams":[],"name":id,"safety":"safe","type":0,"value":ie}})
            )?;
            vec![a, b]
        };
        let refused = matches!(i, 1 | 6 | 43);
        let class = if refused { "unsupported" } else { "ok" };
        writeln!(
            records,
            "{}",
            json!({"name":name,"members":[name],"class":class,"rule_rows":3,"store_rows":{"expressions":2}})
        )?;
        blocked.push(refused || edges.iter().any(|&parent| blocked[parent]));
        parents.push(edges);
        ie += 1;
        writeln!(export, "{}", json!({"ie":ie,"const":{"name":id,"us":[]}}))?;
        expressions.push(ie);
    }
    export.flush()?;
    records.flush()?;
    assert!(blocked.iter().filter(|&&b| b).count() > 3);
    let mut reference = None;
    for (workers, rows) in [(1, 850), (2, 260), (5, 850)] {
        let run = tmp.0.join(workers.to_string());
        let mut command = Command::new(std::env::current_exe()?);
        command
            .env("VLEAN_PLAN_WORKERS", workers.to_string())
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
            .arg("plan-fixture")
            .arg(&input)
            .arg(&run)
            .arg("--coverage")
            .arg(&coverage)
            .args(["--strict", "--fork-workers", "--rows", &rows.to_string()]);
        if workers > 1 {
            command.env("VLEAN_STREAM_PLAN", "1");
        }
        let output = planner_output(&mut command)?;
        ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let plan = read_plan(&run)?;
        let mut seen = vec![false; blocked.len()];
        for &i in plan.batches.iter().flat_map(|b| &b.indices) {
            assert!(!seen[i] && !blocked[i], "unexpected unit {i}");
            assert!(
                parents[i].iter().all(|&parent| seen[parent]),
                "unplaced provider for {i}"
            );
            seen[i] = true;
        }
        assert!(seen
            .iter()
            .zip(&blocked)
            .all(|(seen, blocked)| seen != blocked));
        let mut entries: Vec<_> = plan.manifest.batches.iter().flatten().collect();
        entries.sort_by_key(|e| &e.name);
        let actual = serde_json::to_value((&plan.inventory.covered, entries))?;
        assert_eq!(reference.get_or_insert(actual.clone()), &actual);
    }
    Ok(())
}

fn streaming_bypasses_a_slow_provider_without_losing_dependencies() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let flags = ["--strict", "--rows", "65"];
    let serial = tmp.0.join("serial");
    plan(&serial, 1, &flags)?;
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(serial.join("plan.json"))?)?;
    // The serial proposal also includes baseProof. The streaming planner
    // isolates baseP at this row threshold, so delay its singleton key.
    let first = tmp.0.join("first");
    plan(&first, 1, &["--strict", "--rows", "65", "--first", "1"])?;
    let singleton: serde_json::Value = serde_json::from_slice(&fs::read(first.join("plan.json"))?)?;
    let key = singleton["batches"][0]["key"].as_str().unwrap();
    let run = tmp.0.join("stream");
    let output = planner_output(
        planner(&run, 4)
            .env("VLEAN_STREAM_PLAN", "1")
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "reorder")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env("VLEAN_CERTIFICATE_IO_DELAY_KEY", key)
            .args(flags),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(tmp.0.join("delayed-recording").is_file());
    assert!(timing(&output.stderr)?["ready_batches"].as_u64().unwrap() > 0);
    let stream: serde_json::Value = serde_json::from_slice(&fs::read(run.join("plan.json"))?)?;
    assert_eq!(stream["inventory"], saved["inventory"]);
    let read = vlean_plan::pipeline::read_plan;
    let plan = read(&run)?;
    let mut order: Vec<_> = plan
        .batches
        .iter()
        .flat_map(|b| b.indices.iter().copied())
        .collect();
    assert_ne!(order[0], 0);
    let at = |i| order.iter().position(|&n| n == i).unwrap();
    assert!(
        at(0) < at(1)
            && at(0) < at(6)
            && at(2) < at(3)
            && at(7) < at(8)
            && at(0) < at(8)
            && at(0) < at(9)
    );
    order.sort_unstable();
    assert_eq!(order, (0..10).collect::<Vec<_>>());
    Ok(())
}

fn streaming_refills_the_window_while_the_first_recorder_is_busy() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let input = tmp.0.join("independent.ndjson");
    let mut export = fs::read_to_string(fixture())?
        .lines()
        .next()
        .unwrap()
        .to_owned();
    export.push_str("\n{\"ie\":0,\"sort\":0}\n");
    for i in 1..=32 {
        export.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"independent{i}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{i},\"type\":0}}}}\n"
        ));
    }
    fs::write(&input, export)?;
    let run = tmp.0.join("stream");
    let mut command = Command::new(std::env::current_exe()?);
    command
        .env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
        .env("VLEAN_PLAN_WORKERS", "2")
        .env("VLEAN_STREAM_PLAN", "1")
        .arg("plan-fixture")
        .arg(&input)
        .arg(&run)
        .args(["--strict", "--rows", "65"]);
    let output = planner_output(&mut command)?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let read = vlean_plan::pipeline::read_plan;
    let baseline: serde_json::Value = serde_json::from_slice(&fs::read(run.join("plan.json"))?)?;
    let first = baseline["batches"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["indices"] == serde_json::json!([0]))
        .unwrap();
    fs::remove_dir_all(&run)?;
    let output = planner_output(
        command
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "reorder")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env(
                "VLEAN_CERTIFICATE_IO_DELAY_KEY",
                first["key"].as_str().unwrap(),
            ),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(tmp.0.join("delayed-recording").is_file());
    let plan = read(&run)?;
    let mut order: Vec<_> = plan
        .batches
        .iter()
        .flat_map(|b| b.indices.iter().copied())
        .collect();
    // Two workers have at most eight speculative slots. The remaining
    // worker must process more than a full window before job zero returns.
    assert!(
        order.iter().position(|&i| i == 0).unwrap() >= 8,
        "{order:?}"
    );
    order.sort_unstable();
    assert_eq!(order, (0..32).collect::<Vec<_>>());
    Ok(())
}

fn streaming_soft_outliers_rejoin_coverage_without_extended_recording() -> Result<()> {
    let tmp = TempDir::new()?;
    let flags = ["--strict", "--rows", "600", "--fork-workers"];
    let baseline = tmp.0.join("baseline");
    plan(&baseline, 3, &flags)?;
    let baseline: serde_json::Value =
        serde_json::from_slice(&fs::read(baseline.join("plan.json"))?)?;
    for (name, workers, in_order) in [
        ("single", 1, false),
        ("forked", 3, false),
        ("ordered", 3, true),
    ] {
        let run = tmp.0.join(name);
        let mut command = planner(&run, workers);
        command
            .args(flags)
            .env("VLEAN_STREAM_PLAN", "1")
            .env("VLEAN_PLAN_TEST_SOFT_ROWS", "12");
        if in_order {
            command.env("VLEAN_PLAN_IN_ORDER", "1");
        }
        let output = planner_output(&mut command)?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{name}: {stderr}");
        let events: Vec<serde_json::Value> = stderr
            .lines()
            .filter_map(|line| serde_json::from_str(line).ok())
            .filter(|event: &serde_json::Value| event["event"] == "plan_outlier")
            .collect();
        assert_eq!(events.is_empty(), in_order, "{name}: {stderr}");
        assert!(events
            .iter()
            .all(|event| event["soft"] == true && event["rows"] == 12));
        let stats = timing(&output.stderr)?;
        assert_eq!(stats["pooled_extensions"], 0, "{name}: {stderr}");
        assert_eq!(stats["outliers"], events.len(), "{name}: {stderr}");
        let saved: serde_json::Value = serde_json::from_slice(&fs::read(run.join("plan.json"))?)?;
        assert_eq!(saved["inventory"], baseline["inventory"], "{name}");
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        let mut indices: Vec<_> = plan
            .batches
            .iter()
            .flat_map(|batch| batch.indices.iter().copied())
            .collect();
        indices.sort_unstable();
        assert_eq!(indices, (0..10).collect::<Vec<_>>(), "{name}");
        for event in events {
            let unit = event["unit"].as_u64().unwrap() as usize;
            let batch = plan
                .batches
                .iter()
                .find(|batch| batch.indices == [unit])
                .unwrap();
            assert!(serde_json::to_value(batch)?
                .get("extended_recording")
                .is_none());
        }
    }

    Ok(())
}

fn streaming_retries_runnable_units_beside_a_blocked_sibling() -> Result<()> {
    for axiom_type in [0, 1] {
        check_split_retry_waits(axiom_type)?;
    }
    Ok(())
}

fn check_split_retry_waits(axiom_type: usize) -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let input = tmp.0.join("retry.ndjson");
    // Keep PhaseA through polyId, then add a definition using polyId
    // followed by axioms that are either independent or use baseP.
    let header = fs::read_to_string(fixture())?;
    let mut export = header.lines().take(20).collect::<Vec<_>>().join("\n");
    export.push_str(
        r#"
{"in":7,"str":{"pre":0,"str":"useId"}}
{"const":{"name":3,"us":[1]},"ie":9}
{"def":{"all":[7],"hints":{"regular":2},"levelParams":[4],"name":7,"safety":"safe","type":6,"value":9}}
"#,
    );
    for i in 8..88 {
        export.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"independent{i}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{i},\"type\":{axiom_type}}}}}\n"
        ));
    }
    fs::write(&input, export)?;
    let command = |run: &Path| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
            .env("VLEAN_PLAN_WORKERS", "3")
            .env("VLEAN_STREAM_PLAN", "1")
            .env("VLEAN_PLAN_TEST_SOFT_ROWS", "12")
            .arg("plan-fixture")
            .arg(&input)
            .arg(run)
            .args(["--strict", "--rows", "5000", "--fork-workers"]);
        cmd
    };
    let baseline = tmp.0.join("baseline");
    let output = planner_output(&mut command(&baseline))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&fs::read(baseline.join("plan.json"))?)?;
    let poly_id = json["batches"]
        .as_array()
        .unwrap()
        .iter()
        .find(|batch| batch["indices"] == serde_json::json!([2]))
        .unwrap();
    let run = tmp.0.join("stream");
    let output = planner_output(
        command(&run)
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "reorder")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env(
                "VLEAN_CERTIFICATE_IO_DELAY_KEY",
                poly_id["key"].as_str().unwrap(),
            ),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(tmp.0.join("delayed-recording").is_file());
    let plan = vlean_plan::pipeline::read_plan(&run)?;
    let batch_of = |i| {
        plan.batches
            .iter()
            .position(|batch| batch.indices.contains(&i))
            .unwrap()
    };
    let axioms = batch_of(4);
    assert!((4..84).all(|i| batch_of(i) == axioms));
    if axiom_type == 1 {
        assert!(batch_of(0) < axioms);
    }
    assert!(axioms < batch_of(2));
    assert!(batch_of(2) < batch_of(3));
    assert!(plan.excluded.is_empty());
    assert_eq!(
        plan.batches
            .iter()
            .map(|batch| batch.indices.len())
            .sum::<usize>(),
        84
    );
    Ok(())
}

fn published_jobs(output: &[u8]) -> Vec<String> {
    String::from_utf8_lossy(output)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|event| event["event"] == "plan_batch")
        .map(|event| event["job"].as_str().unwrap().to_owned())
        .collect()
}

fn replay_published_prefix(
    command: &mut Command,
    input: &Path,
    run: &Path,
    tmp: &Path,
    shim: &Path,
    jobs: &[String],
) -> Result<Output> {
    fs::write(tmp.join("replay-source"), serde_json::to_vec(jobs)?)?;
    fs::write(
        tmp.join("lease-source"),
        br#"{"generation":0,"mib":32000,"state":"Fixed"}"#,
    )?;
    let control = run.join("vlean-worker-1-a-0.scope.lease");
    planner_output(
        command
            .env("VLEAN_STREAM_PLAN", "1")
            .env("VLEAN_PLANNING_LEASE", &control)
            .env("VLEAN_PLANNING_MAX_MIB", "32000")
            .env("VLEAN_PLANNING_REPLAY", control.with_extension("replay"))
            .env("LD_PRELOAD", shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "replay")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", tmp)
            .env("VLEAN_CERTIFICATE_IO_REPLAY_INPUT", input),
    )
}

fn streaming_selects_across_blocked_ranges_and_replays_its_prefix() -> Result<()> {
    use std::{
        io::{BufRead, BufReader},
        process::Stdio,
    };
    use vlean_plan::pipeline::read_plan;

    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let input = tmp.0.join("mixed.ndjson");
    let header = fs::read_to_string(fixture())?;
    let mut export = header.lines().take(7).collect::<Vec<_>>().join("\n");
    export.push('\n');
    // A dependent and an independent axiom alternate through the export.
    // Contiguous proposals contain both kinds almost everywhere.
    for i in 3..=802 {
        let ty = i % 2;
        export.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"mixed{i}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{i},\"type\":{ty}}}}}\n"
        ));
    }
    fs::write(&input, export)?;
    let command = |run: &Path, workers: &str| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
            .env("VLEAN_PLAN_WORKERS", workers)
            .arg("plan-fixture")
            .arg(&input)
            .arg(run)
            .args(["--strict", "--rows", "260"]);
        cmd
    };
    let run = tmp.0.join("stream");
    let baseline = tmp.0.join("baseline");
    let mut cmd = command(&baseline, "2");
    cmd.env("VLEAN_STREAM_PLAN", "1");
    let output = planner_output(&mut cmd)?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let baseline_json: serde_json::Value =
        serde_json::from_slice(&fs::read(baseline.join("plan.json"))?)?;
    let provider = baseline_json["batches"]
        .as_array()
        .unwrap()
        .iter()
        .find(|batch| batch["indices"][0] == 0)
        .unwrap();
    let mut child = command(&run, "2")
        .env("VLEAN_STREAM_PLAN", "1")
        .env("LD_PRELOAD", &shim)
        .env("VLEAN_CERTIFICATE_IO_FAULT", "hold-provider")
        .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
        .env(
            "VLEAN_CERTIFICATE_IO_DELAY_KEY",
            provider["key"].as_str().unwrap(),
        )
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()?;
    let mut early = Vec::new();
    for line in BufReader::new(child.stdout.take().unwrap()).lines() {
        let line = line?;
        let Ok(event) = serde_json::from_str::<serde_json::Value>(&line) else {
            continue;
        };
        if event["event"] == "plan_batch" && early.len() < 9 {
            early.push(event["job"].as_str().unwrap().to_owned());
            if early.len() == 9 {
                fs::write(tmp.0.join("release-provider"), [])?;
            }
        }
    }
    assert!(child.wait()?.success());
    assert!(tmp.0.join("waiting-provider").is_file());
    let streamed = read_plan(&run)?;
    for batch in &streamed.batches[..9] {
        assert!(
            batch.indices.iter().all(|i| i % 2 == 1 && *i > 1),
            "{:?}",
            batch.indices
        );
    }
    assert!(streamed.batches[..9]
        .iter()
        .any(|batch| batch.indices.windows(2).any(|p| p[1] > p[0] + 1)));

    let serial = tmp.0.join("serial");
    let output = planner_output(&mut command(&serial, "1"))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let expected = read_plan(&serial)?;
    let semantic_entries = |plan: &vlean_plan::Plan| {
        plan.manifest
            .batches
            .iter()
            .flatten()
            .map(|entry| Ok((entry.name.clone(), entry.core()?)))
            .collect::<Result<std::collections::BTreeMap<_, _>>>()
    };
    let expected_entries = semantic_entries(&expected)?;
    let check = |plan: &vlean_plan::Plan| -> Result<()> {
        assert_eq!(semantic_entries(plan)?, expected_entries);
        assert_eq!(
            plan.manifest.batches.iter().map(Vec::len).sum::<usize>(),
            802
        );
        let mut indices: Vec<_> = plan
            .batches
            .iter()
            .flat_map(|b| b.indices.iter().copied())
            .collect();
        indices.sort_unstable();
        assert_eq!(indices, (0..802).collect::<Vec<_>>());
        assert!(plan.assumed.is_empty() && plan.excluded.is_empty());
        Ok(())
    };
    check(&streamed)?;

    let output =
        replay_published_prefix(&mut command(&run, "3"), &input, &run, &tmp.0, &shim, &early)?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let replayed = published_jobs(&output.stdout);
    assert_eq!(replayed[..early.len()], early);
    check(&read_plan(&run)?)?;
    Ok(())
}

fn adaptive_binding(rows: u64, ordinary: u64, export: &str) -> Result<Vec<u8>> {
    let budget = vlean_plan::Budget {
        rows,
        memory_mib: 10240,
    };
    Ok(serde_json::to_vec(&serde_json::json!({
        "rows":rows, "memory_mib":budget.memory_mib,
        "layout":vlean_plan::LayoutPolicy::new(budget,Some(ordinary),None)?,
        "initial":"0".repeat(64), "export":export, "software":"fixture"
    }))?)
}

fn streaming_offers_a_promoted_child_before_its_provider_is_placed() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    // Keep just polyId and its consumer deltaId. Retain the shared expression table.
    let input = tmp.0.join("chain.ndjson");
    let export = fs::read_to_string(fixture())?;
    let prefix = export
        .lines()
        .take_while(|line| !line.starts_with(r#"{"in":8,"str""#))
        .filter(|line| !line.starts_with(r#"{"axiom":"#))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&input, format!("{prefix}\n"))?;
    let command = |run: &Path| {
        let mut cmd = planner_for(&input, run, 4);
        cmd.env("VLEAN_PLAN_TEST_HEADROOM_MIB", "64000").args([
            "--strict",
            "--rows",
            "250",
            "--ordinary-rows",
            "12",
        ]);
        cmd
    };

    let baseline = tmp.0.join("ordered");
    let output = planner_output(&mut command(&baseline))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let saved: serde_json::Value = serde_json::from_slice(&fs::read(baseline.join("plan.json"))?)?;
    assert_eq!(saved["batches"][0]["units"], serde_json::json!(["polyId"]));
    let run = tmp.0.join("streaming");
    fs::create_dir(&run)?;
    fs::write(
        run.join("binding.json"),
        adaptive_binding(250, 12, &"0".repeat(64))?,
    )?;
    let hints = tmp.0.join("child.json");
    fs::write(
        &hints,
        serde_json::to_vec(&serde_json::json!({
            "export_sha256":"0".repeat(64),
            "admissions":[{"index":1,"name":"deltaId","seconds":5}]
        }))?,
    )?;
    let output = planner_output(
        command(&run)
            .env("VLEAN_RECORDING_HINTS", hints)
            .env("VLEAN_STREAM_PLAN", "1")
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "reorder")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env(
                "VLEAN_CERTIFICATE_IO_DELAY_KEY",
                saved["batches"][0]["key"].as_str().unwrap(),
            ),
    )?;
    let log = std::str::from_utf8(&output.stderr)?;
    ensure!(output.status.success(), "{log}");
    let stats = timing(&output.stderr)?;
    assert_eq!(stats["parked_recordings"], 1, "{log}");
    assert_eq!(stats["attempts"], 2, "{log}");
    let events = std::str::from_utf8(&output.stdout)?
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .filter(|event| {
            matches!(
                event["event"].as_str(),
                Some("plan_batch" | "plan_conditional_kernel")
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(events.len(), 3, "{events:?} {log}");
    let offered = &events[0]["offer"]["job"];
    assert_eq!(offered["indices"], serde_json::json!([1]));
    assert_eq!(offered["tier"], "ceiling");
    assert_eq!(events[1]["units"], serde_json::json!(["polyId"]));
    assert_eq!(events[2]["units"], serde_json::json!(["deltaId"]));
    assert_eq!(events[2]["certificate_ready"], true);
    let plan = vlean_plan::pipeline::read_plan(&run)?;
    assert!(plan.pieces.is_empty() && plan.inventory.excluded.is_empty());
    assert_eq!(
        plan.manifest.after_root,
        vlean_plan::pipeline::read_plan(&baseline)?
            .manifest
            .after_root
    );
    // Interrupt a second run as soon as the child's speculative lease
    // and checkpoint are durable. Resume without hints or a replay prefix.
    use std::{
        io::{BufRead, BufReader},
        process::Stdio,
    };
    let interrupted = tmp.0.join("interrupted");
    fs::create_dir(&interrupted)?;
    fs::copy(run.join("binding.json"), interrupted.join("binding.json"))?;
    let mut child = command(&interrupted)
        .env("VLEAN_RECORDING_HINTS", tmp.0.join("child.json"))
        .env("VLEAN_STREAM_PLAN", "1")
        .env("LD_PRELOAD", &shim)
        .env("VLEAN_CERTIFICATE_IO_FAULT", "hold-provider")
        .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
        .env(
            "VLEAN_CERTIFICATE_IO_DELAY_KEY",
            saved["batches"][0]["key"].as_str().unwrap(),
        )
        .process_group(0)
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()?;
    let mut offered = false;
    for line in BufReader::new(child.stdout.take().unwrap()).lines() {
        let line = line?;
        if serde_json::from_str::<serde_json::Value>(&line)
            .is_ok_and(|event| event["event"] == "plan_conditional_kernel")
        {
            offered = true;
            unsafe { libc::kill(-(child.id() as i32), libc::SIGKILL) };
            break;
        }
    }
    let status = child.wait()?;
    assert!(offered && !status.success());
    // Forked workers inherit the lock and can outlive wait() on the
    // supervisor briefly while the process group exits.
    fs::File::open(interrupted.join("run.lock"))?.lock()?;
    assert!(!interrupted.join("plan.json").exists());
    let resumed = planner_output(
        command(&interrupted)
            .env("VLEAN_STREAM_PLAN", "1")
            .env_remove("VLEAN_RECORDING_HINTS"),
    )?;
    let log = std::str::from_utf8(&resumed.stderr)?;
    ensure!(resumed.status.success(), "{log}");
    let stats = timing(&resumed.stderr)?;
    assert_eq!(stats["cache_hits"], 1, "{log}");
    assert_eq!(
        vlean_plan::pipeline::read_plan(&interrupted)?
            .manifest
            .after_root,
        plan.manifest.after_root
    );
    Ok(())
}

fn streaming_records_packed_groups_behind_a_narrow_frontier() -> Result<()> {
    check_speculative_groups(None)
}

fn streaming_starts_ranked_expensive_singletons_before_their_provider() -> Result<()> {
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use vlean_plan::pipeline::read_plan;

    let tmp = TempDir::new()?;
    let input = tmp.0.join("expensive.ndjson");
    let mut export = fs::read_to_string(fixture())?;
    export.truncate(export.find(r#"{"in":3,"str""#).unwrap());
    for i in 3..=6 {
        export.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"costly{i}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{i},\"type\":1}}}}\n"
        ));
    }
    fs::write(&input, &export)?;
    let sha = format!("{:x}", Sha256::digest(export.as_bytes()));
    let hints = tmp.0.join("hints.json");
    let admissions = json!([
        {"index": 1, "name": "baseProof", "seconds": 1},
        {"index": 2, "name": "costly3", "seconds": 10},
        {"index": 2, "name": "costly3", "seconds": 0.5},
        {"index": 3, "name": "costly4", "seconds": 20},
        {"index": 4, "name": "costly5", "seconds": -1},
        {"index": 4, "name": "costly5", "seconds": "1e309".parse::<serde_json::Number>()?},
        {"index": 5, "name": "wrongName", "seconds": 100}
    ]);
    fs::write(
        &hints,
        serde_json::to_vec(&json!({"export_sha256": sha, "admissions": admissions}))?,
    )?;
    let wrong_export = "0".repeat(64);
    let cases: [(_, _, _, _, &[usize]); 6] = [
        ("two-slots", 4, "65000", &sha, &[3, 2]),
        ("ordinary-slot", 2, "65000", &sha, &[3]),
        ("reserve-for-retry", 4, "45000", &sha, &[3]),
        ("small-lease", 4, "12000", &sha, &[]),
        ("wrong-export", 4, "65000", &wrong_export, &[]),
        ("transport-retry", 4, "65000", &sha, &[3, 2]),
    ];
    for (name, workers, headroom, binding_export, expected) in cases {
        let run = tmp.0.join(name);
        fs::create_dir(&run)?;
        fs::write(
            run.join("binding.json"),
            adaptive_binding(2000, 1000, binding_export)?,
        )?;
        let mut command = Command::new(std::env::current_exe()?);
        command
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", headroom)
            .env("VLEAN_PLAN_WORKERS", workers.to_string())
            .env("VLEAN_STREAM_PLAN", "1")
            .env("VLEAN_RECORDING_HINTS", &hints)
            .arg("plan-fixture")
            .arg(&input)
            .arg(&run)
            .args(["--strict", "--rows", "2000", "--ordinary-rows", "1000"]);
        if name == "transport-retry" {
            command.env("VLEAN_PLAN_TEST_WORKER_FAULT", "extended:0:kill");
        }
        let output = planner_output(&mut command)?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{name}: {stderr}");
        let starts: Vec<_> = stderr
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|event| event["event"] == "plan_extension" && event["proactive"] == true)
            .collect();
        assert_eq!(
            starts
                .iter()
                .map(|event| event["unit"].as_u64().unwrap() as usize)
                .collect::<Vec<_>>(),
            expected,
            "{name}: {stderr}"
        );
        assert!(starts
            .iter()
            .all(|event| event["missing_static_cores"] == 1));
        if name == "transport-retry" {
            assert!(timing(&output.stderr)?["retries"].as_u64().unwrap() >= 1);
        }
        let plan = read_plan(&run)?;
        assert!(plan.excluded.is_empty());
        let mut covered = Vec::new();
        for batch in &plan.batches {
            assert!(batch.indices.contains(&0) || covered.contains(&0), "{name}");
            covered.extend_from_slice(&batch.indices);
        }
        covered.sort_unstable();
        assert_eq!(covered, [0, 1, 2, 3, 4, 5], "{name}");
        let batches = serde_json::to_value(&plan.batches)?;
        for &i in expected {
            assert!(batches.as_array().unwrap().iter().any(|batch| {
                batch["indices"] == json!([i]) && batch["extended_recording"] == true
            }));
        }
        if name == "two-slots" {
            let Some(shim) = certificate_io_fixture(&tmp.0)? else {
                continue;
            };
            let jobs = published_jobs(&output.stdout);
            ensure!(!jobs.is_empty(), "missing published jobs");
            let resumed = replay_published_prefix(
                command.env_remove("VLEAN_RECORDING_HINTS"),
                &input,
                &run,
                &tmp.0,
                &shim,
                &jobs,
            )?;
            ensure!(
                resumed.status.success(),
                "{}",
                String::from_utf8_lossy(&resumed.stderr)
            );
            assert_eq!(published_jobs(&resumed.stdout), jobs);
        }
    }
    // At 65 rows the proposal estimates mark every unit as large. A lone
    // worker must process them through the gated isolated path without hints.
    let tail = tmp.0.join("last-worker");
    let output = planner_output(
        Command::new(std::env::current_exe()?)
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", "12000")
            .env("VLEAN_PLAN_WORKERS", "1")
            .env("VLEAN_STREAM_PLAN", "1")
            .env_remove("VLEAN_RECORDING_HINTS")
            .arg("plan-fixture")
            .arg(&input)
            .arg(&tail)
            .args([
                "--strict",
                "--rows",
                "250",
                "--ordinary-rows",
                "65",
                "--fork-workers",
            ]),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(timing(&output.stderr)?["pooled_extensions"], 0);
    let plan = read_plan(&tail)?;
    let batches = serde_json::to_value(&plan.batches)?;
    assert_eq!(plan.batches.len(), 6);
    assert!(plan.excluded.is_empty());
    assert!(batches
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .all(|(i, batch)| batch["indices"] == json!([i]) && batch["extended_recording"] == true));
    Ok(())
}

fn streaming_keeps_ready_roots_and_their_children_out_of_speculation() -> Result<()> {
    check_speculative_groups(Some(31))
}

fn check_speculative_groups(independent: Option<usize>) -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let input = tmp.0.join("narrow.ndjson");
    let header = fs::read_to_string(fixture())?;
    let mut export = header.lines().take(7).collect::<Vec<_>>().join("\n");
    export.push('\n');
    // Most remaining axioms depend on baseP and wait for its recorder.
    // The mixed case puts a second root inside the speculative range.
    let last = if independent.is_some() { 127 } else { 241 };
    for i in 3..=last {
        let axiom_type = match independent {
            Some(root) if i == root => 0,
            Some(_) if i >= 123 => 2,
            _ => 1,
        };
        export.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"narrow{i}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{i},\"type\":{axiom_type}}}}}\n"
        ));
        if independent == Some(i) {
            export.push_str(&format!(
                "{{\"const\":{{\"name\":{i},\"us\":[]}},\"ie\":2}}\n"
            ));
        }
    }
    fs::write(&input, export)?;
    let command = |run: &Path| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
            .env("VLEAN_PLAN_WORKERS", "2")
            .env("VLEAN_STREAM_PLAN", "1")
            .arg("plan-fixture")
            .arg(&input)
            .arg(run)
            .args(["--strict", "--rows", "260"]);
        cmd
    };
    let baseline = tmp.0.join("baseline");
    let output = planner_output(&mut command(&baseline))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let plan_json: serde_json::Value =
        serde_json::from_slice(&fs::read(baseline.join("plan.json"))?)?;
    // Either independent root can finish first. Delay the batch providing
    // baseP, regardless of the order observed in the baseline run.
    let first = plan_json["batches"]
        .as_array()
        .unwrap()
        .iter()
        .find(|batch| batch["indices"][0] == 0)
        .unwrap();
    assert!(first["indices"].as_array().unwrap().len() > 1);

    let run = tmp.0.join("stream");
    let output = planner_output(
        command(&run)
            .env("LD_PRELOAD", &shim)
            .env("VLEAN_CERTIFICATE_IO_FAULT", "reorder")
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env(
                "VLEAN_CERTIFICATE_IO_DELAY_KEY",
                first["key"].as_str().unwrap(),
            ),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(tmp.0.join("delayed-recording").is_file());
    let parked = timing(&output.stderr)?["parked_recordings"]
        .as_u64()
        .unwrap();
    assert!((1..=2).contains(&parked), "parked recordings: {parked}");
    let plan = vlean_plan::pipeline::read_plan(&run)?;
    assert!(plan.excluded.is_empty());
    if let Some(root) = independent {
        let base = plan
            .batches
            .iter()
            .position(|batch| batch.indices.contains(&0))
            .unwrap();
        let early = &plan.batches[..base];
        assert!(early
            .iter()
            .any(|batch| batch.indices == [root - 1, 122, 123, 124, 125, 126]));
    } else {
        assert_eq!(plan.batches[0].indices[0], 0);
    }
    assert!(plan.batches.iter().all(|batch| batch.indices.len() > 1));
    let mut covered: Vec<_> = plan
        .batches
        .iter()
        .flat_map(|b| b.indices.iter().copied())
        .collect();
    covered.sort_unstable();
    assert_eq!(covered, (0..last).collect::<Vec<_>>());
    Ok(())
}

fn streaming_waits_for_actual_literal_imports_and_skips_a_base_block() -> Result<()> {
    check_streaming_literal_imports(false)
}

fn proactive_streaming_waits_for_actual_literal_imports() -> Result<()> {
    check_streaming_literal_imports(true)
}

fn check_streaming_literal_imports(proactive: bool) -> Result<()> {
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use vlean_plan::pipeline::read_plan;

    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let input = tmp.0.join("literal.ndjson");
    let mut export = fs::read_to_string(fixture().with_file_name("Step6String.ndjson"))?;
    // The string literal's static reference is String. K's literal rule
    // also opens Char.ofNat and the other primitive package members.
    export.push_str(r#"
{"in":1885,"str":{"pre":0,"str":"greeting"}}
{"def":{"all":[1885],"hints":{"regular":1},"levelParams":[],"name":1885,"safety":"safe","type":7694,"value":8534}}
"#);
    fs::write(&input, &export)?;
    let command = |run: &Path, workers: &str| {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
            .env("VLEAN_PLAN_WORKERS", workers)
            .arg("plan-fixture")
            .arg(&input)
            .arg(run)
            .args(["--strict", "--rows", "5000"]);
        cmd
    };
    let baseline = tmp.0.join("baseline");
    let output = planner_output(command(&baseline, "6").env("VLEAN_STREAM_PLAN", "1"))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let saved: Value = serde_json::from_slice(&fs::read(baseline.join("plan.json"))?)?;
    let key = saved["batches"]
        .as_array()
        .unwrap()
        .iter()
        .find(|batch| batch["units"] == serde_json::json!(["Char.ofNat"]))
        .unwrap()["key"]
        .as_str()
        .unwrap();
    let stream = tmp.0.join("stream");
    let mut streaming = command(&stream, "6");
    if proactive {
        let greeting = read_plan(&baseline)?
            .batches
            .iter()
            .find_map(|batch| {
                batch
                    .units
                    .iter()
                    .position(|name| name == "greeting")
                    .map(|at| batch.indices[at])
            })
            .unwrap();
        let sha = format!("{:x}", Sha256::digest(export.as_bytes()));
        fs::create_dir(&stream)?;
        fs::write(
            stream.join("binding.json"),
            adaptive_binding(10000, 5000, &sha)?,
        )?;
        let hints = tmp.0.join("hints.json");
        fs::write(
            &hints,
            serde_json::to_vec(&json!({
                "export_sha256": sha,
                "admissions": [{"index": greeting, "name": "greeting", "seconds": 50}]
            }))?,
        )?;
        streaming
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", "65000")
            .args(["--rows", "10000", "--ordinary-rows", "5000"])
            .env("VLEAN_RECORDING_HINTS", hints);
    }
    let output = planner_output(
        streaming
            .env("VLEAN_STREAM_PLAN", "1")
            .env("LD_PRELOAD", &shim)
            .env(
                "VLEAN_CERTIFICATE_IO_FAULT",
                if proactive {
                    "reorder"
                } else {
                    "hold-provider"
                },
            )
            .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
            .env("VLEAN_CERTIFICATE_IO_DELAY_KEY", key),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(tmp.0.join("delayed-recording").is_file());
    assert!(
        timing(&output.stderr)?["parked_recordings"]
            .as_u64()
            .unwrap()
            > 0
    );
    let planned = read_plan(&stream)?;
    assert!(planned.excluded.is_empty());
    let provider = planned
        .batches
        .iter()
        .position(|batch| batch.units.iter().any(|name| name == "Char.ofNat"))
        .unwrap();
    let greeting = planned
        .batches
        .iter()
        .position(|batch| batch.units.iter().any(|name| name == "greeting"))
        .unwrap();
    assert!(provider < greeting);
    if proactive {
        let batch = &planned.batches[greeting];
        assert_eq!(batch.units, ["greeting"]);
        assert_eq!(serde_json::to_value(batch)?["extended_recording"], true);
        let char_core = planned
            .manifest
            .batches
            .iter()
            .flatten()
            .find(|entry| entry.name == "Char.ofNat")
            .unwrap()
            .core()?;
        assert!(batch
            .imports
            .iter()
            .any(|import| { vlean_hash::to_u32s(&char_core) == import.core }));
        return Ok(());
    }

    let base = tmp.0.join("base");
    let output = planner_output(command(&base, "1").args(["--first", "9"]))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let base_plan = read_plan(&base)?;
    assert_eq!(
        base_plan
            .manifest
            .batches
            .iter()
            .flatten()
            .filter(
                |entry| ["Nat", "Nat.zero", "Nat.succ", "Nat.rec"].contains(&entry.name.as_str())
            )
            .count(),
        4
    );
    let based = tmp.0.join("based");
    let output = planner_output(
        command(&based, "3")
            .env("VLEAN_STREAM_PLAN", "1")
            .arg("--base")
            .arg(base.join("manifest.json")),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let progress = String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .rfind(|event| event["event"] == "plan_progress")
        .unwrap();
    assert_eq!(progress["units_done"], progress["units_total"]);
    let based = read_plan(&based)?;
    assert!(based.inventory.skipped.iter().any(|name| name == "Nat"));
    assert_eq!(based.manifest.before_root, base_plan.manifest.after_root);
    assert!(based.excluded.is_empty());
    assert!(based
        .batches
        .iter()
        .all(|batch| !batch.indices.contains(&0)));
    Ok(())
}

fn streaming_replays_a_partial_cut() -> Result<()> {
    use vlean_plan::pipeline::read_plan;

    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let run = tmp.0.join("cut");
    let flags = ["--strict", "--rows", "12"];
    let output = planner_output(planner(&run, 3).env("VLEAN_STREAM_PLAN", "1").args(flags))?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let original = read_plan(&run)?;
    let jobs = published_jobs(&output.stdout);
    let cut = *original.pieces.keys().next().unwrap();
    assert_eq!(
        original.batches[cut].indices,
        original.batches[cut + 1].indices
    );
    let output = replay_published_prefix(
        planner(&run, 2).args(flags),
        &fixture(),
        &run,
        &tmp.0,
        &shim,
        &jobs[..=cut],
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let replayed = published_jobs(&output.stdout);
    assert_eq!(replayed[..=cut + 1], jobs[..=cut + 1]);
    let resumed = read_plan(&run)?;
    assert_eq!(
        serde_json::to_value(&original.inventory)?,
        serde_json::to_value(&resumed.inventory)?
    );
    assert!(resumed.assumed.is_empty());
    Ok(())
}

fn streaming_retries_before_independent_work_runs_out() -> Result<()> {
    let tmp = TempDir::new()?;
    let input = tmp.0.join("retries.ndjson");
    let mut export = fs::read_to_string(fixture())?;
    // The first three declarations are baseP, baseProof and polyId.
    // Only polyId needs more than ten rows. All later axioms are independent.
    export.truncate(export.find(r#"{"in":7,"str""#).unwrap());
    for id in 7..=134 {
        export.push_str(&format!(
            "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"other{id}\"}}}}\n\
             {{\"axiom\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":{id},\"type\":0}}}}\n"
        ));
    }
    fs::write(&input, export)?;
    for (name, headroom) in [("fault", "32000"), ("tight", "20300"), ("alone", "12000")] {
        let run = tmp.0.join(name);
        let mut command = Command::new(std::env::current_exe()?);
        command
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", headroom)
            .env("VLEAN_PLAN_WORKERS", "6")
            .env("VLEAN_STREAM_PLAN", "1")
            .arg("plan-fixture")
            .arg(&input)
            .arg(&run)
            .args(["--strict", "--rows", "65"]);
        let unit = if name == "fault" {
            command.env("VLEAN_PLAN_TEST_WORKER_FAULT", "batch:0:kill");
            0
        } else {
            command.env("VLEAN_PLAN_TEST_PROBE_ROWS", "10");
            2
        };
        let output = planner_output(&mut command)?;
        ensure!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let stats = timing(&output.stderr)?;
        if name == "fault" {
            assert_eq!(stats["retries"], 1);
        } else {
            assert_eq!(stats["pooled_extensions"], usize::from(name == "tight"));
        }
        let plan = vlean_plan::pipeline::read_plan(&run)?;
        assert_eq!(plan.inventory.covered.len(), 131);
        let at = plan
            .batches
            .iter()
            .position(|b| b.indices == [unit])
            .unwrap();
        // Allow several pool widths for the failed worker to report and
        // its retry to finish. A starved retry would be at the very end.
        assert!(at < 64, "{name} retry at {at}");
    }
    // The extension needs a bigger lease. Hold the grant until at least
    // five waves of independent jobs have finished on the original lease.
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;
    let run = tmp.0.join("pending-grant");
    let lease = tmp.0.join("lease");
    let publish = |generation: u64, mib: u64| -> Result<()> {
        let next = lease.with_extension("next");
        fs::write(
            &next,
            serde_json::to_vec(&serde_json::json!({
                "generation": generation, "mib": mib, "state": "Granted"
            }))?,
        )?;
        Ok(fs::rename(next, &lease)?)
    };
    publish(1, 10240)?;
    let log = tmp.0.join("elastic.log");
    let mut child = Command::new("timeout")
        .args(["-k", "5", "30"])
        .arg(std::env::current_exe()?)
        .env("VLEAN_PLANNING_LEASE", &lease)
        .env("VLEAN_PLANNING_MAX_MIB", "64000")
        .env("VLEAN_PLAN_WORKERS", "6")
        .env("VLEAN_STREAM_PLAN", "1")
        .env("VLEAN_PLAN_TEST_PROBE_ROWS", "10")
        .arg("plan-fixture")
        .arg(&input)
        .arg(&run)
        .args(["--strict", "--rows", "65"])
        .stdout(Stdio::piped())
        .stderr(fs::File::create(&log)?)
        .spawn()?;
    let mut need = None;
    let mut batches = 0;
    for line in BufReader::new(child.stdout.take().unwrap()).lines() {
        let event: serde_json::Value = serde_json::from_str(&line?)?;
        match event["event"].as_str() {
            Some("plan_lease_need") => need = event["mib"].as_u64(),
            Some("plan_batch") => batches += 1,
            _ => {}
        }
        if batches >= 32 {
            if let Some(mib) = need.take() {
                publish(2, mib)?;
            }
        }
    }
    ensure!(
        child.wait()?.success(),
        "stalled after {batches} batches: {}",
        fs::read_to_string(&log)?
    );
    assert_eq!(timing(&fs::read(log)?)?["pooled_extensions"], 1);
    assert_eq!(
        vlean_plan::pipeline::read_plan(&run)?
            .inventory
            .covered
            .len(),
        131
    );
    Ok(())
}

fn streaming_recovers_stopped_and_killed_dispatches() -> Result<()> {
    let tmp = TempDir::new()?;
    let flags = ["--strict", "--rows", "65"];
    let ordered = tmp.0.join("ordered");
    plan(&ordered, 1, &flags)?;
    let expected = vlean_plan::pipeline::read_plan(&ordered)?;
    let run = tmp.0.join("stream");
    let output = planner_output(
        planner(&run, 4)
            .env("VLEAN_STREAM_PLAN", "1")
            .env("VLEAN_PLAN_TEST_WORKER_FAULT", "batch:0:stop,batch:1:kill")
            .args(flags),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(timing(&output.stderr)?["retries"], 2);
    let recovered = vlean_plan::pipeline::read_plan(&run)?;
    assert_eq!(
        serde_json::to_value(expected.inventory)?,
        serde_json::to_value(recovered.inventory)?
    );
    assert!(recovered.assumed.is_empty());
    let mut indices: Vec<_> = recovered
        .batches
        .iter()
        .flat_map(|b| b.indices.iter().copied())
        .collect();
    indices.sort_unstable();
    assert_eq!(indices, (0..10).collect::<Vec<_>>());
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
            planner(&run, 4)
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

        let resumed = plan(&run, 1, &flags)?;
        let timings = timing(&resumed.stderr)?;
        assert_eq!(timings["attempts"], 0);
        assert!(timings["cache_hits"].as_u64().unwrap() > 0);
        let saved: serde_json::Value = serde_json::from_slice(&fs::read(run.join("plan.json"))?)?;
        assert_eq!(saved["jobs"]["batches"], serde_json::json!(jobs));
        fs::write(
            run.join("binding.json"),
            br#"{"fixture":"different binary"}"#,
        )?;
        let rebound = plan(&run, 1, &flags)?;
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
            stringify!(streaming_offers_a_promoted_child_before_its_provider_is_placed),
            streaming_offers_a_promoted_child_before_its_provider_is_placed,
            true,
        ),
        (
            stringify!(shrinking_and_growing_a_recording_lease_keeps_the_plan),
            shrinking_and_growing_a_recording_lease_keeps_the_plan,
            false,
        ),
        (
            stringify!(recording_completion_order_does_not_change_the_plan),
            recording_completion_order_does_not_change_the_plan,
            false,
        ),
        (
            stringify!(streaming_matches_serial_coverage_after_transitive_refusals),
            streaming_matches_serial_coverage_after_transitive_refusals,
            false,
        ),
        (
            stringify!(streaming_bypasses_a_slow_provider_without_losing_dependencies),
            streaming_bypasses_a_slow_provider_without_losing_dependencies,
            false,
        ),
        (
            stringify!(streaming_refills_the_window_while_the_first_recorder_is_busy),
            streaming_refills_the_window_while_the_first_recorder_is_busy,
            false,
        ),
        (
            stringify!(streaming_soft_outliers_rejoin_coverage_without_extended_recording),
            streaming_soft_outliers_rejoin_coverage_without_extended_recording,
            true,
        ),
        (
            stringify!(streaming_retries_runnable_units_beside_a_blocked_sibling),
            streaming_retries_runnable_units_beside_a_blocked_sibling,
            true,
        ),
        (
            stringify!(streaming_selects_across_blocked_ranges_and_replays_its_prefix),
            streaming_selects_across_blocked_ranges_and_replays_its_prefix,
            false,
        ),
        (
            stringify!(streaming_records_packed_groups_behind_a_narrow_frontier),
            streaming_records_packed_groups_behind_a_narrow_frontier,
            false,
        ),
        (
            stringify!(streaming_starts_ranked_expensive_singletons_before_their_provider),
            streaming_starts_ranked_expensive_singletons_before_their_provider,
            true,
        ),
        (
            stringify!(streaming_keeps_ready_roots_and_their_children_out_of_speculation),
            streaming_keeps_ready_roots_and_their_children_out_of_speculation,
            false,
        ),
        (
            stringify!(streaming_waits_for_actual_literal_imports_and_skips_a_base_block),
            streaming_waits_for_actual_literal_imports_and_skips_a_base_block,
            false,
        ),
        (
            stringify!(proactive_streaming_waits_for_actual_literal_imports),
            proactive_streaming_waits_for_actual_literal_imports,
            true,
        ),
        (
            stringify!(streaming_replays_a_partial_cut),
            streaming_replays_a_partial_cut,
            false,
        ),
        (
            stringify!(streaming_retries_before_independent_work_runs_out),
            streaming_retries_before_independent_work_runs_out,
            true,
        ),
        (
            stringify!(streaming_recovers_stopped_and_killed_dispatches),
            streaming_recovers_stopped_and_killed_dispatches,
            true,
        ),
        (
            stringify!(accepted_recordings_survive_interrupted_publication),
            accepted_recordings_survive_interrupted_publication,
            false,
        ),
        (
            stringify!(batch_plans_match_the_serial_planner),
            batch_plans_match_the_serial_planner,
            false,
        ),
        (
            stringify!(refills_keep_their_plan_across_fork_counts_and_kills),
            refills_keep_their_plan_across_fork_counts_and_kills,
            false,
        ),
        (
            stringify!(stopped_or_killed_recorder_retries_the_batch),
            stopped_or_killed_recorder_retries_the_batch,
            true,
        ),
        (
            stringify!(speculative_deep_unit_does_not_change_selection),
            speculative_deep_unit_does_not_change_selection,
            false,
        ),
        (
            stringify!(cuts_match_serial_planner),
            cuts_match_serial_planner,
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
            stringify!(ordered_probe_escalation_preserves_plan_bytes),
            ordered_probe_escalation_preserves_plan_bytes,
            true,
        ),
        (
            stringify!(explicit_record_limit_still_allows_packing),
            explicit_record_limit_still_allows_packing,
            false,
        ),
        (
            stringify!(unconfirmed_recorder_kill_reports_stage_and_rows),
            unconfirmed_recorder_kill_reports_stage_and_rows,
            true,
        ),
        (
            stringify!(exhausted_exclusive_recording_is_not_a_completed_plan),
            exhausted_exclusive_recording_is_not_a_completed_plan,
            true,
        ),
        (
            stringify!(memory_limited_recording_keeps_serial_certificates),
            memory_limited_recording_keeps_serial_certificates,
            false,
        ),
        (
            stringify!(failed_certificate_cache_keeps_the_published_plan),
            failed_certificate_cache_keeps_the_published_plan,
            false,
        ),
        (
            stringify!(forked_recorders_keep_the_plan_on_a_cache_write_failure),
            forked_recorders_keep_the_plan_on_a_cache_write_failure,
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
