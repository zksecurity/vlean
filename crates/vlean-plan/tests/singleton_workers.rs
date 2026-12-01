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
            "vlean-singletons-{}-{}",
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

fn timing(stderr: &[u8]) -> Result<serde_json::Value> {
    let stderr = std::str::from_utf8(stderr)?;
    let line = stderr
        .lines()
        .find(|line| line.starts_with("{\"event\":\"plan_timing\""))
        .ok_or_else(|| eyre::eyre!("missing planner timing in {stderr}"))?;
    Ok(serde_json::from_str(line)?)
}

fn singleton_plans_match_the_serial_planner() -> Result<()> {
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
            let child_time = timing["worker_seconds"]["singleton_recording"]
                .as_f64()
                .unwrap();
            let width = timing["singleton_queue"]["max_in_flight"].as_u64().unwrap();
            if workers == 1 {
                assert_eq!(child_time, 0.0, "{name}");
            } else {
                assert!(
                    child_time > 0.0 && width > 1,
                    "{name}, {workers} workers: {timing}"
                );
            }
            if name == "missing" {
                assert!(std::str::from_utf8(&fs::read(run.join("plan.json"))?)?
                    .contains("dependency: "));
            }
            let plan = fs::read(run.join("plan.json"))?;
            if name == "record-limit" {
                assert!(std::str::from_utf8(&plan)?.contains(
                    "whole derivation of idProof exceeded the recording limit of 5 rule rows"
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
    assert_eq!(times["ordinary_certificates"]["kept"], ordinary.len());
    assert_eq!(times["ordinary_certificates"]["missing"], 0);
    assert_eq!(
        times["ordinary_certificates"]["bytes"],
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
            false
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

fn declined_selection_pool_keeps_serial_certificates() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let run = tmp.0.join("low-memory");
    let flags = ["--strict", "--rows", "65", "--chunk-rows", "45"];
    let baseline = plan(&serial, 1, &flags)?;
    let planner = planner(&run, 4);
    let shim = certificate_io_fixture(&tmp.0)?;
    let abandoned = Path::new("packing/0/0/certificate.partial-1");
    let staging = if shim.is_some() {
        tmp.0.join(abandoned)
    } else {
        run.join("certificates").join(abandoned)
    };
    fs::create_dir_all(staging.parent().unwrap())?;
    fs::write(staging, b"abandoned")?;
    let mut command = Command::new("systemd-run");
    command
        .args([
            "--scope",
            "-q",
            "-p",
            "MemoryMax=384M",
            "-p",
            "MemorySwapMax=0",
        ])
        .env_remove("VLEAN_PLAN_TEST_HEADROOM_MIB")
        .env("VLEAN_PLAN_WORKERS", "4");
    if let Some(shim) = &shim {
        command
            .arg("env")
            .arg(format!("LD_PRELOAD={}", shim.display()))
            .arg("VLEAN_CERTIFICATE_IO_FAULT=selection-fallback")
            .arg(format!("VLEAN_CERTIFICATE_IO_MARKERS={}", tmp.0.display()))
            .arg(format!("VLEAN_CERTIFICATE_IO_RUN={}", run.display()));
    }
    command
        .arg(planner.get_program())
        .args(planner.get_args())
        .args(flags);
    let output = planner_output(&mut command)?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(
        output.status.success()
            && stderr.contains("selection workers requested 4, using 1: available memory"),
        "{stderr}"
    );
    let timings = timing(&output.stderr)?;
    assert_eq!(timings["singleton_queue"]["workers"], 0);
    assert_eq!(timings["packing_chunks"]["workers"], 0);
    assert_eq!(output.stdout, baseline.stdout);
    let bytes = fs::read(run.join("plan.json"))?;
    assert_eq!(bytes, fs::read(serial.join("plan.json"))?);
    assert_eq!(
        fs::read(run.join("manifest.json"))?,
        fs::read(serial.join("manifest.json"))?
    );
    let plan = vlean_plan::pipeline::read_plan(&run)?;
    ensure!(
        certificate_bytes(&run, &plan)? == certificate_bytes(&serial, &plan)?,
        "declined selection pool changed certificate bytes"
    );
    if shim.is_some() {
        assert!(tmp.0.join("staging-seeded").exists());
        assert!(tmp.0.join("staging-cleared-at-reload").exists());
    }
    assert!(!run.join("certificates").join(abandoned).exists());
    Ok(())
}

fn stopped_or_killed_singleton_worker_retries_serially() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65"];
    let baseline = plan(&serial, 1, &flags)?;
    for signal in ["stop", "kill"] {
        let run = tmp.0.join(signal);
        let output = planner_output(planner(&run, 4).args(flags).env(
            "VLEAN_PLAN_TEST_WORKER_FAULT",
            format!("selection:0:{signal}"),
        ))?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(
            output.status.success() && stderr.contains("Retrying on the serial stack"),
            "{stderr}"
        );
        assert_eq!(
            timing(&output.stderr)?["singleton_queue"]["serial_retries"],
            1
        );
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

fn speculative_deep_singleton_does_not_change_selection() -> Result<()> {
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
            let candidates = if flag == "--first" { 11 } else { 10 };
            let output = planner_output(&mut command)?;
            let stderr = std::str::from_utf8(&output.stderr)?;
            ensure!(
                output.status.success(),
                "{flag} with {workers} workers: {stderr}"
            );
            assert!(!stderr.contains("Retrying on the serial stack"), "{stderr}");
            if workers > 1 {
                let timing = timing(&output.stderr)?;
                assert!(
                    timing["worker_seconds"]["singleton_recording"]
                        .as_f64()
                        .unwrap()
                        > 0.0
                );
                if workers == 16 {
                    let queue = &timing["singleton_queue"];
                    // Every candidate fits in the initial pool, including deep.
                    let dispatched = candidates as u64;
                    assert_eq!(queue["dispatched"].as_u64(), Some(dispatched), "{timing}");
                    assert_eq!(
                        queue["discarded"].as_u64(),
                        Some(dispatched - 9),
                        "{timing}"
                    );
                    assert!(queue["discarded"].as_u64().unwrap() >= 1, "{timing}");
                }
                assert!(
                    timing["singleton_queue"]["max_in_flight"].as_u64().unwrap() > 1,
                    "{timing}"
                );
            }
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

fn chunked_packing_matches_at_all_worker_counts() -> Result<()> {
    let tmp = TempDir::new()?;
    let mut baseline = None;
    for workers in [1, 2, 4, 8, 16] {
        let run = tmp.0.join(workers.to_string());
        let report = run.join("report.json");
        let output = plan(
            &run,
            workers,
            &[
                "--strict",
                "--rows",
                "65",
                "--chunk-rows",
                "45",
                "--report",
                report.to_str().unwrap(),
            ],
        )?;
        let timing = timing(&output.stderr)?;
        let pack = &timing["packing_chunks"];
        assert!(pack["chunks"].as_array().unwrap().len() > 1, "{timing}");
        if workers > 1 {
            assert!(pack["workers"].as_u64().unwrap() > 1, "{timing}");
        } else {
            assert_eq!(pack["workers"].as_u64(), Some(0), "{timing}");
        }
        let plan = fs::read(run.join("plan.json"))?;
        let plan_json: serde_json::Value = serde_json::from_slice(&plan)?;
        assert_eq!(plan_json["chunk_rows"].as_u64(), Some(45));
        let legacy: vlean_plan::Plan =
            serde_json::from_slice(include_bytes!("data/phase-a-legacy-plan.json"))?;
        let root = serde_json::to_value(legacy.manifest.after_root)?;
        assert_ne!(plan_json["manifest"]["after_root"], root);
        if workers > 1 {
            let singleton = &timing["singleton_certificates"];
            assert_eq!(singleton["coordinator_recordings"], 0);
            assert!(singleton["worker_recordings"].as_u64().unwrap() > 0);
        }
        let persisted = certificate_bytes(&run, &vlean_plan::pipeline::read_plan(&run)?)?;
        let payload = (
            plan,
            fs::read(run.join("manifest.json"))?,
            output.stdout,
            fs::read(report)?,
            persisted,
        );
        if let Some(previous) = &baseline {
            ensure!(
                &payload == previous,
                "chunked plan changed with {workers} workers"
            );
        } else {
            baseline = Some(payload);
        }
    }
    Ok(())
}

fn failed_certificate_cache_keeps_the_published_plan() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("blocked");
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65", "--chunk-rows", "100"];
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
    assert!(timing(&output.stderr)?["ordinary_certificates"].is_null());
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

fn declined_singleton_certificate_pool_keeps_serial_certificates() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65", "--chunk-rows", "45"];
    let baseline = plan(&serial, 1, &flags)?;
    let expected_plan = fs::read(serial.join("plan.json"))?;
    let decoded = vlean_plan::pipeline::read_plan(&serial)?;
    let expected = certificate_bytes(&serial, &decoded)?;
    let host_memory = tmp.0.join("meminfo");
    fs::write(
        &host_memory,
        b"MemTotal: 33554432 kB\nMemAvailable: 33554432 kB\n",
    )?;
    fs::write(tmp.0.join("available"), b"MemAvailable: 0 kB\n")?;

    for (fault, diagnostic) in [
        (
            "unmeasured-export",
            "using 0: cannot measure private export memory",
        ),
        (
            "unreadable-headroom",
            "using 0: cannot read memory headroom",
        ),
        ("no-headroom", "using 0: available memory"),
        (
            "cannot-check-threads",
            "using 0: cannot verify a single-threaded coordinator",
        ),
        (
            "cannot-start-pool",
            "cannot start singleton certificate workers",
        ),
    ] {
        let run = tmp.0.join(fault);
        let output = planner_output(
            planner(&run, 2)
                .args(flags)
                .env_remove("VLEAN_PLAN_TEST_HEADROOM_MIB")
                .env("LD_PRELOAD", &shim)
                .env("VLEAN_CERTIFICATE_IO_FAULT", fault)
                .env("VLEAN_CERTIFICATE_IO_MARKERS", &tmp.0)
                .env("VLEAN_CERTIFICATE_IO_HOST_MEMORY", &host_memory),
        )?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{fault}: {stderr}");
        assert!(stderr.contains(diagnostic), "{stderr}");
        let timings = timing(&output.stderr)?;
        assert_eq!(timings["singleton_queue"]["workers"], 2);
        let singleton = &timings["singleton_certificates"];
        assert_eq!(singleton["worker_recordings"], 0);
        assert!(singleton["coordinator_recordings"].as_u64().unwrap() > 0);
        assert_eq!(output.stdout, baseline.stdout);
        assert_eq!(fs::read(run.join("plan.json"))?, expected_plan);
        assert!(certificate_bytes(&run, &decoded)? == expected);
    }
    Ok(())
}

fn forked_certificate_writers_recover_from_io_failure_and_stop() -> Result<()> {
    let tmp = TempDir::new()?;
    let Some(shim) = certificate_io_fixture(&tmp.0)? else {
        return Ok(());
    };
    let flags = ["--strict", "--rows", "65", "--chunk-rows", "45"];
    let serial = tmp.0.join("serial");
    let baseline = plan(&serial, 1, &flags)?;
    let decoded = vlean_plan::pipeline::read_plan(&serial)?;
    let expected = certificate_bytes(&serial, &decoded)?;

    for fault in ["space", "stop", "singleton-stop"] {
        let run = tmp.0.join(fault);
        let markers = tmp.0.join(format!("{fault}-markers"));
        fs::create_dir(&markers)?;
        let output = planner_output(
            planner(&run, 2)
                .args(flags)
                .env("LD_PRELOAD", &shim)
                .env("VLEAN_CERTIFICATE_IO_FAULT", fault)
                .env("VLEAN_CERTIFICATE_IO_MARKERS", &markers),
        )?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{fault}: {stderr}");
        let timing = timing(&output.stderr)?;
        assert_eq!(timing["packing_chunks"]["workers"], 2, "{stderr}");
        assert_eq!(output.stdout, baseline.stdout);
        for file in ["plan.json", "manifest.json"] {
            assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
        }
        assert!(!run.join("certificates/packing").exists());
        match fault {
            "space" => {
                assert!(markers.join("failure-latched").exists(), "{stderr}");
                assert!(markers.join("in-flight-write").exists(), "{stderr}");
                assert!(!markers.join("late-write").exists(), "{stderr}");
                assert_eq!(
                    stderr
                        .matches("stopped saving planned certificates:")
                        .count(),
                    1
                );
                assert_eq!(timing["ordinary_certificates"]["kept"], 1);
                assert_eq!(timing["singleton_certificates"]["worker_recordings"], 0);
            }
            "stop" => {
                assert!(markers.join("staged").exists(), "{stderr}");
                assert_eq!(timing["packing_chunks"]["coordinator_retries"], 1);
                assert!(certificate_bytes(&run, &decoded)? == expected);
            }
            "singleton-stop" => {
                assert!(markers.join("staged").exists(), "{stderr}");
                assert!(
                    stderr.contains("singleton certificate 0 unavailable"),
                    "{stderr}"
                );
                assert_eq!(
                    timing["singleton_certificates"]["coordinator_recordings"],
                    0
                );
                assert_eq!(timing["ordinary_certificates"]["missing"], 1);
            }
            _ => unreachable!(),
        }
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
    let proposed = ["--strict", "--rows", "48"];
    plan(&reference, 1, &proposed)?;
    plan(&run, 1, &["--strict", "--rows", "65"])?;
    let plan_bytes = fs::read(run.join("plan.json"))?;
    let manifest_bytes = fs::read(run.join("manifest.json"))?;
    let previous = vlean_plan::pipeline::read_plan(&run)?;
    let certificates = certificate_bytes(&run, &previous)?;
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
    assert!(certificate_bytes(&run, &previous)? == certificates);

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
    assert!(
        timing(&retried.stderr)?["ordinary_certificates"]["missing"]
            .as_u64()
            .unwrap()
            > 0
    );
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
    assert!(timing(&output.stderr)?["ordinary_certificates"].is_null());
    Ok(())
}

fn honest_packing_workers_keep_canonical_export_order() -> Result<()> {
    let tmp = TempDir::new()?;
    let run = tmp.0.join("nonmonotone");
    let serial = tmp.0.join("serial");
    let flags = ["--first", "90", "--chunk-rows", "21000"];
    let output = planner_output(
        nat_planner(&run, 4, "7000")
            .env("VLEAN_PLAN_TEST_HEADROOM_MIB", "32000")
            .args(flags),
    )?;
    ensure!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let timing = timing(&output.stderr)?;
    ensure!(
        timing["packing_chunks"]["workers"].as_u64().unwrap() > 1,
        "no packing pool started for the nonmonotone group fixture\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(timing["packing_chunks"]["coordinator_retries"], 0);
    let plan: vlean_plan::Plan = vlean_plan::pipeline::read_plan(&run)?;
    assert!(plan
        .batches
        .iter()
        .all(|batch| batch.indices.windows(2).all(|pair| pair[0] < pair[1])));
    let baseline = planner_output(nat_planner(&serial, 1, "7000").args(flags))?;
    ensure!(
        baseline.status.success(),
        "{}",
        String::from_utf8_lossy(&baseline.stderr)
    );
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
    }
    let kept = certificate_bytes(&run, &plan)?;
    let serial_plan = vlean_plan::pipeline::read_plan(&serial)?;
    ensure!(
        kept == certificate_bytes(&serial, &serial_plan)?,
        "packing changed certificate bytes"
    );
    let input = nat_fixture();
    let packed = common::ordinary_certificates(&run, &plan)?
        .into_iter()
        .zip(kept)
        .filter(|((index, _), _)| plan.batches[*index].indices.len() > 1);
    let mut checked = 0;
    for ((index, path), bytes) in packed {
        check_fresh_certificate(&input, &run, index, &path, &bytes)?;
        checked += 1;
    }
    assert!(checked > 0, "expected an ordinary packed batch");
    Ok(())
}

fn failed_packing_worker_retries_the_chunk() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let flags = ["--strict", "--rows", "65", "--chunk-rows", "100"];
    let baseline = plan(&serial, 1, &flags)?;
    for fault in ["kill", "stop", "malformed"] {
        let run = tmp.0.join(fault);
        let output = planner_output(
            planner(&run, 2)
                .args(flags)
                .env("VLEAN_PLAN_TEST_WORKER_FAULT", format!("packing:0:{fault}")),
        )?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        ensure!(output.status.success(), "{stderr}");
        assert!(
            stderr.contains("packing chunk 0") && stderr.contains("Retrying in the coordinator"),
            "{stderr}"
        );
        assert_eq!(
            timing(&output.stderr)?["packing_chunks"]["coordinator_retries"],
            1
        );
        assert_eq!(output.stdout, baseline.stdout);
        for file in ["plan.json", "manifest.json"] {
            assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
        }
        let certificate_files = |dir: &Path| -> Result<Vec<Vec<u8>>> {
            let plan = vlean_plan::pipeline::read_plan(dir)?;
            certificate_bytes(dir, &plan)
        };
        assert_eq!(certificate_files(&run)?, certificate_files(&serial)?);
    }
    Ok(())
}

fn cut_workers_leave_packing_free_to_fork() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let parallel = tmp.0.join("parallel");
    let flags = ["--strict", "--rows", "12", "--chunk-rows", "6"];
    let baseline = plan(&serial, 1, &flags)?;
    let output = planner_output(planner(&parallel, 4).args(flags))?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(output.status.success(), "{stderr}");
    let timing = timing(&output.stderr)?;
    assert!(
        timing["seconds"]["oversized_cuts"].as_f64().unwrap() > 0.0,
        "{timing}"
    );
    assert!(
        timing["packing_chunks"]["workers"].as_u64().unwrap() > 1,
        "{stderr}"
    );
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(parallel.join(file))?, fs::read(serial.join(file))?);
    }
    Ok(())
}

fn nat_fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NatArithmetic.ndjson")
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
    for label in ["phase-a", "mixed", "nat"] {
        let mut baseline = None;
        for count in [1, 2, 4, 8, 16, 0] {
            let run = tmp.0.join(format!("cuts-{label}-{count}"));
            let mut command = if label == "nat" {
                let mut command = nat_planner(&run, count, "2000");
                command.args(["--first", "90", "--chunk-rows", "0"]);
                command
            } else {
                let mut command = planner(&run, count);
                let chunk = if label == "mixed" { "6" } else { "0" };
                command.args(["--strict", "--rows", "12", "--chunk-rows", chunk]);
                command
            };
            if count == 0 {
                command.env_remove("VLEAN_PLAN_WORKERS");
            }
            let output = planner_output(
                command
                    .env("RAYON_NUM_THREADS", "1")
                    .arg("--report")
                    .arg(run.join("report.json")),
            )?;
            ensure!(
                output.status.success(),
                "{label}, {count}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            let times = timing(&output.stderr)?;
            assert_eq!(
                times["oversized_cut_queue"]["serial_retries"], 0,
                "{label}, {count}"
            );
            if count > 1 {
                // NatArithmetic can exceed a small cgroup when all eligible
                // speculative cuts run together. Keep its real memory limit
                // and require parallel recording. PhaseA exercises worker
                // cuts even when NatArithmetic has to run its cuts inline.
                let queue = if label == "nat" {
                    "singleton_queue"
                } else {
                    "oversized_cut_queue"
                };
                if label == "nat" && times["singleton_queue"]["workers"] == 0 {
                    writeln!(
                        io::stderr().lock(),
                        "{label}, {count}: memory prevented worker coverage"
                    )?;
                } else {
                    assert!(
                        times[queue]["used"].as_u64().unwrap() > 0,
                        "{label}, {count}: {}",
                        String::from_utf8_lossy(&output.stderr)
                    );
                }
            }
            let artifacts = plan_artifacts(&run, output)?;
            if let Some(serial) = &baseline {
                for ((actual, expected), file) in artifacts.iter().zip(serial).zip([
                    "plan.json",
                    "manifest.json",
                    "stdout",
                    "report.json",
                ]) {
                    ensure!(actual == expected, "{label}, {count} changed {file}");
                }
            } else {
                baseline = Some(artifacts);
            }
        }
    }
    Ok(())
}

fn killed_cut_worker_retries_only_the_cut() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let run = tmp.0.join("retry");
    let flags = ["--strict", "--rows", "12", "--chunk-rows", "0"];
    let baseline = plan(&serial, 1, &flags)?;
    let output = planner_output(
        planner(&run, 4)
            .args(flags)
            .env("VLEAN_PLAN_TEST_WORKER_FAULT", "selection:5:kill"),
    )?;
    let stderr = std::str::from_utf8(&output.stderr)?;
    ensure!(output.status.success(), "{stderr}");
    assert!(
        stderr.contains("Retrying the cut in the coordinator"),
        "{stderr}"
    );
    let times = timing(&output.stderr)?;
    assert_eq!(times["oversized_cut_queue"]["serial_retries"], 1);
    assert_eq!(times["singleton_queue"]["serial_retries"], 0);
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
    }
    Ok(())
}

fn speculative_cut_of_an_excluded_unit_is_discarded() -> Result<()> {
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let parallel = tmp.0.join("parallel");
    let flags = [
        "--strict",
        "--rows",
        "12",
        "--chunk-rows",
        "0",
        "--failed-unit",
        "baseP",
    ];
    let baseline = plan(&serial, 1, &flags)?;
    let output = plan(&parallel, 16, &flags)?;
    let times = timing(&output.stderr)?;
    let cuts = &times["oversized_cut_queue"];
    assert!(cuts["used"].as_u64().unwrap() > 0, "{cuts}");
    assert!(cuts["discarded"].as_u64().unwrap() > 0, "{cuts}");
    assert_eq!(cuts["serial_retries"], 0, "{cuts}");
    assert_eq!(output.stdout, baseline.stdout);
    for file in ["plan.json", "manifest.json"] {
        assert_eq!(fs::read(parallel.join(file))?, fs::read(serial.join(file))?);
    }
    Ok(())
}

fn stack_limit_and_environment_leave_planning_outcomes_unchanged() -> Result<()> {
    use std::os::unix::{ffi::OsStringExt, process::ExitStatusExt};

    let tmp = TempDir::new()?;
    let flags = ["--strict"];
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
    assert!(
        timing(&output.stderr)?["singleton_queue"]["used"]
            .as_u64()
            .unwrap()
            > 0
    );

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
        assert_eq!(
            output.status.signal(),
            Some(libc::SIGABRT),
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
            stringify!(singleton_plans_match_the_serial_planner),
            singleton_plans_match_the_serial_planner,
            false,
        ),
        (
            stringify!(stopped_or_killed_singleton_worker_retries_serially),
            stopped_or_killed_singleton_worker_retries_serially,
            true,
        ),
        (
            stringify!(speculative_deep_singleton_does_not_change_selection),
            speculative_deep_singleton_does_not_change_selection,
            false,
        ),
        (
            stringify!(chunked_packing_matches_at_all_worker_counts),
            chunked_packing_matches_at_all_worker_counts,
            false,
        ),
        (
            stringify!(honest_packing_workers_keep_canonical_export_order),
            honest_packing_workers_keep_canonical_export_order,
            false,
        ),
        (
            stringify!(failed_packing_worker_retries_the_chunk),
            failed_packing_worker_retries_the_chunk,
            true,
        ),
        (
            stringify!(cut_workers_leave_packing_free_to_fork),
            cut_workers_leave_packing_free_to_fork,
            false,
        ),
        (
            stringify!(cuts_match_serial_planner),
            cuts_match_serial_planner,
            false,
        ),
        (
            stringify!(killed_cut_worker_retries_only_the_cut),
            killed_cut_worker_retries_only_the_cut,
            true,
        ),
        (
            stringify!(speculative_cut_of_an_excluded_unit_is_discarded),
            speculative_cut_of_an_excluded_unit_is_discarded,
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
            stringify!(declined_selection_pool_keeps_serial_certificates),
            declined_selection_pool_keeps_serial_certificates,
            false,
        ),
        (
            stringify!(failed_certificate_cache_keeps_the_published_plan),
            failed_certificate_cache_keeps_the_published_plan,
            false,
        ),
        (
            stringify!(declined_singleton_certificate_pool_keeps_serial_certificates),
            declined_singleton_certificate_pool_keeps_serial_certificates,
            false,
        ),
        (
            stringify!(forked_certificate_writers_recover_from_io_failure_and_stop),
            forked_certificate_writers_recover_from_io_failure_and_stop,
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
