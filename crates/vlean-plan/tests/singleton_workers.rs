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
            outputs.push([
                plan,
                fs::read(run.join("manifest.json"))?,
                output.stdout,
                fs::read(report)?,
            ]);
        }
        let serial = &outputs[0];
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
        let payload = (
            plan,
            fs::read(run.join("manifest.json"))?,
            output.stdout,
            fs::read(report)?,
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
    let plan: vlean_plan::Plan = serde_json::from_slice(&fs::read(run.join("plan.json"))?)?;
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

fn main() -> std::process::ExitCode {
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
