use eyre::{ensure, Result};
use std::{
    fs,
    io::{self, BufWriter, Write},
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
    time::{Duration, Instant},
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
    let mut command = Command::new(env!("CARGO_BIN_EXE_vlean-plan"));
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    command
        .env("VLEAN_PLAN_WORKERS", workers.to_string())
        .arg("plan")
        .arg(input)
        .arg(run)
        .arg("--coverage")
        .arg(crate_dir.join("tests/data/phase-a.ndjson"));
    command
}

fn plan(run: &Path, workers: usize, flags: &[&str]) -> Result<Output> {
    let output = planner(run, workers).args(flags).output()?;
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

fn parallel_supported() -> Result<bool> {
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    if unsafe { libc::getrlimit(libc::RLIMIT_STACK, &mut limit) } != 0 {
        return Err(io::Error::last_os_error().into());
    }
    let supported = limit.rlim_max >= 128 << 20;
    if !supported {
        writeln!(
            io::stderr().lock(),
            "skipping parallel singleton test: hard stack limit below 128 MiB"
        )?;
    }
    Ok(supported)
}

#[test]
fn singleton_plans_match_the_serial_planner() -> Result<()> {
    if !parallel_supported()? {
        return Ok(());
    }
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
            let width = timing["singleton_windows"]["max_width"].as_u64().unwrap();
            if workers == 1 {
                assert_eq!(child_time, 0.0, "{name}");
            } else {
                assert!(
                    child_time > 0.0 && width > 1,
                    "{name}, {workers} workers: {timing}"
                );
            }
            if name == "missing" {
                assert!(
                    std::str::from_utf8(&output.stderr)?.contains("missing selected prerequisites")
                );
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

fn signal_worker(run: &Path) -> Result<(bool, Output)> {
    let mut child = planner(run, 2)
        .args(["--strict", "--rows", "65"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let pid = child.id();
    let children = format!("/proc/{pid}/task/{pid}/children");
    let start = Instant::now();
    let killed = loop {
        if let Ok(pids) = fs::read_to_string(&children) {
            if let Some(worker) = pids.split_whitespace().next() {
                let worker = worker.parse::<libc::pid_t>()?;
                if unsafe { libc::kill(worker, libc::SIGKILL) } == 0 {
                    break true;
                }
            }
        }
        if child.try_wait()?.is_some() || start.elapsed() > Duration::from_secs(15) {
            let _ = child.kill();
            break false;
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    Ok((killed, child.wait_with_output()?))
}

#[test]
fn killed_singleton_worker_replays_serially_before_publishing() -> Result<()> {
    if !parallel_supported()? {
        return Ok(());
    }
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let baseline = plan(&serial, 1, &["--strict", "--rows", "65"])?;
    let mut stderr = String::new();
    for attempt in 0..3 {
        let run = tmp.0.join(format!("plan-{attempt}"));
        let (killed, output) = signal_worker(&run)?;
        stderr = String::from_utf8(output.stderr)?;
        if !stderr.contains("Retrying on the serial stack") {
            // The fixture can finish processing the worker before the signal.
            continue;
        }
        ensure!(
            killed && output.status.success(),
            "serial retry failed: {stderr}"
        );
        assert!(stderr.contains("singleton worker"), "{stderr}");
        assert_eq!(output.stdout, baseline.stdout);
        for file in ["plan.json", "manifest.json"] {
            assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
        }
        return Ok(());
    }
    eyre::bail!("planner completed before a worker failure could be observed: {stderr}")
}

#[test]
fn skipped_deep_singleton_is_never_sent_to_a_worker() -> Result<()> {
    if !parallel_supported()? {
        return Ok(());
    }
    let tmp = TempDir::new()?;
    let input = tmp.0.join("deep.ndjson");
    let coverage = tmp.0.join("coverage.ndjson");
    fs::copy(fixture(), &input)?;
    let mut export = BufWriter::new(fs::OpenOptions::new().append(true).open(&input)?);
    // Append deep : baseP := idProof baseP (... baseProof) using the
    // existing PhaseA name and expression IDs.
    writeln!(export, r#"{{"in":16,"str":{{"pre":0,"str":"deep"}}}}"#)?;
    writeln!(export, r#"{{"const":{{"name":10,"us":[]}},"ie":23}}"#)?;
    writeln!(export, r#"{{"app":{{"arg":1,"fn":23}},"ie":24}}"#)?;
    let mut value = 19;
    for id in 25..300_025 {
        writeln!(export, r#"{{"app":{{"arg":{value},"fn":24}},"ie":{id}}}"#)?;
        value = id;
    }
    writeln!(
        export,
        r#"{{"thm":{{"all":[16],"levelParams":[],"name":16,"type":1,"value":{value}}}}}"#
    )?;
    export.flush()?;
    fs::write(
        &coverage,
        concat!(
            r#"{"name":"deep","members":["deep"],"class":"ok","rule_rows":10,"store_rows":{"expressions":10}}"#,
            "\n"
        ),
    )?;
    for (flag, value, reason) in [
        ("--failed-unit", "idProof", "dependency"),
        ("--first", "9", "outside selection"),
    ] {
        let mut baseline = None;
        for workers in [1, 2, 4, 8] {
            let run = tmp.0.join(format!("{value}-{workers}"));
            let output = planner_for(&input, &run, workers)
                .args(["--strict", flag, value, "--coverage"])
                .arg(&coverage)
                .output()?;
            let stderr = std::str::from_utf8(&output.stderr)?;
            ensure!(
                output.status.success(),
                "{flag} with {workers} workers: {stderr}"
            );
            assert!(!stderr.contains("Retrying on the serial stack"), "{stderr}");
            if workers > 1 {
                let timing = timing(&output.stderr)?;
                assert_eq!(timing["singleton_windows"]["requests"].as_u64(), Some(9));
                assert!(
                    timing["singleton_windows"]["max_width"].as_u64().unwrap() > 1,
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
