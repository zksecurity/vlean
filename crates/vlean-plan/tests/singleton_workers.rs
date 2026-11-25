use eyre::{ensure, Result};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
    time::{Duration, Instant},
};

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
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

fn planner(run: &Path, workers: usize) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_vlean-plan"));
    let crate_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    command
        .env("VLEAN_PLAN_WORKERS", workers.to_string())
        .arg("plan")
        .arg(crate_dir.join("../../tests/lean/PhaseA.ndjson"))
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

fn worker_seconds(stderr: &[u8]) -> Result<f64> {
    let stderr = std::str::from_utf8(stderr)?;
    let line = stderr
        .lines()
        .find(|line| line.starts_with("{\"event\":\"plan_timing\""))
        .ok_or_else(|| eyre::eyre!("missing planner timing in {stderr}"))?;
    let timing: serde_json::Value = serde_json::from_str(line)?;
    timing["worker_seconds"]["singleton_recording"]
        .as_f64()
        .ok_or_else(|| eyre::eyre!("missing worker time in {timing}"))
}

#[test]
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
        ("cuts", &["--strict", "--rows", "12", "--first", "4"]),
        ("named", &["--strict", "--name", "idProof"]),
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
            let child_time = worker_seconds(&output.stderr)?;
            if workers == 1 {
                assert_eq!(child_time, 0.0, "{name}");
            } else if matches!(name, "default" | "cuts" | "missing" | "record-limit") {
                assert!(child_time > 0.0, "{name}, {workers} workers");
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
fn killed_singleton_worker_prevents_plan_publication() -> Result<()> {
    let tmp = TempDir::new()?;
    let mut stderr = String::new();
    for attempt in 0..3 {
        let run = tmp.0.join(format!("plan-{attempt}"));
        let (killed, output) = signal_worker(&run)?;
        stderr = String::from_utf8(output.stderr)?;
        if output.status.success() {
            // A small fixture can finish while the test is sending the signal.
            continue;
        }
        ensure!(killed, "could not signal a singleton worker: {stderr}");
        assert!(stderr.contains("singleton worker"), "{stderr}");
        assert!(!run.join("plan.json").exists());
        assert!(!run.join("manifest.json").exists());
        return Ok(());
    }
    eyre::bail!("planner completed before a worker failure could be observed: {stderr}")
}
