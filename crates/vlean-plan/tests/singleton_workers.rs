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

fn worker_pids(planner: u32) -> Vec<libc::pid_t> {
    fs::read_to_string(format!("/proc/{planner}/task/{planner}/children"))
        .map(|pids| {
            pids.split_whitespace()
                .filter_map(|pid| pid.parse().ok())
                .collect()
        })
        .unwrap_or_default()
}

fn signal_worker(run: &Path, workers: usize) -> Result<(bool, Output)> {
    let mut child = planner(run, workers)
        .args(["--strict", "--rows", "65"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let start = Instant::now();
    let mut paused = None;
    let mut ready = None;
    let killed = loop {
        let pids = worker_pids(child.id());
        if let Some(&first) = pids.first().filter(|_| paused.is_none()) {
            if unsafe { libc::kill(first, libc::SIGSTOP) } == 0 {
                paused = Some(first);
            }
        }
        if let Some(worker) = paused.filter(|_| pids.len() == workers) {
            // Hold the first required result while another worker records.
            let since = ready.get_or_insert_with(Instant::now);
            if since.elapsed() >= Duration::from_millis(100) {
                break unsafe { libc::kill(worker, libc::SIGKILL) } == 0;
            }
        }
        if child.try_wait().is_ok_and(|status| status.is_some())
            || start.elapsed() > Duration::from_secs(15)
        {
            break false;
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    if !killed {
        if let Some(worker) = paused {
            unsafe { libc::kill(worker, libc::SIGCONT) };
        }
        let _ = child.kill();
    }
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
    for workers in [2, 4, 8] {
        let mut last_stderr = String::new();
        let mut verified = false;
        for attempt in 0..3 {
            let run = tmp.0.join(format!("plan-{workers}-{attempt}"));
            let (killed, output) = signal_worker(&run, workers)?;
            last_stderr = String::from_utf8(output.stderr)?;
            if !last_stderr.contains("Retrying on the serial stack") {
                continue;
            }
            ensure!(
                killed && output.status.success(),
                "serial retry failed: {last_stderr}"
            );
            let stats = timing(last_stderr.as_bytes())?;
            let queue = &stats["singleton_queue"];
            assert_eq!(queue["serial_retries"].as_u64(), Some(1));
            if queue["collected"].as_u64() == Some(0) {
                continue;
            }
            assert_eq!(output.stdout, baseline.stdout);
            for file in ["plan.json", "manifest.json"] {
                assert_eq!(fs::read(run.join(file))?, fs::read(serial.join(file))?);
            }
            verified = true;
            break;
        }
        ensure!(
            verified,
            "{workers} workers: no observed worker failure after recording: {last_stderr}"
        );
    }
    Ok(())
}

fn observe_speculative_crash(command: &mut Command, workers: usize) -> Result<Output> {
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut paused = None;
    let start = Instant::now();
    let crashed = loop {
        // Linux lists children in fork order. With one slot per candidate,
        // the first slot gets baseP and the last slot gets deep.
        let pids = worker_pids(child.id());
        if let Some(&first) = pids.first().filter(|_| paused.is_none()) {
            if unsafe { libc::kill(first, libc::SIGSTOP) } == 0 {
                paused = Some(first);
            }
        }
        if pids.len() == workers && paused.is_some() {
            let deep = pids.last().unwrap();
            if let Ok(stat) = fs::read_to_string(format!("/proc/{deep}/stat")) {
                if let Some((_, fields)) = stat.rsplit_once(") ") {
                    // A retired child stays visible until cleanup. Check
                    // its exit status to distinguish abort from cancellation.
                    let mut fields = fields.split_whitespace();
                    if fields.next() == Some("Z")
                        && fields
                            .nth(48)
                            .and_then(|status| status.parse::<i32>().ok())
                            .is_some_and(|status| {
                                matches!(status & 127, libc::SIGABRT | libc::SIGSEGV)
                            })
                    {
                        break true;
                    }
                }
            }
        }
        if child.try_wait().is_ok_and(|status| status.is_some())
            || start.elapsed() > Duration::from_secs(20)
        {
            break false;
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    if let Some(worker) = paused {
        unsafe { libc::kill(worker, libc::SIGCONT) };
    }
    if !crashed {
        let _ = child.kill();
    }
    let output = child.wait_with_output()?;
    ensure!(
        crashed,
        "speculative deep worker did not reach its crash: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    Ok(output)
}

#[test]
fn speculative_deep_singleton_does_not_change_selection() -> Result<()> {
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
        for workers in [1, 2, 4, 8, 16] {
            let run = tmp.0.join(format!("{value}-{workers}"));
            let mut command = planner_for(&input, &run, workers);
            command
                .args(["--strict", flag, value, "--coverage"])
                .arg(&coverage);
            let candidates = if flag == "--first" { 11 } else { 10 };
            let output = if workers == 16 {
                let mut observed = observe_speculative_crash(&mut command, candidates);
                for _ in 0..2 {
                    if observed.is_ok() {
                        break;
                    }
                    observed = observe_speculative_crash(&mut command, candidates);
                }
                observed?
            } else {
                command.output()?
            };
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
                    assert_eq!(queue["discarded_faults"].as_u64(), Some(1), "{timing}");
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

#[test]
fn one_chunk_matches_the_pre_chunking_plan_bytes() -> Result<()> {
    let tmp = TempDir::new()?;
    let legacy = include_bytes!("data/phase-a-legacy-plan.json");
    let manifest =
        serde_json::to_vec(&serde_json::from_slice::<vlean_plan::Plan>(legacy)?.manifest)?;
    for chunk_rows in ["0", "1000"] {
        let run = tmp.0.join(chunk_rows);
        let report = run.join("report.json");
        let output = plan(
            &run,
            1,
            &[
                "--strict",
                "--rows",
                "65",
                "--chunk-rows",
                chunk_rows,
                "--report",
                report.to_str().unwrap(),
            ],
        )?;
        assert_eq!(fs::read(run.join("plan.json"))?, legacy);
        assert_eq!(fs::read(run.join("manifest.json"))?, manifest);
        assert_eq!(
            output.stdout,
            include_bytes!("data/phase-a-legacy-stdout.json")
        );
        assert_eq!(
            fs::read(report)?,
            br#"{"excluded":[],"pieces":{},"prunes":{}}"#
        );
    }
    Ok(())
}

#[test]
fn chunked_packing_matches_at_all_worker_counts() -> Result<()> {
    if !parallel_supported()? {
        return Ok(());
    }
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

#[test]
fn lost_packing_worker_prevents_publication() -> Result<()> {
    if !parallel_supported()? {
        return Ok(());
    }
    let tmp = TempDir::new()?;
    for attempt in 0..3 {
        let run = tmp.0.join(attempt.to_string());
        let mut child = planner(&run, 2)
            .args(["--strict", "--rows", "65", "--chunk-rows", "100"])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let start = Instant::now();
        let mut singleton_pids = std::collections::HashSet::new();
        let killed = loop {
            let pids = worker_pids(child.id());
            if !pids.is_empty() {
                if !singleton_pids.is_empty()
                    && pids.iter().all(|pid| !singleton_pids.contains(pid))
                {
                    if unsafe { libc::kill(pids[0], libc::SIGKILL) } == 0 {
                        break true;
                    }
                }
                singleton_pids.extend(pids);
            }
            if child.try_wait()?.is_some() || start.elapsed() > Duration::from_secs(10) {
                let _ = child.kill();
                break false;
            }
            std::thread::sleep(Duration::from_micros(500));
        };
        let output = child.wait_with_output()?;
        let stderr = std::str::from_utf8(&output.stderr)?;
        if killed && !output.status.success() {
            assert!(
                stderr.contains("packing worker") && stderr.contains("packing chunk"),
                "{stderr}"
            );
            assert!(!run.join("plan.json").exists());
            assert!(!run.join("manifest.json").exists());
            return Ok(());
        }
    }
    eyre::bail!("planner finished before the test could kill a packing worker")
}

#[test]
fn coordinator_cuts_leave_packing_free_to_fork() -> Result<()> {
    if !parallel_supported()? {
        return Ok(());
    }
    let tmp = TempDir::new()?;
    let serial = tmp.0.join("serial");
    let parallel = tmp.0.join("parallel");
    let flags = ["--strict", "--rows", "12", "--chunk-rows", "6"];
    let baseline = plan(&serial, 1, &flags)?;
    let output = planner(&parallel, 4)
        .env("RAYON_NUM_THREADS", "8")
        .args(flags)
        .output()?;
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
