use eyre::{bail, Result};
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    process::Command,
};
use vlean_gpu_plan::{
    plan, plan_stream, plan_stream_interruptible, AcceptedBatch, Budget, Certificates, Plan, STACK,
};
use vlean_record::Recorder;

const BUDGET: Budget = Budget {
    device_mib: 8192,
    host_mib: 16384,
};

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean")
        .join(name)
}

/// Run on a planner stack with a directory and a registry of `PhaseA` with several batches.
fn with_registry(
    name: &str,
    run: impl FnOnce(&Path, &Path, &Path) -> Result<()> + Send + 'static,
) -> Result<()> {
    let dir = std::env::temp_dir().join(format!("vlean-gpu-stream-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let temp = Scratch(dir);
            let (export, registry) = (fixture("PhaseA.ndjson"), temp.0.join("a.vreg"));
            let (recorder, _) = Recorder::load(File::open(&export)?)?;
            recorder.export_partitioned(&registry, 2, 3, u64::MAX)?;
            run(&temp.0, &registry, &export)
        })?
        .join()
        .unwrap()
}

#[test]
fn batches_arrive_before_the_seal_and_match_the_finished_plan() -> Result<()> {
    with_registry("match", |temp, registry, export| {
        let whole = temp.join("whole");
        plan(registry, export, &whole, BUDGET)?;
        for mode in [Certificates::Persist, Certificates::Memory] {
            let dir = temp.join(format!("{mode:?}"));
            let mut seen = Vec::new();
            let plan = plan_stream(registry, export, &dir, BUDGET, mode, |accepted| {
                assert_eq!(accepted.index, seen.len());
                assert_eq!(accepted.budget, BUDGET);
                assert!(Plan::load(&dir).is_err(), "loaded an unsealed plan");
                // Lookahead must not publish the next boundary.
                let boundaries = fs::read_dir(dir.join("boundaries"))?.count();
                assert_eq!(boundaries, seen.len() + 1);
                accepted.batch.with_boundary(&dir, |_| Ok(()))?;
                match mode {
                    Certificates::Persist => {
                        assert!(Some(accepted.batch.certificate(&dir)?) == accepted.certificate)
                    }
                    Certificates::Direct => unreachable!(),
                    Certificates::Memory => assert!(accepted.batch.certificate(&dir).is_err()),
                }
                seen.push(accepted);
                Ok(())
            })?;
            assert_eq!(seen.len(), 4);
            for (accepted, batch) in seen.iter().zip(&plan.batches) {
                assert_eq!(&accepted.batch, batch);
                assert_eq!(accepted.kernel_key, plan.kernel_key);
                assert!(accepted.certificate == Some(batch.certificate(&whole)?));
            }
            let _ = Plan::load(&dir)?;
            for file in ["plan.json", "plan.sha256", "layout.json"] {
                assert_eq!(fs::read(dir.join(file))?, fs::read(whole.join(file))?);
            }
        }
        Ok(())
    })
}

#[test]
fn prefetch_preserves_the_sealed_plan() -> Result<()> {
    with_registry("prefetch", |temp, registry, export| {
        // Use separate processes so the switch cannot leak into concurrent tests.
        for enabled in ["0", "1"] {
            let dir = temp.join(enabled);
            let output = Command::new(env!("CARGO_BIN_EXE_vlean-gpu-plan"))
                // A second lane can take every remaining partition before prefetch runs.
                .env("VLEAN_GPU_PLAN_JOBS", "1")
                .env("VLEAN_GPU_PREFETCH", enabled)
                .args(["plan", "--registry"])
                .arg(registry)
                .arg("--export")
                .arg(export)
                .arg("--output")
                .arg(&dir)
                .arg("--device-mib")
                .arg(BUDGET.device_mib.to_string())
                .arg("--host-mib")
                .arg(BUDGET.host_mib.to_string())
                .output()?;
            assert!(
                output.status.success(),
                "{}",
                String::from_utf8_lossy(&output.stderr)
            );
            let log = String::from_utf8(output.stdout)?;
            let report: serde_json::Value = serde_json::from_str(log.lines().last().unwrap())?;
            assert_eq!(report["event"], "plan");
            assert_eq!(report["batches"], 4);
            assert_eq!(
                report["phase_seconds"]["prefetch_wait"].is_number(),
                enabled == "1"
            );
            Plan::load(&dir)?;
        }
        for file in ["plan.json", "layout.json", "plan.sha256"] {
            assert_eq!(
                fs::read(temp.join("0").join(file))?,
                fs::read(temp.join("1").join(file))?
            );
        }
        Ok(())
    })
}

#[test]
fn a_failed_stream_is_never_sealed() -> Result<()> {
    with_registry("fail", |temp, registry, export| {
        let dir = temp.join("out");
        let run = |export: &Path, accept: &mut dyn FnMut(AcceptedBatch) -> Result<()>| {
            let result = plan_stream(
                registry,
                export,
                &dir,
                BUDGET,
                Certificates::Persist,
                accept,
            );
            format!("{:#}", result.unwrap_err())
        };
        // Nothing was handed over, so nothing stays.
        let error = run(&fixture("InitSelected.ndjson"), &mut |_| {
            panic!("no batch expected")
        });
        assert!(error.contains("recorded from another export"), "{error}");
        assert!(!dir.exists());

        let mut calls = 0;
        let error = run(export, &mut |accepted| {
            calls += 1;
            if accepted.index == 1 {
                bail!("consumer stopped");
            }
            Ok(())
        });
        assert!(error.contains("consumer stopped"), "{error}");
        assert_eq!(calls, 2);
        // The consumer may still read what it was given, but the plan cannot be used.
        assert_eq!(fs::read_dir(dir.join("certificates"))?.count(), 2);
        assert!(!dir.join("plan.sha256").exists());
        assert!(Plan::load(&dir).is_err());
        let error = run(export, &mut |_| panic!("no batch expected"));
        assert!(error.contains("already exists"), "{error}");
        assert_eq!(fs::read_dir(dir.join("certificates"))?.count(), 2);
        Ok(())
    })
}

#[test]
fn a_cancelled_stream_stops_before_the_next_batch() -> Result<()> {
    with_registry("cancel", |temp, registry, export| {
        let dir = temp.join("out");
        let cancel = std::sync::atomic::AtomicBool::new(false);
        let mut calls = 0;
        let result = plan_stream_interruptible(
            registry,
            export,
            &dir,
            BUDGET,
            Certificates::Memory,
            |_| {
                calls += 1;
                cancel.store(true, std::sync::atomic::Ordering::Relaxed);
                Ok(())
            },
            &cancel,
        );
        let error = format!("{:#}", result.unwrap_err());
        assert!(error.contains("planning was cancelled"), "{error}");
        assert_eq!(calls, 1);
        assert!(!dir.join("plan.sha256").exists());
        Ok(())
    })
}
