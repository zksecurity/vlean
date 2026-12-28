//! Plans of the executable with `VLEAN_GPU_PLAN_JOBS`, which is read from the environment.
use eyre::Result;
use serde_json::Value;
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    process::{Command, Output},
};
use vlean_gpu_plan::Plan;
use vlean_record::Recorder;

struct Scratch(PathBuf);
impl Scratch {
    fn new(name: &str) -> Result<Self> {
        let path =
            std::env::temp_dir().join(format!("vlean-gpu-lanes-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Fixture {
    temp: Scratch,
    export: PathBuf,
}

impl Fixture {
    fn new(name: &str, partition: usize) -> Result<Self> {
        let temp = Scratch::new(&format!("{name}-{partition}"))?;
        let export = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/lean")
            .join(name)
            .with_extension("ndjson");
        let (recorder, _) = Recorder::load(File::open(&export)?)?;
        recorder.export_partitioned(&temp.0.join("in.vreg"), 2, partition, u64::MAX)?;
        Ok(Self { temp, export })
    }

    fn run(&self, name: &str, jobs: &str, prefetch: &str, budget: [u64; 2]) -> Result<Output> {
        Ok(Command::new(env!("CARGO_BIN_EXE_vlean-gpu-plan"))
            .env("VLEAN_GPU_PLAN_JOBS", jobs)
            .env("VLEAN_GPU_PREFETCH", prefetch)
            .arg("plan")
            .arg("--registry")
            .arg(self.temp.0.join("in.vreg"))
            .arg("--export")
            .arg(&self.export)
            .arg("--output")
            .arg(self.temp.0.join(name))
            .args(["--device-mib", &budget[0].to_string()])
            .args(["--host-mib", &budget[1].to_string()])
            .output()?)
    }

    /// Check that all switches give the same plan. Returns whether each lane was used, and the
    /// batches.
    fn compare(&self, budget: [u64; 2]) -> Result<(Vec<bool>, usize)> {
        let mut used = Vec::new();
        let dir = |name: &str| self.temp.0.join(name);
        for (name, jobs, prefetch) in [("one", "1", "0"), ("two", "2", "0"), ("both", "2", "1")] {
            let output = self.run(name, jobs, prefetch, budget)?;
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{error}");
            used = String::from_utf8(output.stdout)?
                .lines()
                .map(serde_json::from_str::<Value>)
                .filter(|event| event.as_ref().is_ok_and(|event| event["event"] == "lane"))
                .map(|event| Ok(event?["used"].as_bool().unwrap()))
                .collect::<Result<_>>()?;
            assert!(jobs == "2" || used.is_empty());
            for file in ["plan.json", "layout.json", "plan.sha256"] {
                assert_eq!(
                    fs::read(dir("one").join(file))?,
                    fs::read(dir(name).join(file))?
                );
            }
        }
        let batches = Plan::load(&dir("two"))?.batches.len();
        for name in ["one", "two", "both"] {
            fs::remove_dir_all(dir(name))?;
        }
        Ok((used, batches))
    }
}

#[test]
fn whole_partitions_are_planned_ahead() -> Result<()> {
    let fixture = Fixture::new("PhaseA", 3)?;
    assert_eq!(fixture.compare([8192, 16384])?, (vec![true; 3], 4));
    // The host budget is enough for one planner.
    assert_eq!(fixture.compare([8192, 8192])?, (vec![], 4));

    // The report says what the second lane needs, and that is enough.
    let input = |name: &str, host| -> Result<Value> {
        let output = fixture.run(name, "2", "0", [8192, host])?;
        let log = String::from_utf8(output.stdout)?;
        Ok(serde_json::from_str(log.lines().next().unwrap())?)
    };
    let refused = input("refused", 8192)?;
    assert_eq!(refused["second_lane"], false);
    let needed = refused["second_lane_host_mib"].as_u64().unwrap();
    assert_eq!(input("less", needed - 1)?["second_lane"], false);
    assert_eq!(input("enough", needed)?["second_lane"], true);

    let output = fixture.run("bad", "3", "0", [8192, 16384])?;
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("require direct lowering"));
    assert!(!fixture.temp.0.join("bad").exists());
    Ok(())
}

#[test]
fn a_partition_with_several_batches_is_planned_in_its_turn() -> Result<()> {
    let fixture = Fixture::new("LiteralAdmission", 150)?;
    // The registry has three partitions. Whether a lane starts here can depend on timing.
    let (_, batches) = fixture.compare([2750, 8192])?;
    assert_eq!(batches, 4);
    Ok(())
}
