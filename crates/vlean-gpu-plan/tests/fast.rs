//! `VLEAN_GPU_FAST_PLAN` through the public interface. The only test here, because it changes the
//! environment of the process.
use eyre::{ensure, Result};
use std::{fs, path::Path};
use vlean_gpu_plan::{plan, plan_stream, Budget, Certificates, Plan, STACK};
use vlean_record::Recorder;

const BUDGET: Budget = Budget {
    device_mib: 8192,
    host_mib: 16384,
};

fn run(temp: &Path) -> Result<()> {
    let export =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/NestedAdmission.ndjson");
    let registry = temp.join("a.vreg");
    let (recorder, _) = Recorder::load(fs::File::open(&export)?)?;
    recorder.export_partitioned(&registry, 2, 20, u64::MAX)?;
    let stream = |name: &str, fail: Option<usize>| {
        let accept = |batch: vlean_gpu_plan::AcceptedBatch| {
            ensure!(Some(batch.index) != fail, "proof rejected");
            Ok(())
        };
        let dir = temp.join(name);
        plan_stream(
            &registry,
            &export,
            &dir,
            BUDGET,
            Certificates::Persist,
            accept,
        )
    };
    // An offline plan is replayed whatever the switch says.
    std::env::set_var("VLEAN_GPU_FAST_PLAN", "1");
    plan(&registry, &export, &temp.join("offline"), BUDGET)?;
    let fast = stream("fast", None)?;
    assert!(fast.batches.len() > 1);
    assert!(fs::read_to_string(temp.join("fast/no-replay.txt"))?.contains("VLEAN_GPU_FAST_PLAN=0"));
    assert!(!temp.join("offline/no-replay.txt").exists());
    // A rejected proof ends the plan, and the seal is missing.
    let error = stream("rejected", Some(1)).unwrap_err();
    assert!(format!("{error:#}").contains("proof rejected"));
    assert!(Plan::load(&temp.join("rejected")).is_err());
    std::env::set_var("VLEAN_GPU_FAST_PLAN", "yes");
    let error = stream("invalid", None).unwrap_err();
    assert!(error.to_string().contains("expected 0 or 1"), "{error}");
    assert!(!temp.join("invalid").exists());
    std::env::remove_var("VLEAN_GPU_FAST_PLAN");
    stream("replayed", None)?;
    assert!(!temp.join("replayed/no-replay.txt").exists());

    for file in ["plan.json", "layout.json", "plan.sha256"] {
        let read = |name: &str| fs::read(temp.join(name).join(file));
        assert_eq!(read("fast")?, read("replayed")?);
        assert_eq!(read("fast")?, read("offline")?);
    }
    for batch in &Plan::load(&temp.join("fast"))?.batches {
        batch.with_boundary(&temp.join("fast"), |_| Ok(()))?;
    }
    Ok(())
}

#[test]
fn the_switch_preserves_the_sealed_plan() -> Result<()> {
    let temp = std::env::temp_dir().join(format!("vlean-gpu-fast-switch-{}", std::process::id()));
    let _ = fs::remove_dir_all(&temp);
    fs::create_dir(&temp)?;
    let result = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, || run(&temp))
            .map(|thread| thread.join())
    });
    let _ = fs::remove_dir_all(&temp);
    result?.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}
