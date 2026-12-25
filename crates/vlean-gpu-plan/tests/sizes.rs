use eyre::Result;
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
};
use vlean_gpu_plan::{plan, plan_stream, Budget, Certificates, STACK};
use vlean_record::Recorder;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check() -> Result<()> {
    let dir = std::env::temp_dir().join(format!("vlean-gpu-sizes-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    let temp = Scratch(dir);
    let export =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/LiteralAdmission.ndjson");
    let registry = temp.0.join("all.vreg");
    let (recorder, _) = Recorder::load(File::open(&export)?)?;
    recorder.export_partitioned(&registry, 2, usize::MAX, u64::MAX)?;
    // The device limit cuts the first plan and the host limit the second.
    for (device_mib, host_mib) in [(2750, 8192), (8192, 2500)] {
        let budget = Budget {
            device_mib,
            host_mib,
        };
        let (offline, streamed) = (
            temp.0.join(format!("plan-{host_mib}")),
            temp.0.join(format!("stream-{host_mib}")),
        );
        let cut = plan(&registry, &export, &offline, budget)?;
        assert!(cut.batches.len() > 1);
        let mut planning = Vec::new();
        plan_stream(
            &registry,
            &export,
            &streamed,
            budget,
            Certificates::Memory,
            |accepted| {
                assert!(accepted.batch.shape.host_mib() <= budget.host_mib);
                planning.push(accepted.planning_mib);
                Ok(())
            },
        )?;
        // The planning reserve is reported to the consumer and changes no cut.
        assert_eq!(planning.len(), cut.batches.len());
        assert!(planning[0] > 0 && planning.iter().all(|&mib| mib == planning[0]));
        for file in ["plan.json", "layout.json"] {
            assert_eq!(
                fs::read(offline.join(file))?,
                fs::read(streamed.join(file))?
            );
        }
    }
    Ok(())
}

#[test]
fn a_stream_makes_the_same_cuts_and_reports_the_memory_for_planning() -> Result<()> {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(check)?
        .join()
        .unwrap()
}
