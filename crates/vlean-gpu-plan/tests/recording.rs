//! Plan and publish from one recording that holds its export.
use eyre::Result;
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    process::Command,
};
use vlean_gpu_plan::{plan_stream, publish_recording, Budget, Certificates, Plan, STACK};
use vlean_record::{Recorder, Registry};

const BUDGET: Budget = Budget {
    device_mib: 8192,
    host_mib: 16384,
};
const FILES: [&str; 3] = ["plan.json", "layout.json", "plan.sha256"];

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Run on a planner stack with a directory and the `PhaseA` export.
fn with_export(
    name: &str,
    run: impl FnOnce(&Path, &Path) -> Result<()> + Send + 'static,
) -> Result<()> {
    let dir = std::env::temp_dir().join(format!("vlean-gpu-one-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let temp = Scratch(dir);
            let export =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
            run(&temp.0, &export)
        })?
        .join()
        .unwrap()
}

/// Write the graphs to `bare`, and with the export to `recording`.
fn record(export: &Path, size: usize, bare: &Path, recording: &Path) -> Result<()> {
    let (recorder, _) = Recorder::load(File::open(export)?)?;
    recorder.export_partitioned(bare, 2, size, u64::MAX)?;
    vlean_dag::write_standalone(recording, &fs::read(export)?, File::open(bare)?)
}

/// Run the planner command. The error output if it fails.
fn cli(command: &str, flags: &[(&str, &Path)]) -> Result<Option<String>> {
    let mut run = Command::new(env!("CARGO_BIN_EXE_vlean-gpu-plan"));
    run.arg(command);
    for (flag, path) in flags {
        run.arg(flag).arg(path);
    }
    if command == "plan" {
        run.args(["--device-mib", "8192", "--host-mib", "16384"]);
    }
    let output = run.output()?;
    Ok((!output.status.success()).then(|| String::from_utf8_lossy(&output.stderr).into_owned()))
}

fn same_plan(a: &Path, b: &Path) -> Result<()> {
    for file in FILES {
        assert_eq!(fs::read(a.join(file))?, fs::read(b.join(file))?, "{file}");
    }
    Ok(())
}

#[test]
fn a_recording_gives_the_same_plan_as_its_parts() -> Result<()> {
    with_export("plan", |temp, export| {
        for (name, size) in [("single", usize::MAX), ("partitioned", 3)] {
            let path = |suffix: &str| temp.join(format!("{name}-{suffix}"));
            let (bare, recording) = (path("bare.vreg"), path("recording.vreg"));
            record(export, size, &bare, &recording)?;
            let pair = path("pair");
            let flags = [
                ("--registry", &*bare),
                ("--export", export),
                ("--output", &pair),
            ];
            assert_eq!(cli("plan", &flags)?, None);
            // The recording also works next to a separate export.
            let mixed = path("mixed");
            let flags = [
                ("--registry", &*recording),
                ("--export", export),
                ("--output", &mixed),
            ];
            assert_eq!(cli("plan", &flags)?, None);
            same_plan(&pair, &mixed)?;
            let one = path("one");
            assert_eq!(
                cli("plan", &[("--registry", &recording), ("--output", &one)])?,
                None
            );
            same_plan(&pair, &one)?;
            let stream = path("stream");
            let mut batches = 0;
            plan_stream(
                &recording,
                &recording,
                &stream,
                BUDGET,
                Certificates::Memory,
                |_| {
                    batches += 1;
                    Ok(())
                },
            )?;
            assert!(batches > 0);
            same_plan(&pair, &stream)?;
        }
        Ok(())
    })
}

#[test]
fn planning_rejects_incomplete_or_changed_recordings() -> Result<()> {
    with_export("bad-plan", |temp, export| {
        let (bare, recording) = (temp.join("bare.vreg"), temp.join("recording.vreg"));
        record(export, 3, &bare, &recording)?;
        let out = temp.join("out");
        let refuse = |registry: &Path, reason: &str| -> Result<()> {
            let flags = [("--registry", registry), ("--output", &*out)];
            let error = cli("plan", &flags)?.expect("accepted a bad recording");
            assert!(error.contains(reason), "{error}");
            assert!(!out.exists());
            Ok(())
        };
        refuse(&temp.join("missing.vreg"), "missing.vreg")?;
        refuse(&bare, "needs its original export")?;
        refuse(export, "is not a recording")?;

        let bytes = fs::read(&recording)?;
        let bad = temp.join("bad.vreg");
        // White space keeps the declarations but not the bytes of the export.
        let mut changed = bytes.clone();
        let end = 16 + fs::metadata(export)?.len() as usize;
        assert_eq!(changed[end - 1], b'\n');
        changed[end - 1] = b' ';
        fs::write(&bad, changed)?;
        refuse(&bad, "another export")?;
        fs::write(&bad, &bytes[..end])?;
        refuse(&bad, "truncated")?;
        fs::write(&bad, &bytes[..bytes.len() - 1])?;
        refuse(&bad, "open registry")?;
        Ok(())
    })
}

#[test]
fn publication_checks_the_planned_recording() -> Result<()> {
    with_export("publish", |temp, export| {
        for (name, size) in [("single", usize::MAX), ("partitioned", 3)] {
            let path = |suffix: &str| temp.join(format!("{name}-{suffix}"));
            let (bare, recording) = (path("bare.vreg"), path("recording.vreg"));
            record(export, size, &bare, &recording)?;
            let dir = path("plan");
            assert_eq!(
                cli("plan", &[("--registry", &recording), ("--output", &dir)])?,
                None
            );
            let out = path("out.vlean");
            let refuse = |registry: &Path, reason: &str| -> Result<()> {
                let flags = [
                    ("--plan", &*dir),
                    ("--registry", registry),
                    ("--output", &out),
                ];
                let error = cli("publish", &flags)?.expect("published without a proof");
                assert!(error.contains(reason), "{error}");
                let error = format!("{:#}", publish_recording(&dir, registry, &out).unwrap_err());
                assert!(error.contains(reason), "{error}");
                assert!(!out.exists());
                Ok(())
            };
            refuse(&recording, "read final proof")?;
            let wrong_flag = [
                ("--plan", &*dir),
                ("--export", &*recording),
                ("--output", &*out),
            ];
            assert!(cli("publish", &wrong_flag)?
                .unwrap()
                .contains("use --registry"));
            let plan = Plan::load(&dir)?;
            let proof = plan.node_proof(&dir, plan.nodes.len() - 1);
            fs::create_dir_all(proof.parent().unwrap())?;
            fs::write(&proof, b"not a proof")?;
            refuse(&recording, "verify the final proof")?;
            refuse(&temp.join("missing.vreg"), "missing.vreg")?;
            refuse(&bare, "needs its original export")?;
            refuse(export, "is not a recording")?;

            // Change the body of each graph and leave all checksums as they are.
            let bytes = fs::read(&recording)?;
            let start = 16 + fs::metadata(export)?.len();
            let bad = path("bad.vreg");
            for graph in Registry::open(&bare, 1 << 24)?.partitions() {
                let footer = start + graph.file_offset() + graph.directory().file_len() - 32;
                let mut changed = bytes.clone();
                changed[footer as usize - 64] ^= 1;
                fs::write(&bad, changed)?;
                refuse(&bad, "checksum")?;
            }
            let mut changed = bytes.clone();
            changed[start as usize - 1] = b' ';
            fs::write(&bad, changed)?;
            refuse(&bad, "another export")?;

            // Another valid recording of the same export was not planned.
            let other = path("other.vreg");
            record(export, 2, &path("other-bare.vreg"), &other)?;
            refuse(&other, "made from another registry")?;

            let inputs = [("--registry", &*recording), ("--export", export)];
            for inputs in [&inputs[..], &[]] {
                let mut flags = vec![("--plan", &*dir), ("--output", &*out)];
                flags.extend(inputs);
                assert!(cli("publish", &flags)?.unwrap().contains("usage:"));
            }
        }
        Ok(())
    })
}
