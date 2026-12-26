use eyre::Result;
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
};
use vlean_gpu_plan::{
    digest, plan, publish, publish_during_proving, publish_during_recursion, Budget, Plan, STACK,
};
use vlean_hash as h;
use vlean_record::Recorder;

struct Scratch(PathBuf);
impl Scratch {
    fn new(name: &str) -> Result<Self> {
        let path =
            std::env::temp_dir().join(format!("vlean-gpu-plan-{name}-{}", std::process::id()));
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

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean")
        .join(name)
}

fn on_stack(run: impl FnOnce() -> Result<()> + Send + 'static) -> Result<()> {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(run)?
        .join()
        .unwrap()
}

fn record(export: &Path, registry: &Path, partition: usize) -> Result<()> {
    let (recorder, _) = Recorder::load(File::open(export)?)?;
    recorder.export_partitioned(registry, 2, partition, u64::MAX)?;
    Ok(())
}

fn budget(device_mib: u64) -> Budget {
    Budget {
        device_mib,
        host_mib: 8192,
    }
}

/// The checks of the link circuit on one boundary.
fn check_boundary(dir: &Path, plan: &Plan, index: usize) -> Result<usize> {
    let batch = &plan.batches[index];
    batch.with_boundary(dir, |b| {
        let fold = |leaf, path: &[vlean_gpu_witness::Level]| {
            path.iter().fold(leaf, |x, level| {
                if level.current_on_right {
                    h::node(&level.sibling, &x)
                } else {
                    h::node(&x, &level.sibling)
                }
            })
        };
        let cores: Vec<_> = b.imports.iter().map(|import| import.core).collect();
        assert_eq!(h::import_fold(&cores)?, digest(batch.import_root)?);
        for import in b.imports {
            assert_eq!(fold(h::leaf(&import.core), &import.path), b.before);
        }
        let cores: Vec<_> = b
            .export_payloads
            .iter()
            .map(|[address, info, axioms]| h::core(address, info, axioms))
            .collect();
        assert_eq!(h::export_tree(&cores), digest(batch.export_root)?);
        let leaves: Vec<_> = cores.iter().map(h::leaf).collect();
        let subtree = h::leaf_tree(&leaves);
        assert_eq!(b.append, index != 0);
        let placed = if b.append {
            h::node(&b.anchor, &subtree)
        } else {
            subtree
        };
        assert_eq!(fold(b.anchor, b.anchor_path), digest(batch.before)?);
        assert_eq!(fold(placed, b.anchor_path), digest(batch.after)?);
        Ok(cores.len())
    })
}

#[test]
fn batches_cover_the_export_within_the_budget() -> Result<()> {
    on_stack(|| {
        let temp = Scratch::new("cover")?;
        let export = fixture("LiteralAdmission.ndjson");
        let registry = temp.0.join("all.vreg");
        record(&export, &registry, usize::MAX)?;
        let whole = plan(&registry, &export, &temp.0.join("whole"), budget(8192))?;
        assert_eq!((whole.batches.len(), whole.nodes.len()), (1, 2));

        let dir = temp.0.join("cut");
        plan(&registry, &export, &dir, budget(2750))?;
        let cut = Plan::load(&dir)?;
        assert!(cut.batches.len() > 1);
        let mut declarations = 0;
        for (i, batch) in cut.batches.iter().enumerate() {
            declarations += check_boundary(&dir, &cut, i)?;
            let certificate = batch.certificate(&dir)?;
            assert_eq!(certificate.rules.len() as u64, batch.rows);
            assert!(batch.shape.padded_cells < whole.batches[0].shape.padded_cells);
        }
        assert_eq!(
            declarations,
            check_boundary(&temp.0.join("whole"), &whole, 0)?
        );

        // A partition boundary always cuts, whatever the budget.
        let registry = temp.0.join("parts.vreg");
        record(&export, &registry, 100)?;
        let parts = plan(&registry, &export, &temp.0.join("parts"), budget(8192))?;
        let ends: Vec<_> = parts.batches.iter().map(|batch| batch.units.end).collect();
        assert_eq!(ends, [100, 200, 300, 303]);
        Ok(())
    })
}

#[test]
fn an_incomplete_or_oversized_plan_leaves_nothing_behind() -> Result<()> {
    on_stack(|| {
        let temp = Scratch::new("refuse")?;
        let export = fixture("PhaseA.ndjson");
        let registry = temp.0.join("a.vreg");
        record(&export, &registry, usize::MAX)?;
        let out = temp.0.join("out");
        let refuse = |registry: &Path, export: &Path, device: u64, reason: &str| {
            let error = format!(
                "{:#}",
                plan(registry, export, &out, budget(device)).unwrap_err()
            );
            assert!(error.contains(reason), "{error}");
        };
        refuse(&registry, &export, 2048, "expected more than");
        refuse(&registry, &export, 2100, "does not fit in one kernel proof");
        refuse(
            &registry,
            &fixture("InitSelected.ndjson"),
            8192,
            "recorded from another export",
        );
        // An unsafe declaration has no place in the publication.
        let text = fs::read_to_string(&export)?;
        let excluded = temp.0.join("unsafe.ndjson");
        fs::write(
            &excluded,
            text.replacen(r#""isUnsafe":false"#, r#""isUnsafe":true"#, 1),
        )?;
        refuse(&registry, &excluded, 8192, "cannot be published");
        assert_eq!(fs::read_dir(&temp.0)?.count(), 2);

        fs::create_dir(&out)?;
        refuse(&registry, &export, 8192, "already exists");
        assert_eq!(fs::read_dir(&out)?.count(), 0);
        Ok(())
    })
}

#[test]
fn changed_files_are_rejected() -> Result<()> {
    on_stack(|| {
        let temp = Scratch::new("changed")?;
        let export = fixture("PhaseA.ndjson");
        let registry = temp.0.join("a.vreg");
        record(&export, &registry, usize::MAX)?;
        let dir = temp.0.join("out");
        plan(&registry, &export, &dir, budget(8192))?;
        let plan = Plan::load(&dir)?;
        let batch = &plan.batches[0];
        let boundary = fs::read_dir(dir.join("boundaries"))?.next().unwrap()?;
        let flipped = |path: &Path, check: &dyn Fn() -> Option<String>| -> Result<()> {
            let original = fs::read(path)?;
            let mut bytes = original.clone();
            *bytes.last_mut().unwrap() ^= 1;
            fs::write(path, &bytes)?;
            assert!(check().is_some(), "accepted a change to {path:?}");
            fs::write(path, original)?;
            assert_eq!(check(), None);
            Ok(())
        };
        let error = |result: Result<()>| result.err().map(|e| format!("{e:#}"));
        flipped(&dir.join("certificates").join(&batch.key), &|| {
            error(batch.certificate(&dir).map(drop))
        })?;
        flipped(&boundary.path(), &|| {
            error(batch.with_boundary(&dir, |_| Ok(())))
        })?;
        flipped(&dir.join("plan.json"), &|| {
            error(Plan::load(&dir).map(drop))
        })?;

        // Publication needs the final proof, and it has to verify.
        let out = temp.0.join("out.vlean");
        let refuse = |reason: &str| {
            let error = format!("{:#}", publish(&dir, &export, &out).unwrap_err());
            assert!(error.contains(reason), "{error}");
            assert!(!out.exists());
        };
        refuse("final proof");
        fs::create_dir(dir.join("joins"))?;
        // The combined path must wait for successful recursion before reading the proof.
        let failed = publish_during_recursion(&dir, &export, &out, || {
            fs::write(plan.node_proof(&dir, 1), b"not a proof")?;
            eyre::bail!("recursion failed")
        });
        assert_eq!(error(failed).as_deref(), Some("recursion failed"));
        assert!(!out.exists());
        let invalid = publish_during_recursion(&dir, &export, &out, || Ok(()));
        assert!(error(invalid).unwrap().contains("verify the final proof"));
        assert!(!out.exists());
        refuse("verify the final proof");

        // The same rules hold when the export is read before the plan is sealed.
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(temp.0.join("missing"), &out)?;
            let result = publish_during_proving(&dir, &export, &out, |_| -> Result<()> {
                panic!("proving started with an occupied output path")
            });
            assert!(error(result).unwrap().contains("already exists"));
            fs::remove_file(&out)?;
        }
        let early = |export: &Path, seal: bool, result: Result<()>| {
            let result = publish_during_proving(&dir, export, &out, |sealed| {
                if seal {
                    sealed.send(())?;
                }
                result
            });
            assert!(!out.exists());
            error(result).unwrap()
        };
        let failure = || Err(eyre::eyre!("recursion failed"));
        assert_eq!(early(&export, true, failure()), "recursion failed");
        assert_eq!(early(&export, false, failure()), "recursion failed");
        assert!(early(&export, false, Ok(())).contains("before the plan was sealed"));
        assert!(early(&export, true, Ok(())).contains("verify the final proof"));
        let other = fixture("InitSelected.ndjson");
        assert!(early(&other, true, Ok(())).contains("made from another export"));
        // The same declarations in other bytes are another export too.
        let padded = temp.0.join("padded.ndjson");
        let mut bytes = fs::read(&export)?;
        bytes.push(b'\n');
        fs::write(&padded, bytes)?;
        assert!(early(&padded, true, Ok(())).contains("made from another export"));
        Ok(())
    })
}
