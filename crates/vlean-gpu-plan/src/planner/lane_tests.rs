use super::*;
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

/// Run on a planner stack with an export and a registry of it with four partitions.
fn with_registry(
    name: &str,
    run: impl FnOnce(&Path, &Path, &Path) -> Result<()> + Send + 'static,
) -> Result<()> {
    let dir = std::env::temp_dir().join(format!("vlean-gpu-lane-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    thread::Builder::new()
        .stack_size(crate::STACK)
        .spawn(move || {
            let temp = Scratch(dir);
            let export =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
            let registry = temp.0.join("a.vreg");
            let (recorder, _) = Recorder::load(fs::File::open(&export)?)?;
            recorder.export_partitioned(&registry, 2, 3, u64::MAX)?;
            run(&temp.0, &registry, &export)
        })?
        .join()
        .unwrap()
}

#[test]
fn a_stream_with_two_lanes_hands_over_the_same_batches_in_order() -> Result<()> {
    with_registry("order", |temp, registry, export| {
        for mode in [Certificates::Persist, Certificates::Memory] {
            let stream = |jobs: usize| -> Result<_> {
                let dir = temp.join(format!("{mode:?}-{jobs}"));
                fs::create_dir_all(dir.join("certificates"))?;
                fs::create_dir(dir.join("boundaries"))?;
                let mut seen = Vec::new();
                let mut consumer = |batch: AcceptedBatch| {
                    assert_eq!(batch.index, seen.len());
                    // A lane writes nothing.
                    assert_eq!(
                        fs::read_dir(dir.join("boundaries"))?.count(),
                        seen.len() + 1
                    );
                    let stored = fs::read_dir(dir.join("certificates"))?.count();
                    let expected = if mode == Certificates::Persist {
                        seen.len() + 1
                    } else {
                        0
                    };
                    assert_eq!(stored, expected);
                    seen.push(batch);
                    Ok(())
                };
                let (plan, phases) = fill(
                    registry,
                    export,
                    &dir,
                    BUDGET,
                    mode,
                    Some(&mut consumer),
                    Mode { jobs, fast: false },
                )?;
                assert_eq!(phases.0.contains_key("lane_wait"), jobs == 2);
                Ok((plan, seen))
            };
            let (one, serial) = stream(1)?;
            let (two, lanes) = stream(2)?;
            assert_eq!(serde_json::to_vec(&one)?, serde_json::to_vec(&two)?);
            assert_eq!(serial.len(), 4);
            for (a, b) in serial.iter().zip(&lanes) {
                assert!(a.batch == b.batch && a.certificate == b.certificate);
                assert_eq!(format!("{:?}", a.measured), format!("{:?}", b.measured));
                assert_eq!(2 * a.planning_mib, b.planning_mib);
            }
        }
        Ok(())
    })
}

#[test]
fn an_error_ends_both_lanes() -> Result<()> {
    with_registry("error", |temp, registry, export| {
        for (i, failing) in [0, 1, 2].into_iter().enumerate() {
            let dir = temp.join(i.to_string());
            fs::create_dir_all(dir.join("certificates"))?;
            fs::create_dir(dir.join("boundaries"))?;
            let mut calls = 0;
            let mut consumer = |batch: AcceptedBatch| {
                calls += 1;
                ensure!(batch.index != failing, "consumer stopped");
                Ok(())
            };
            let result = fill(
                registry,
                export,
                &dir,
                BUDGET,
                Certificates::Persist,
                Some(&mut consumer),
                Mode {
                    jobs: 2,
                    fast: false,
                },
            );
            let error = format!("{:#}", result.err().unwrap());
            assert!(error.contains("consumer stopped"), "{error}");
            assert_eq!(calls, failing + 1);
            // Nothing of the partition that was planned ahead is left.
            for directory in ["certificates", "boundaries"] {
                assert_eq!(fs::read_dir(dir.join(directory))?.count(), failing + 1);
            }
            assert!(!dir.join("plan.sha256").exists());
        }
        Ok(())
    })
}

#[test]
fn a_lane_is_used_only_for_the_candidate_of_serial_planning() -> Result<()> {
    with_registry("guess", |_, registry, _| {
        let registry = &Registry::open(registry, DIRECTORY_LIMIT)?;
        let kernel = &Kernel::new();
        let inputs = Inputs {
            registry,
            kernel,
            programs: &kernel.programs()?,
            budget: BUDGET,
            forecast: None,
            keep_rows: true,
            hash_ahead: true,
            second_lane: true,
            fast: false,
        };
        let published = registry.roots()[..3].iter().map(|r| r.names.len()).sum();
        let mut rows = Rows::new(registry, 3);
        assert_eq!(rows.last_within(u64::MAX)?, 6);
        let full = rows.get(6);
        assert!(rows.get(5) < full);
        thread::scope(|scope| -> Result<()> {
            let lane = |target| Lane::start(scope, inputs, 3, target);
            // The target may change, but not the end that it selects.
            let first = lane(10 * full)?.take(full, published).unwrap();
            assert_eq!(
                (first.selection.end, first.selection.search.target),
                (6, full)
            );
            let Candidate::Measured(result) = first.candidate else {
                panic!("not measured")
            };
            let cut = result.ok().unwrap();
            assert_eq!(cut.key, Some(files::certificate_name(&cut.certificate)?));
            assert!(matches!(cut.replay, Some(Replay::Done((Ok(_), _)))));

            assert!(lane(full)?.take(full - 1, published).is_none());
            assert!(lane(full)?.take(full, published + 1).is_none());
            // Only a part of the partition would fit.
            assert!(lane(full - 1)?.take(full, published).is_none());
            // A cancelled lane ends with the scope.
            drop(lane(full)?);
            Ok(())
        })
    })
}
