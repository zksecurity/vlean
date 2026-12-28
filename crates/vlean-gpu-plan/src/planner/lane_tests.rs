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
                    Mode {
                        jobs,
                        fast: false,
                        prefetch: false,
                        follow: None,
                        cancel: &NEVER,
                    },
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
                    prefetch: false,
                    follow: None,
                    cancel: &NEVER,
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
            certificates: Certificates::Memory,
            lanes: 2,
            fast: false,
        };
        let published = registry.roots()[..3].iter().map(|r| r.names.len()).sum();
        let mut rows = Rows::new(registry, 3)?;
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
            assert_eq!(
                cut.key,
                Some(files::certificate_name(
                    cut.certificate.as_deref().unwrap()
                )?)
            );
            assert!(matches!(cut.replay, Some(Replay::Done((Ok(_), _)))));

            assert!(lane(full)?.take(full - 1, published).is_none());
            assert!(lane(full)?.take(full, published + 1).is_none());
            // Only a part of the partition would fit.
            assert!(lane(full - 1)?.take(full, published).is_none());
            let mut skipped = lane(full - 1)?;
            skipped.wait();
            assert_eq!(skipped.reservation(100), 0);
            let mut ready = lane(full)?;
            ready.wait();
            assert_eq!(ready.reservation(100), 50);
            assert!(ready.take(full, published).is_some());
            // A cancelled lane ends with the scope.
            drop(lane(full)?);

            // The DAG determines this partial partition even if the row
            // estimate has changed by the time the result is consumed.
            let inputs = Inputs {
                forecast: Some(1),
                ..inputs
            };
            let serial = First::new(inputs, 3, full)?;
            let ahead = Lane::start(scope, inputs, 3, 10 * full)?
                .take(full, published)
                .unwrap();
            assert_eq!(ahead.selection.end, 4);
            assert_eq!(ahead.selection.search.target, full);
            assert_eq!(ahead.selection.end, serial.selection.end);
            assert_eq!(ahead.selection.predicted, serial.selection.predicted);
            assert!(ahead.selection.predicted.is_some());
            assert!(Lane::start(scope, inputs, 3, full)?
                .take(full, published + 1)
                .is_none());
            Ok(())
        })
    })
}

type ForecastPlan = (Vec<(usize, bool)>, Vec<Batch>);

/// Plan with a forecast. Returns the end of each first candidate, whether it was predicted, and the
/// batches. With `ahead`, each first candidate is prepared while the batch before it is accepted.
fn plan_forecast(
    inputs: Inputs<'_>,
    export: &Path,
    dir: PathBuf,
    ahead: bool,
) -> Result<ForecastPlan> {
    let staged = Unfinished::create(dir)?;
    let mut planner = Planner {
        dir: &staged.dir,
        inputs,
        inventory: Inventory::read(export)?,
        tree: Accumulator::default(),
        batches: Vec::new(),
        layout: Vec::new(),
        cells: FIRST_CELLS,
        certificates: Certificates::Memory,
        consumer: None,
        unsynced: files::Unsynced::default(),
        phases: Phases::default(),
        running: Arc::new(()),
        prefetch: ahead,
        cancel: &NEVER,
    };
    if inputs.lanes > 1 {
        thread::scope(|scope| planner.cut_all(scope))?;
        planner.inventory.check_complete()?;
        return Ok((Vec::new(), planner.batches));
    }
    let units = inputs.registry.units();
    let (mut start, mut selected, mut prefetched) = (0, Vec::new(), None);
    while start < units {
        let first = match prefetched.take() {
            Some(first) => first,
            None => First::new(inputs, start, planner.target())?,
        };
        let Selection { end, predicted, .. } = &first.selection;
        selected.push((*end, predicted.is_some()));
        let cut = planner.cut(start, first)?;
        assert!(cut.load.fits());
        let end = cut.end;
        if ahead && end < units {
            prefetched = Some(planner.accept_and_prefetch(start, cut, 0)?);
        } else {
            planner.accept(start, cut)?;
        }
        start = end;
    }
    planner.inventory.check_complete()?;
    Ok((selected, planner.batches))
}

#[test]
fn a_forecast_is_taken_only_if_its_exact_measurement_fits() -> Result<()> {
    with_registry("forecast", |temp, registry, export| {
        let registry = &Registry::open(registry, DIRECTORY_LIMIT)?;
        let kernel = &Kernel::new();
        let programs = &kernel.programs()?;
        let inputs = |forecast, budget| Inputs {
            registry,
            kernel,
            programs,
            budget,
            forecast: Some(forecast),
            keep_rows: false,
            certificates: Certificates::Persist,
            lanes: 1,
            fast: false,
        };
        let measure = |end, budget| -> Result<(Shape, Load)> {
            let certificate = assemble(registry, 0..end)?;
            let (shape, load, _) = kernel.measure(programs, certificate, budget, 0)?;
            Ok((shape, load))
        };
        let plans = |name: &str, inputs: Inputs<'_>| -> Result<_> {
            let serial = plan_forecast(inputs, export, temp.join(name), false)?;
            let ahead = plan_forecast(inputs, export, temp.join(format!("{name}-ahead")), true)?;
            assert_eq!(serial, ahead, "{name}");
            let lanes = plan_forecast(
                Inputs { lanes: 2, ..inputs },
                export,
                temp.join(format!("{name}-lanes")),
                true,
            )?;
            assert_eq!(serial.1, lanes.1, "{name}");
            Ok(serial)
        };
        // The largest capacity for which a partition is still scanned.
        let capacity = |partition: &vlean_dag::Dag| partition.nodes() * 400;
        let partitions = registry.partitions();
        let whole = registry.partition_size();

        // Every forecast fits, and is taken although the whole partition would fit as well.
        let smallest = partitions.iter().map(capacity).min().unwrap();
        assert!(measure(whole, BUDGET)?.1.fits());
        let (selected, batches) = plans("fits", inputs(smallest, BUDGET))?;
        assert!(selected[0].0 < whole);
        assert_eq!(selected.len(), batches.len());
        for (&(end, predicted), batch) in selected.iter().zip(&batches) {
            assert!(predicted);
            assert_eq!(end, batch.units.end);
        }

        // The forecast selects the whole first partition, one MiB more than the host can hold.
        let budget = Budget {
            host_mib: measure(whole, BUDGET)?.0.host_mib() - 1,
            ..BUDGET
        };
        assert!(!measure(whole, budget)?.1.fits());
        let (selected, batches) = plans("misses", inputs(capacity(&partitions[0]), budget))?;
        assert_eq!(selected[0], (whole, true));
        let end = batches[0].units.end;
        assert!(end < whole);
        let (shape, load) = measure(end, budget)?;
        assert!(load.fits());
        assert_eq!(batches[0].shape, shape);
        for batch in &batches {
            assert!(batch.shape.host_mib() <= budget.host_mib);
        }
        Ok(())
    })
}
