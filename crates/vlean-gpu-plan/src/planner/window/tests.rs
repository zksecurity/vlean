use super::*;
use vlean_record::{registry::Root, Recorder};

const BUDGET: Budget = Budget {
    device_mib: 8192,
    host_mib: 1 << 18,
};
/// Units of a partition.
const SIZE: usize = 3;

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Run on a planner stack with a directory, a partitioned registry and its export.
fn with_registry(
    name: &str,
    run: impl FnOnce(&Path, &Registry, &Path) -> Result<()> + Send + 'static,
) -> Result<()> {
    let id = format!("vlean-gpu-window-{name}-{}", std::process::id());
    let dir = std::env::temp_dir().join(id);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    thread::Builder::new()
        .stack_size(crate::STACK)
        .spawn(move || {
            let temp = Scratch(dir);
            let export =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
            let path = temp.0.join("a.vreg");
            let (recorder, _) = Recorder::load(fs::File::open(&export)?)?;
            recorder.export_partitioned(&path, 2, SIZE, u64::MAX)?;
            run(&temp.0, &Registry::open(&path, DIRECTORY_LIMIT)?, &export)
        })?
        .join()
        .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}

fn inputs<'i>(
    registry: &'i dyn Source,
    kernel: &'i Kernel,
    programs: &'i vlean_gpu_witness::kernel::witness::compact::Programs,
    budget: Budget,
    forecast: Option<u64>,
) -> Inputs<'i> {
    Inputs {
        registry,
        kernel,
        programs,
        budget,
        forecast,
        keep_rows: true,
        certificates: Certificates::Direct,
        lanes: 1,
        fast: true,
    }
}

/// The batches in the order of the consumer, which refuses the one with the index `failing`.
/// Without `jobs` they are planned one after the other. Also returns the time of each phase.
fn plan(
    inputs: Inputs<'_>,
    export: &Path,
    dir: PathBuf,
    jobs: Option<usize>,
    failing: Option<usize>,
) -> Result<(Vec<AcceptedBatch>, Phases)> {
    let staged = Unfinished::create(dir)?;
    let mut seen = Vec::new();
    let mut consumer = |batch: AcceptedBatch| {
        assert_eq!(batch.index, seen.len());
        // Nothing is written ahead of its turn.
        assert_eq!(
            fs::read_dir(staged.dir.join("boundaries"))?.count(),
            seen.len() + 1
        );
        ensure!(Some(batch.index) != failing, "consumer stopped");
        seen.push(batch);
        Ok(())
    };
    let mut planner = Planner {
        dir: &staged.dir,
        inputs,
        inventory: Inventory::read(export)?,
        tree: Accumulator::default(),
        batches: Vec::new(),
        layout: Vec::new(),
        cells: FIRST_CELLS,
        certificates: Certificates::Direct,
        consumer: Some(&mut consumer),
        unsynced: files::Unsynced::default(),
        phases: Phases::default(),
        running: Arc::new(()),
        prefetch: false,
        cancel: &NEVER,
    };
    thread::scope(|scope| match jobs {
        None => planner.cut_all(scope),
        Some(jobs) => planner.cut_window(scope, jobs),
    })?;
    planner.inventory.check_complete()?;
    let phases = planner.phases;
    Ok((seen, phases))
}

#[test]
fn a_window_hands_over_the_batches_of_serial_planning() -> Result<()> {
    with_registry("order", |temp, registry, export| {
        let kernel = &Kernel::new();
        let programs = &kernel.programs()?;
        let capacity = |dag: &vlean_dag::Dag| dag.nodes() * 400;
        let smallest = registry.partitions().iter().map(capacity).min().unwrap();
        let whole = assemble(registry, 0..SIZE)?;
        let (shape, _, _) = kernel.measure(programs, whole, BUDGET, 0)?;
        // One MiB less than the first partition needs.
        let tight = Budget {
            host_mib: shape.host_mib() - 1,
            ..BUDGET
        };
        let first = capacity(&registry.partitions()[0]);
        for (name, budget, forecast) in [
            ("units", BUDGET, Some(1)),
            ("forecast", BUDGET, Some(smallest)),
            ("rows", BUDGET, None),
            ("miss", tight, Some(first)),
            ("miss-rows", tight, None),
        ] {
            let inputs = inputs(registry, kernel, programs, budget, forecast);
            let (serial, _) = plan(inputs, export, temp.join(name), None, None)?;
            if name == "units" {
                assert!(serial.iter().all(|batch| batch.batch.units.len() == 1));
            }
            if name.starts_with("miss") {
                assert!(serial[0].batch.units.end < SIZE);
            }
            // Slots only open during the wait for a candidate if that takes long enough.
            let slow = Inputs {
                registry: &Slow(registry),
                ..inputs
            };
            for (i, (inputs, jobs)) in [(inputs, 3), (inputs, 4), (slow, 3), (slow, 4)]
                .into_iter()
                .enumerate()
            {
                let dir = temp.join(format!("{name}-{i}"));
                let (window, phases) = plan(inputs, export, dir, Some(jobs), None)?;
                if name == "miss" && i >= 2 {
                    // The batches after a forecast that missed were planned in vain.
                    assert!(phases.0.contains_key("window_discard"));
                }
                assert_eq!(serial.len(), window.len(), "{name} with {jobs} jobs");
                for (a, b) in serial.iter().zip(&window) {
                    assert_eq!(a.batch, b.batch, "{name} with {jobs} jobs");
                    assert_eq!(format!("{:?}", a.measured), format!("{:?}", b.measured));
                }
            }
        }
        Ok(())
    })
}

#[test]
fn a_forecast_within_the_link_circuit_never_misses() -> Result<()> {
    with_registry("links", |temp, registry, export| {
        let mut kernel = Kernel::new();
        let programs = &kernel.programs()?;
        let capacity = |dag: &vlean_dag::Dag| dag.nodes() * 400;
        let forecast = registry.partitions().iter().map(capacity).min();
        let ends = |batches: &[AcceptedBatch]| -> Vec<usize> {
            batches.iter().map(|batch| batch.batch.units.end).collect()
        };
        let free = inputs(registry, &kernel, programs, BUDGET, forecast);
        let (free, _) = plan(free, export, temp.join("free"), None, None)?;

        // Every unit fits, and most pairs do not.
        let mut limit = 0;
        let mut published = 0;
        for unit in 0..registry.roots().len() {
            let batch = assemble(registry, unit..unit + 1)?;
            let counts = (batch.imports.len(), batch.exports.len());
            limit = limit.max(Kernel::link_hashes(published, counts.0, counts.1));
            published += counts.1;
        }
        kernel.link_limit = limit;
        let slow = &Slow(registry);
        let one = inputs(registry, &kernel, programs, BUDGET, forecast);
        let (serial, phases) = plan(one, export, temp.join("serial"), None, None)?;
        assert_ne!(ends(&free), ends(&serial));
        // Only the search after a miss counts rows.
        assert!(!phases.0.contains_key("rows"));
        let mut published = 0;
        for batch in &serial {
            assert_eq!(one.published(batch.batch.units.start)?, published);
            let declarations = batch.measured.declarations.as_ref().unwrap();
            published += declarations.exports.len();
        }

        let two = Inputs { lanes: 2, ..one };
        let slow = Inputs {
            registry: slow,
            ..one
        };
        for (i, (inputs, jobs)) in [
            (two, None),
            (one, Some(3)),
            (slow, Some(3)),
            (slow, Some(4)),
        ]
        .into_iter()
        .enumerate()
        {
            let dir = temp.join(format!("links-{i}"));
            let (batches, phases) = plan(inputs, export, dir, jobs, None)?;
            assert_eq!(serial.len(), batches.len());
            for (a, b) in serial.iter().zip(&batches) {
                assert_eq!(a.batch, b.batch);
                assert_eq!(format!("{:?}", a.measured), format!("{:?}", b.measured));
            }
            for phase in ["rows", "window_discard"] {
                assert!(!phases.0.contains_key(phase), "{phase}");
            }
        }
        Ok(())
    })
}

#[test]
fn an_error_of_the_consumer_ends_the_window() -> Result<()> {
    with_registry("error", |temp, registry, export| {
        let kernel = &Kernel::new();
        let programs = &kernel.programs()?;
        let inputs = inputs(registry, kernel, programs, BUDGET, Some(1));
        for failing in [0, 1, 4] {
            let dir = temp.join(failing.to_string());
            let error = plan(inputs, export, dir, Some(4), Some(failing)).err();
            let error = format!("{:#}", error.unwrap());
            assert!(error.contains("consumer stopped"), "{error}");
        }
        Ok(())
    })
}

/// A registry whose partitions take longer to open than the window waits between two looks.
struct Slow<'r>(&'r dyn Source);

impl Source for Slow<'_> {
    fn units(&self) -> usize {
        self.0.units()
    }
    fn partition_size(&self) -> usize {
        self.0.partition_size()
    }
    fn input_sha256(&self) -> [u8; 32] {
        self.0.input_sha256()
    }
    fn dag(&self, partition: usize) -> Result<&vlean_dag::Dag> {
        thread::sleep(3 * POLL);
        self.0.dag(partition)
    }
    fn roots(&self, partition: usize) -> Result<&[Root]> {
        self.0.roots(partition)
    }
    fn ready(&self, partition: usize) -> bool {
        self.0.ready(partition)
    }
    fn read_ahead(&self, partition: usize, stop: &AtomicBool) -> Result<()> {
        self.0.read_ahead(partition, stop)
    }
    fn finish(&self) -> Result<[u8; 32]> {
        self.0.finish()
    }
}

/// A registry whose partitions from `ready` on are not recorded yet.
struct Growing<'r> {
    registry: &'r dyn Source,
    ready: std::sync::atomic::AtomicUsize,
}

impl Source for Growing<'_> {
    fn units(&self) -> usize {
        self.registry.units()
    }
    fn partition_size(&self) -> usize {
        self.registry.partition_size()
    }
    fn input_sha256(&self) -> [u8; 32] {
        self.registry.input_sha256()
    }
    fn dag(&self, partition: usize) -> Result<&vlean_dag::Dag> {
        assert!(self.ready(partition), "waits for partition {partition}");
        self.registry.dag(partition)
    }
    fn roots(&self, partition: usize) -> Result<&[Root]> {
        assert!(self.ready(partition), "waits for partition {partition}");
        self.registry.roots(partition)
    }
    fn ready(&self, partition: usize) -> bool {
        partition < self.ready.load(Ordering::Relaxed)
    }
    fn read_ahead(&self, _: usize, _: &AtomicBool) -> Result<()> {
        bail!("not recorded")
    }
    fn finish(&self) -> Result<[u8; 32]> {
        self.registry.finish()
    }
}

fn starts(window: &Window<'_>) -> Vec<usize> {
    window.slots.iter().map(|slot| slot.start).collect()
}

#[test]
fn slots_follow_each_other_within_the_limits() -> Result<()> {
    with_registry("slots", |_, registry, _| {
        let kernel = &Kernel::new();
        let programs = &kernel.programs()?;
        let growing = &Growing {
            registry,
            ready: 1.into(),
        };
        // Every batch is one unit.
        let inputs = inputs(growing, kernel, programs, BUDGET, Some(1));
        let to = Filling {
            inputs,
            target: 1,
            calibrated: false,
            exact: None,
            room: u64::MAX,
            last: 0,
            cancel: &NEVER,
        };
        let sure = Guess {
            target: 1,
            calibrated: false,
            sure: true,
        };
        thread::scope(|scope| -> Result<()> {
            let (mut window, mut ahead) = (Window::new(4, 100), ReadAhead::new());
            // Wait for all selections, then nothing more can be opened.
            let settle = |window: &mut Window<'_>| {
                window.slots.iter_mut().for_each(Slot::wait);
            };
            let current = window.current(scope, inputs, 0, sure)?;
            let first = current.finish()?.unwrap();
            assert_eq!(first.selection.end, 1);
            for _ in 0..5 {
                window.fill(scope, &mut ahead, &to)?;
                settle(&mut window);
            }
            // The next one starts in a partition that is not recorded.
            assert_eq!(starts(&window), [1, 2]);
            growing.ready.store(usize::MAX, Ordering::Relaxed);
            for _ in 0..5 {
                window.fill(scope, &mut ahead, &to)?;
                settle(&mut window);
            }
            assert_eq!(starts(&window), [1, 2, 3]);
            assert_eq!(window.reservation(), 150);

            window.make_room(149);
            assert_eq!(starts(&window), [1, 2]);
            let full = Filling { room: 199, ..to };
            window.fill(scope, &mut ahead, &full)?;
            assert_eq!(starts(&window), [1, 2]);
            window.fill(scope, &mut ahead, &Filling { room: 200, ..to })?;
            assert_eq!(starts(&window), [1, 2, 3]);

            // The slot of the next batch is used, and one that starts elsewhere is not.
            let next = window.current(scope, inputs, 1, sure)?;
            assert!(!next.sure);
            assert_eq!(starts(&window), [2, 3]);
            assert!(window.current(scope, inputs, 4, sure)?.sure);
            assert!(window.slots.is_empty());
            Ok(())
        })
    })
}

#[test]
fn a_slot_is_used_only_for_the_candidate_of_serial_planning() -> Result<()> {
    with_registry("guess", |_, registry, _| {
        let kernel = &Kernel::new();
        let programs = &kernel.programs()?;
        let mut rows = Rows::new(registry, SIZE)?;
        assert_eq!(rows.last_within(u64::MAX)?, 2 * SIZE);
        let full = rows.get(2 * SIZE);
        assert!(rows.get(2 * SIZE - 1) < full);
        let by_rows = inputs(registry, kernel, programs, BUDGET, None);
        let forecast = inputs(registry, kernel, programs, BUDGET, Some(1));
        thread::scope(|scope| -> Result<()> {
            let run = |inputs, target, calibrated, sure| -> Result<_> {
                let guess = Guess {
                    target,
                    calibrated,
                    sure,
                };
                let slot = Slot::open(scope, inputs, SIZE, guess)?;
                let end = slot.end.clone();
                Ok((slot.finish()?, end.get().copied()))
            };
            // The target may change, but not the end that it selects.
            let (first, end) = run(by_rows, 10 * full, true, false)?;
            let mut selection = first.unwrap().selection;
            assert_eq!(end, Some(2 * SIZE));
            assert!(retarget(&mut selection, SIZE, full)?);
            assert_eq!(selection.search.target, full);
            assert!(!retarget(&mut selection, SIZE, full - 1)?);

            // Only a part of the partition would fit, or nothing was measured yet.
            for (target, calibrated) in [(full - 1, true), (full, false)] {
                let (first, end) = run(by_rows, target, calibrated, false)?;
                assert!(first.is_none() && end.is_none());
                // The current batch has a candidate in any case.
                let (first, end) = run(by_rows, target, calibrated, true)?;
                assert!(first.is_some());
                assert_eq!(end.is_some(), calibrated);
            }

            // The graph alone determines a forecast.
            let (first, end) = run(forecast, 10 * full, false, false)?;
            let mut selection = first.unwrap().selection;
            assert_eq!(end, Some(SIZE + 1));
            assert!(retarget(&mut selection, SIZE, 1)?);
            Ok(())
        })
    })
}
