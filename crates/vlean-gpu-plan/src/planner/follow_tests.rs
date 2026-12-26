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

/// The plan directory, the batches handed over and the result.
type Followed = (PathBuf, usize, Result<Phases>);

/// A finished registry of four partitions, and a copy that grows as if it were still recorded.
struct Recording {
    dir: Scratch,
    export: PathBuf,
    bytes: Vec<u8>,
    /// Ends of the partitions in the file.
    ends: Vec<usize>,
}

impl Recording {
    fn whole(&self) -> PathBuf {
        self.dir.0.join("whole.vreg")
    }

    fn live(&self) -> PathBuf {
        self.dir.0.join("live.vreg")
    }

    /// Append `bytes` up to `end` to the copy.
    fn grow(&self, bytes: &[u8], end: usize) -> Result<()> {
        let file = fs::OpenOptions::new().append(true).open(self.live())?;
        let start = file.metadata()?.len() as usize;
        (&file).write_all(&bytes[start..end])?;
        Ok(())
    }

    /// Plan the copy, which has only its first partition at the start. Every further partition of
    /// `bytes` is there only once the batches before it were handed over, and the last checksum
    /// only after the last batch.
    fn follow(&self, name: &str, bytes: &[u8], mode: Mode<'_>) -> Result<Followed> {
        let _ = fs::remove_file(self.live());
        fs::File::create(self.live())?;
        self.grow(bytes, self.ends[0])?;
        let whole = Registry::open(&self.whole(), DIRECTORY_LIMIT)?;
        let (size, units) = (whole.partition_size(), whole.roots().len());
        let mut seen = 0;
        let mut consumer = |accepted: AcceptedBatch| {
            assert_eq!(accepted.index, seen);
            seen += 1;
            let end = accepted.batch.units.end;
            if end == units {
                self.grow(bytes, bytes.len())?;
            } else if end.is_multiple_of(size) {
                self.grow(bytes, self.ends[end / size])?;
            }
            Ok(())
        };
        let (dir, result) = self.fill(name, &self.live(), Some(&mut consumer), mode)?;
        Ok((dir, seen, result))
    }

    fn fill(
        &self,
        name: &str,
        registry: &Path,
        consumer: Option<Accept<'_>>,
        mode: Mode<'_>,
    ) -> Result<(PathBuf, Result<Phases>)> {
        let mut staged = Unfinished::create(self.dir.0.join(name))?;
        staged.keep = true;
        let dir = staged.dir.clone();
        let certificates = Certificates::Memory;
        let result = match consumer {
            Some(consumer) => {
                let mut accept = |batch| consumer(batch);
                fill(
                    registry,
                    &self.export,
                    &dir,
                    BUDGET,
                    certificates,
                    Some(&mut accept),
                    mode,
                )
            }
            None => fill(
                registry,
                &self.export,
                &dir,
                BUDGET,
                certificates,
                None,
                mode,
            ),
        };
        Ok((dir, result.map(|(_, phases)| phases)))
    }
}

fn with_recording(
    name: &str,
    run: impl FnOnce(&Recording) -> Result<()> + Send + 'static,
) -> Result<()> {
    let dir = std::env::temp_dir().join(format!("vlean-gpu-follow-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir(&dir)?;
    thread::Builder::new()
        .stack_size(crate::STACK)
        .spawn(move || {
            let dir = Scratch(dir);
            let export =
                Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
            let path = dir.0.join("whole.vreg");
            let (recorder, _) = Recorder::load(fs::File::open(&export)?)?;
            recorder.export_partitioned(&path, 2, 3, u64::MAX)?;
            let registry = Registry::open(&path, DIRECTORY_LIMIT)?;
            let mut end = registry.partitions()[0].file_offset() as usize;
            let ends = registry
                .partitions()
                .iter()
                .map(|dag| {
                    end += dag.directory().file_len() as usize;
                    end
                })
                .collect();
            let bytes = fs::read(&path)?;
            assert_eq!(bytes.len(), end + 32);
            run(&Recording {
                dir,
                export,
                bytes,
                ends,
            })
        })?
        .join()
        .unwrap()
}

fn mode(follow: Option<Duration>) -> Mode<'static> {
    Mode {
        // Neither the second lane nor prefetching may wait for the recorder.
        jobs: if follow.is_some() { 2 } else { 1 },
        fast: false,
        prefetch: follow.is_some(),
        follow,
        cancel: &NEVER,
    }
}

const TIMEOUT: Option<Duration> = Some(Duration::from_secs(20));

#[test]
fn following_the_recorder_gives_the_same_plan() -> Result<()> {
    with_recording("same", |recording| {
        let (whole, result) = recording.fill("whole", &recording.whole(), None, mode(None))?;
        result?;
        for fast in [false, true] {
            let mode = Mode {
                fast,
                ..mode(TIMEOUT)
            };
            let (live, seen, result) =
                recording.follow(&format!("live-{fast}"), &recording.bytes, mode)?;
            let phases = result?.0;
            assert!(seen >= 4);
            // The next partition is never there, so only the wait in its place remains.
            assert!(phases.contains_key("follow_wait") && !phases.contains_key("lane_wait"));
            for file in ["plan.json", "layout.json", "plan.sha256"] {
                assert_eq!(fs::read(whole.join(file))?, fs::read(live.join(file))?);
            }
        }
        // With a recorder that is ahead, the second lane is used.
        let (done, result) = recording.fill("done", &recording.whole(), None, mode(TIMEOUT))?;
        assert!(result?.0.contains_key("lane_wait"));
        for file in ["plan.json", "layout.json", "plan.sha256"] {
            assert_eq!(fs::read(whole.join(file))?, fs::read(done.join(file))?);
        }
        Ok(())
    })
}

#[test]
fn a_registry_with_an_invalid_checksum_is_never_sealed() -> Result<()> {
    with_recording("invalid", |recording| {
        // The checksum over all partitions is wrong, so every batch was handed over.
        let mut bytes = recording.bytes.clone();
        *bytes.last_mut().unwrap() ^= 1;
        let (dir, seen, result) = recording.follow("outer", &bytes, mode(TIMEOUT))?;
        let error = format!("{:#}", result.err().unwrap());
        assert!(error.contains("finish the registry"), "{error}");
        assert!(seen >= 4);
        assert!(!dir.join("plan.sha256").exists() && !dir.join("plan.json").exists());

        // Nothing of an invalid partition is handed over.
        let mut bytes = recording.bytes.clone();
        bytes[recording.ends[1] - 1] ^= 1;
        let (dir, seen, result) =
            recording.follow("inner", &bytes, mode(Some(Duration::from_secs(2))))?;
        let error = format!("{:#}", result.err().unwrap());
        assert!(error.contains("follow registry partition 1"), "{error}");
        assert!(seen >= 1);
        let boundaries = fs::read_dir(dir.join("boundaries"))?.count();
        assert_eq!(boundaries, seen);
        assert!(!dir.join("plan.sha256").exists());
        Ok(())
    })
}

#[test]
fn a_recorder_that_stops_is_an_error() -> Result<()> {
    with_recording("stops", |recording| {
        fs::write(recording.live(), &recording.bytes)?;
        let file = fs::OpenOptions::new().write(true).open(recording.live())?;
        file.set_len(recording.ends[1] as u64 - 1)?;
        let mode = mode(Some(Duration::from_millis(500)));
        let (dir, result) = recording.fill("out", &recording.live(), None, mode)?;
        let error = format!("{:#}", result.err().unwrap());
        assert!(error.contains("follow registry partition 1"), "{error}");
        assert!(!dir.join("plan.sha256").exists());
        Ok(())
    })
}

#[test]
fn an_invalid_partition_read_ahead_fails_in_its_place() -> Result<()> {
    with_recording("ahead", |recording| {
        let units = Registry::open(&recording.whole(), DIRECTORY_LIMIT)?.partition_size();
        // Everything is there from the start, and partition 2 is invalid.
        let mut bytes = recording.bytes.clone();
        bytes[recording.ends[2] - 1] ^= 1;
        fs::write(recording.live(), &bytes)?;
        let mut end = 0;
        let mut consumer = |accepted: AcceptedBatch| {
            end = accepted.batch.units.end;
            Ok(())
        };
        let (dir, result) =
            recording.fill("out", &recording.live(), Some(&mut consumer), mode(TIMEOUT))?;
        let error = format!("{:#}", result.err().unwrap());
        assert!(error.contains("follow registry partition 2"), "{error}");
        assert_eq!(end, 2 * units);
        assert!(!dir.join("plan.sha256").exists());
        Ok(())
    })
}

#[test]
fn a_partition_is_counted_once_after_a_cancelled_read() -> Result<()> {
    with_recording("retry", |recording| {
        fs::write(recording.live(), &recording.bytes[..recording.ends[1] - 1])?;
        let live = recording.live();
        let registry = &Following::open(&live, DIRECTORY_LIMIT, Duration::from_secs(20), &NEVER)?;
        thread::scope(|scope| -> Result<()> {
            let mut ahead = ReadAhead::new();
            ahead.advance(scope, registry, 0)?;
            ahead.join();
            assert!(registry.ready(0));
            // Not past the limit.
            ahead.advance(scope, registry, 0)?;
            assert!(ahead.running.is_none());

            let clock = Instant::now();
            ahead.advance(scope, registry, 3)?;
            // Verified partitions can be used during the wait.
            registry.dag(0)?;
            assert!(!registry.ready(1));
            ahead.stop();
            assert!(clock.elapsed() < Duration::from_secs(10));
            // Nothing is read past a partition that failed.
            ahead.advance(scope, registry, 3)?;
            assert!(ahead.running.is_none() && !registry.ready(1));

            recording.grow(&recording.bytes, recording.bytes.len())?;
            registry.dag(1)?;
            ahead.advance(scope, registry, 3)?;
            ahead.join();
            assert!(registry.ready(2) && !registry.ready(3));
            Ok(())
        })?;
        let whole = Registry::open(&recording.whole(), DIRECTORY_LIMIT)?;
        assert_eq!(registry.finish()?, whole.checksum());
        let fresh = Following::open(&recording.whole(), DIRECTORY_LIMIT, Duration::ZERO, &NEVER)?;
        fresh.finish()?;
        assert_eq!(registry.counted(), fresh.counted());
        Ok(())
    })
}

#[test]
fn a_failure_ends_every_wait_for_the_recorder() -> Result<()> {
    with_recording("cancel", |recording| {
        let long = Some(Duration::from_secs(600));
        let clock = Instant::now();
        // The consumer fails while the next partition is awaited in the background.
        fs::write(recording.live(), &recording.bytes[..recording.ends[0]])?;
        let mut consumer = |_: AcceptedBatch| bail!("consumer stopped");
        let (_, result) = recording.fill(
            "consumer",
            &recording.live(),
            Some(&mut consumer),
            mode(long),
        )?;
        let error = format!("{:#}", result.err().unwrap());
        assert!(error.contains("consumer stopped"), "{error}");

        // Cancelled while waiting for the header, a partition and the checksum.
        let last = recording.ends[3];
        for (name, length) in [
            ("header", 0),
            ("partition", recording.ends[0]),
            ("seal", last),
        ] {
            fs::write(recording.live(), &recording.bytes[..length])?;
            let cancel = AtomicBool::new(false);
            let (dir, result) = thread::scope(|scope| {
                scope.spawn(|| {
                    thread::sleep(Duration::from_secs(2));
                    cancel.store(true, Ordering::Relaxed);
                });
                let mode = Mode {
                    cancel: &cancel,
                    ..mode(long)
                };
                recording.fill(name, &recording.live(), None, mode)
            })?;
            let error = format!("{:#}", result.err().unwrap());
            assert!(error.contains("cancelled"), "{name}: {error}");
            assert!(!dir.join("plan.sha256").exists());
        }
        assert!(clock.elapsed() < Duration::from_secs(300));
        Ok(())
    })
}
