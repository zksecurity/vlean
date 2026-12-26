use super::*;
use crate::{registry::Registry, Recorder};
use std::{
    path::{Path, PathBuf},
    sync::atomic::AtomicUsize,
    time::{Duration, Instant},
};

const INPUT: &str = include_str!("../../../../../tests/lean/NatArithmetic.ndjson");

struct Output(PathBuf);

impl Output {
    fn new(name: &str) -> Result<Self> {
        let name = format!("vlean-parallel-{name}-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        std::fs::create_dir(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Wait for something that another thread does, but not forever.
fn wait(what: &str, done: impl Fn() -> bool) {
    let start = Instant::now();
    while !done() {
        assert!(start.elapsed() < Duration::from_secs(60), "{what}");
        std::thread::sleep(Duration::from_millis(1));
    }
}

fn commit_all<T>(out: &mut Finished<'_, T>, count: usize) -> Result<()> {
    (0..count).try_for_each(|_| out.commit(|_| Ok(())))
}

#[test]
fn pools_divide_the_workers() {
    assert_eq!(split(48, 4), [12; 4]);
    assert_eq!(split(7, 3), [3, 2, 2]);
    assert_eq!(split(2, 8), [1, 1]);
    assert_eq!(split(5, 1), [5]);
    for workers in 1..20 {
        for jobs in 1..20 {
            let pools = split(workers, jobs);
            assert_eq!(pools.iter().sum::<usize>(), workers);
            assert_eq!(pools.len(), jobs.min(workers));
            assert!(pools.iter().all(|&size| size > 0));
        }
    }
}

/// Hold the first partition until the others have gone as far as they may.
#[test]
fn a_slow_partition_leaves_a_bounded_number_waiting() -> Result<()> {
    const COUNT: usize = 20;
    let window = window(3);
    let started = AtomicUsize::new(0);
    let committed = AtomicUsize::new(0);
    let finished = AtomicUsize::new(0);
    let mut order = Vec::new();
    run(
        &mut [(); 3],
        COUNT,
        window,
        |_, i, _| {
            started.fetch_add(1, Relaxed);
            assert!(i < committed.load(Relaxed) + window);
            if i == 0 {
                wait("the other pools stopped early", || {
                    finished.load(Relaxed) == window - 1
                });
                // Give them a chance to go too far.
                std::thread::sleep(Duration::from_millis(50));
                assert_eq!(started.load(Relaxed), window);
            }
            finished.fetch_add(1, Relaxed);
            Ok(Some(i))
        },
        |out| {
            (0..COUNT).try_for_each(|_| {
                out.commit(|i| {
                    order.push(i);
                    committed.fetch_add(1, Relaxed);
                    Ok(())
                })
            })
        },
    )?;
    assert_eq!(order, (0..COUNT).collect::<Vec<_>>());
    Ok(())
}

/// The output does not wait for later partitions.
#[test]
fn a_finished_partition_is_committed_while_others_run() -> Result<()> {
    let committed = AtomicUsize::new(0);
    run(
        &mut [(); 2],
        2,
        4,
        |_, i, _| {
            if i == 1 {
                wait("no commit", || committed.load(Relaxed) == 1);
            }
            Ok(Some(()))
        },
        |out| {
            (0..2).try_for_each(|_| {
                out.commit(|()| {
                    committed.fetch_add(1, Relaxed);
                    Ok(())
                })
            })
        },
    )
}

#[test]
fn a_failure_stops_running_and_waiting_pools() {
    // Partition 0 only ends when it is told to stop, one pool waits for room
    // and the calling thread waits for partition 0.
    let started = AtomicUsize::new(0);
    let error = run(
        &mut [(); 3],
        100,
        3,
        |_, i, stop| {
            started.fetch_add(1, Relaxed);
            match i {
                0 => {
                    wait("not cancelled", || stop.load(Relaxed));
                    Ok(None)
                }
                2 => {
                    wait("partition 1", || started.load(Relaxed) == 3);
                    eyre::bail!("bad partition")
                }
                _ => Ok(Some(())),
            }
        },
        |out| commit_all(out, 100),
    )
    .unwrap_err();
    assert_eq!(error.to_string(), "bad partition");
    assert_eq!(started.load(Relaxed), 3);
}

#[test]
fn the_earliest_failure_is_reported() {
    let error = run(
        &mut [(); 2],
        2,
        4,
        |_, i, stop| -> Result<Option<()>> {
            if i == 0 {
                wait("not cancelled", || stop.load(Relaxed));
            }
            eyre::bail!("partition {i}")
        },
        |out| commit_all(out, 2),
    )
    .unwrap_err();
    assert_eq!(error.to_string(), "partition 0");
}

#[test]
fn a_failed_commit_stops_the_pools() {
    let error = run(
        &mut [(); 2],
        100,
        4,
        |_, i, stop| {
            if i > 0 {
                wait("not cancelled", || stop.load(Relaxed));
                return Ok(None);
            }
            Ok(Some(()))
        },
        |out| out.commit(|()| Err(eyre!("disk full"))),
    )
    .unwrap_err();
    assert_eq!(error.to_string(), "disk full");
}

#[test]
fn a_panic_stops_the_pools() {
    let result = std::panic::catch_unwind(|| {
        run(
            &mut [(); 2],
            100,
            4,
            |_, i, stop| {
                assert!(i != 1, "bad pool");
                wait("not cancelled", || stop.load(Relaxed));
                Ok(None::<()>)
            },
            |out| commit_all(out, 100),
        )
    });
    let panic = result.unwrap_err();
    assert_eq!(panic.downcast_ref::<&str>(), Some(&"bad pool"));
}

fn entries(dir: &Path) -> Result<usize> {
    Ok(std::fs::read_dir(dir)?.count())
}

#[test]
fn the_library_does_not_depend_on_the_pools() -> Result<()> {
    const SMALL: &str = include_str!("../../../../../tests/lean/InitSelected.ndjson");
    let tmp = Output::new("identical")?;
    let path = tmp.0.join("graph.vreg");
    for (input, size, runs) in [
        // Workers, pools and the slot limit.
        (
            INPUT,
            37,
            &[(2, 2, u64::MAX), (7, 3, 0), (4, 64, 1 << 20)][..],
        ),
        (SMALL, 1, &[(6, 3, u64::MAX)]),
        (SMALL, usize::MAX, &[(3, 3, u64::MAX)]),
    ] {
        let (recorder, _) = Recorder::load(input.as_bytes())?;
        let expected = tmp.0.join("expected.vreg");
        let stats = recorder.export_with(&expected, 3, size, u64::MAX, 1)?;
        let bytes = std::fs::read(&expected)?;
        for &(workers, jobs, index) in runs {
            assert_eq!(
                recorder.export_with(&path, workers, size, index, jobs)?,
                stats
            );
            assert!(std::fs::read(&path)? == bytes, "{size} {workers} {jobs}");
            assert_eq!(entries(&tmp.0)?, 2);
            std::fs::remove_file(&path)?;
        }
        let registry = Registry::open(&expected, 1 << 24)?;
        assert_eq!(registry.stats(), &stats);
        let units = recorder.declarations().len();
        assert_eq!(registry.partitions().len(), units.div_ceil(size));
        std::fs::remove_file(&expected)?;
    }
    Ok(())
}

/// The prover reads partitions while the recorder appends more of them.
#[test]
fn a_reader_can_follow_the_library() -> Result<()> {
    let (recorder, _) = Recorder::load(INPUT.as_bytes())?;
    let tmp = Output::new("follow")?;
    let path = tmp.0.join("graph.vreg");
    let digest = std::thread::scope(|scope| -> Result<_> {
        let follow = scope.spawn(|| -> Result<_> {
            wait("no output", || path.exists());
            let timeout = Duration::from_secs(60);
            let library = vlean_dag::FollowingLibrary::open(&path, 1 << 24, timeout)?;
            for i in 0..library.units().div_ceil(library.partition_size()) {
                library.partition(i)?.reader().check()?;
            }
            library.finish()
        });
        recorder.export_with(&path, 4, 50, u64::MAX, 3)?;
        follow.join().unwrap()
    })?;
    assert_eq!(Registry::open(&path, 1 << 24)?.checksum(), digest);
    Ok(())
}

#[test]
fn a_bad_unit_fails_the_export_and_leaves_no_scratch_files() -> Result<()> {
    // Replace the proof of a theorem by its type, in the middle and at the end.
    let lines: Vec<_> = INPUT.lines().collect();
    let theorems: Vec<_> = (0..lines.len())
        .filter(|&i| lines[i].contains("\"thm\":"))
        .collect();
    let tmp = Output::new("failure")?;
    for (i, at) in [theorems[theorems.len() / 2], *theorems.last().unwrap()]
        .into_iter()
        .enumerate()
    {
        let mut row: serde_json::Value = serde_json::from_str(lines[at])?;
        row["thm"]["value"] = row["thm"]["type"].clone();
        let row = row.to_string();
        let mut input = lines.clone();
        input[at] = &row;
        let (recorder, _) = Recorder::load(input.join("\n").as_bytes())?;
        let path = tmp.0.join(format!("{i}.vreg"));
        let error = recorder.export_with(&path, 4, 20, u64::MAX, 3).unwrap_err();
        assert!(
            format!("{error:#}").contains("declaration type mismatch"),
            "{error:#}"
        );
        assert!(Registry::open(&path, 1 << 24).is_err());
        assert_eq!(entries(&tmp.0)?, i + 1);
    }
    Ok(())
}
