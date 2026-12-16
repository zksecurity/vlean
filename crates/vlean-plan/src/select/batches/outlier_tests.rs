use super::*;

#[test]
fn streaming_isolates_large_admissions_before_discounting_shared_work() -> Result<()> {
    let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
    let source = Source::new(&export)?;
    let mut units = units(&source, &Coverage::default())?;
    units.truncate(5);
    for (unit, rows) in units.iter_mut().zip([10, 500, 501, 10, 10]) {
        unit.work = Work::new(rows, 0);
    }
    let budget = Budget {
        rows: 1001,
        memory_mib: 10240,
    };
    let selection = Selection::default();
    assert_eq!(
        ranges(&units, budget, &selection, true),
        [vec![0, 1], vec![2], vec![3, 4]]
    );
    assert_eq!(
        ranges(&units, budget, &selection, false),
        [vec![0, 1, 2, 3, 4]]
    );
    Ok(())
}

#[test]
fn early_publications_release_slots_and_survive_pool_restart() {
    let mut discovery = Discovery::new(&[], &[], 0, 1000);
    discovery.dispatched(9, 2);
    discovery.publish(9);
    discovery.publish(1);
    assert_eq!(discovery.window_end(0, 4), 6);
    discovery.restart();
    assert_eq!(discovery.ahead(), 2);
    assert!(!discovery.advance(0));
    assert!(discovery.advance(1));
    assert!(discovery.take_published(1));
    assert!(!discovery.take_published(1));
    assert_eq!(discovery.window_end(2, 4), 7);
    assert!(discovery.advance(9));
    assert!(discovery.take_published(9));
    assert_eq!(discovery.ahead(), 0);
    assert_eq!(discovery.window_end(10, 4), 14);
}

#[test]
fn capped_admission_reports_live_rows_since_the_failed_unit_started() -> Result<()> {
    let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
    let mut source = Source::new(&export)?;
    let units = units(&source, &Coverage::default())?;
    // PhaseA unit 0 is an axiom and unit 2 is the larger polyId definition.
    let indices = [0, 2];
    let cap = (1..=64)
        .find(|&cap| source.emit_recording(&[0], Some(cap), None).is_ok())
        .expect("the baseP axiom should fit in 64 live rows");
    let budget = |rows| Budget {
        rows,
        memory_mib: 10_240,
    };
    let mut attempt = |rows, record_rows| {
        record(
            &mut source,
            0,
            &indices,
            budget(rows),
            &Selection {
                record_rows,
                ..Selection::default()
            },
            None,
            None,
            &units,
            Attempt::default(),
        )
        .map(|reply| reply.outcome)
    };
    assert!(matches!(
        attempt(2 * cap, None)?,
        Outcome::Outlier { unit: 2, rows, soft: false } if rows == cap
    ));
    assert!(matches!(attempt(2 * cap - 1, None)?, Outcome::Budget(_)));
    assert!(matches!(
        attempt(2 * cap, Some(2 * cap))?,
        Outcome::Budget(_)
    ));
    Ok(())
}

#[test]
fn soft_limit_stops_inside_an_admission_and_retries_with_the_singleton_cap() -> Result<()> {
    let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
    let mut source = Source::new(&export)?;
    let units = units(&source, &Coverage::default())?;
    let limit = (1..=64)
        .find(|&cap| source.emit_recording(&[0], Some(cap), None).is_ok())
        .expect("baseP fits in 64 live rows");
    let budget = Budget {
        rows: 250_000,
        memory_mib: 10_240,
    };
    let soft = Attempt {
        isolate_outliers: true,
        soft_rows: Some(limit),
        ..Attempt::default()
    };
    let dir = std::env::temp_dir().join(format!("vlean-soft-outlier-{}", std::process::id()));
    let cache = pipeline::Candidates::new(&dir)?;
    let mut attempt = |indices: &[usize], selection: &Selection, attempt| {
        record(
            &mut source,
            0,
            indices,
            budget,
            selection,
            Some(&cache),
            None,
            &units,
            attempt,
        )
    };
    let selection = Selection::default();
    assert!(matches!(
        attempt(&[0, 2], &selection, soft)?.outcome,
        Outcome::Outlier { unit: 2, rows, soft: true } if rows == limit
    ));
    let cap = recording_cap(&[0, 2], budget, &selection);
    assert!(cache
        .read_recording::<Outcome>(&[0, 2], cap, budget.rows)?
        .is_none());
    assert!(matches!(
        attempt(&[2], &selection, soft)?.outcome,
        Outcome::Recorded { rows, extended_recording: false, .. } if rows > limit
    ));
    assert!(matches!(
        attempt(
            &[0, 2],
            &Selection {
                record_rows: Some(budget.rows),
                ..Selection::default()
            },
            soft
        )?
        .outcome,
        Outcome::Recorded { .. }
    ));
    let checkpoint = attempt(&[0, 2], &selection, soft)?;
    assert!(checkpoint.cached && matches!(checkpoint.outcome, Outcome::Recorded { .. }));
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn soft_limit_scales_with_the_per_unit_share_of_the_batch() {
    let attempt = Attempt {
        isolate_outliers: true,
        ..Attempt::default()
    };
    let selection = Selection::default();
    assert_eq!(
        attempt.admission_row_limit(1_000_000, 2, &selection),
        Some(500_000)
    );
    assert_eq!(
        attempt.admission_row_limit(1_000_000, 12, &selection),
        Some(83_334)
    );
    assert_eq!(
        attempt.admission_row_limit(1_000_000, 64, &selection),
        Some(65_536)
    );
    assert_eq!(attempt.admission_row_limit(50_000, 64, &selection), None);
    assert_eq!(attempt.admission_row_limit(1_000_000, 1, &selection), None);
}

#[test]
fn discovery_charges_distant_ranges_to_the_window_until_the_cursor_passes() -> Result<()> {
    let export = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/PhaseA.ndjson");
    let source = Source::new(&export)?;
    let mut units = units(&source, &Coverage::default())?;
    for unit in &mut units {
        unit.work = Work::new(1, 0);
    }
    units[6].work = Work::new(900, 0);
    let groups = (0..units.len()).map(|i| vec![i]).collect::<Vec<_>>();
    let mut discovery = Discovery::new(&groups, &units, 1, 1000);
    let mut next = 1;
    let mut order = Vec::new();
    let empty = BTreeMap::new();
    while next < groups.len() {
        if discovery.advance(next) {
            next += 1;
            continue;
        }
        let job = discovery.choose(next, false, &empty);
        discovery.dispatched(job, next);
        order.push(job);
        next += usize::from(job == next);
        assert_eq!(next - 1 + discovery.ahead(), order.len());
    }
    assert_eq!(order[..5], [1, 6, 2, 3, 9]);
    order.sort_unstable();
    assert_eq!(order, (1..units.len()).collect::<Vec<_>>());
    assert_eq!(discovery.ahead(), 0);
    Ok(())
}

#[test]
fn both_sides_of_an_outlier_reuse_the_same_singleton_request() {
    for unit in [3, 5, 9] {
        let reply = Reply {
            index: 0,
            indices: vec![3, 4, 5, 8, 9],
            outcome: Outcome::Outlier {
                unit,
                rows: 80,
                soft: false,
            },
            cached: false,
            timings: RecordingTimings::default(),
        };
        let mut splits = SplitQueue::default();
        splits.scheduled.insert(vec![unit], 1);
        splits.offer(&reply);
        let buffered = BTreeMap::from([(0, reply), (1, discovery::probe(1, unit))]);
        let mut pending = VecDeque::new();
        let mut next = 2;
        splits.replenish(&buffered, &mut pending, &mut next, 8, 9, true);
        let group = &buffered[&0].indices;
        assert!(pending.iter().all(|request| !request.units.contains(&unit)));
        assert_eq!(splits.scheduled[&vec![unit]], 1);
        let parts = discovery::partition(group, unit).collect::<Vec<_>>();
        assert_eq!(parts.concat(), *group);
        assert_eq!(parts.len(), pending.len() + 1);
        assert!(parts
            .iter()
            .all(|part| splits.scheduled.contains_key(*part)));

        let mut ordered = SplitQueue::default();
        ordered.offer(&buffered[&0]);
        pending.clear();
        ordered.replenish(&buffered, &mut pending, &mut next, 8, 9, false);
        assert_eq!(pending[0].units, [3, 4]);
        assert_eq!(pending[1].units, [5, 8, 9]);
    }
}

#[test]
fn partition_reuses_both_sides_after_the_singleton_publishes() {
    let parts = discovery::partition(&[3, 4, 8, 9], 5).collect::<Vec<_>>();
    assert_eq!(parts, [&[3, 4], &[8, 9]]);
}
