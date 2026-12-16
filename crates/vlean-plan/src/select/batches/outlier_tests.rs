use super::*;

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
fn soft_limit_targets_dense_units_regardless_of_batch_length() {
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
        attempt.admission_row_limit(250_001, 12, &selection),
        Some(125_001)
    );
    assert_eq!(
        attempt.admission_row_limit(1_000_000, 64, &selection),
        Some(500_000)
    );
    assert_eq!(attempt.admission_row_limit(50_000, 64, &selection), None);
    assert_eq!(attempt.admission_row_limit(1_000_000, 1, &selection), None);
}
