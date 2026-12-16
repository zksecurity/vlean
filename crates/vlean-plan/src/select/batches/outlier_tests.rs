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
        Outcome::Outlier { unit: 2, rows } if rows == cap
    ));
    assert!(matches!(attempt(2 * cap - 1, None)?, Outcome::Budget(_)));
    assert!(matches!(
        attempt(2 * cap, Some(2 * cap))?,
        Outcome::Budget(_)
    ));
    Ok(())
}
