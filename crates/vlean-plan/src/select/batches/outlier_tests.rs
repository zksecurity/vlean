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

#[test]
fn measured_mathlib_layouts() {
    use crate::cut::KernelShape;
    use LayoutTier::{Ceiling, Intermediate};
    let ceiling = Budget {
        rows: 5_000_000,
        memory_mib: 131_072,
    };
    let policy = LayoutPolicy {
        version: LayoutPolicy::VERSION,
        ordinary: Budget {
            rows: 1_000_000,
            memory_mib: 32_768,
        },
    };
    // Measured on the same prefix of Mathlib. Bar complex fits by rows
    // alone. The eight intervening units must be regrouped.
    for (name, units, rows, padded_cells, gkr_leaves, interaction_slots, expected) in [
        (
            "Bar complex",
            1,
            847_260,
            316_358_016,
            1 << 26,
            61_929_120,
            Some(Intermediate),
        ),
        (
            "QuasiFinite.trans",
            1,
            4_295_904,
            1_043_869_830,
            1 << 28,
            261_623_216,
            Some(Ceiling),
        ),
        (
            "intervening units",
            8,
            1_190_302,
            347_819_342,
            1 << 27,
            75_302_976,
            None,
        ),
        (
            "prime fiber",
            1,
            1_725_551,
            500_636_776,
            1 << 27,
            122_716_928,
            Some(Intermediate),
        ),
        (
            "ramification",
            1,
            1_057_431,
            333_938_218,
            1 << 27,
            70_928_432,
            Some(Intermediate),
        ),
        (
            "tensor",
            1,
            1_142_582,
            295_666_668,
            1 << 27,
            68_671_408,
            Some(Intermediate),
        ),
    ] {
        let shape = KernelShape {
            padded_cells,
            gkr_leaves,
            interaction_slots,
            ..Default::default()
        };
        let result = choose_layout(units, false, rows, shape, ceiling, Some(policy));
        if let Some(tier) = expected {
            assert_eq!(result.unwrap(), tier, "{name}");
        } else {
            assert!(result.unwrap_err().is::<BudgetLimit>(), "{name}");
        }
        assert!(
            choose_layout(units, false, rows, shape, policy.ordinary, None).is_err(),
            "{name}"
        );
        assert!(
            choose_layout(units, true, rows, shape, ceiling, Some(policy)).is_err(),
            "{name}"
        );
    }
}

#[test]
fn restart_reuses_a_singleton_above_the_ordinary_row_limit() -> Result<()> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/IdProof.ndjson");
    let dir = std::env::temp_dir().join(format!("vlean-whole-restart-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let ceiling = Budget {
        rows: 250,
        memory_mib: 4096,
    };
    let selection = Selection {
        layout: LayoutPolicy::new(ceiling, Some(12), None)?,
        ..Selection::default()
    };
    let attempt = |restart: bool| -> Result<_> {
        let mut src = Source::new(&path)?;
        let units = units(&src, &Coverage::default())?;
        let cache = pipeline::Candidates::new(&dir)?;
        let reply = record_with_replay(
            &mut src,
            0,
            &[0],
            ceiling,
            &selection,
            Some(&cache),
            Some(&dir),
            &units,
            Attempt::default(),
            |cert| {
                assert!(!restart, "a completed recording was repeated");
                Ok(vlean_refcheck::check(cert)?)
            },
        )?;
        assert_eq!(reply.cached, restart);
        let Outcome::Recorded {
            rows,
            shape,
            imports,
            exports,
            ..
        } = reply.outcome
        else {
            eyre::bail!("expected a whole recording")
        };
        assert!(rows > 12 && rows <= ceiling.rows);
        Ok((rows, shape, imports, exports))
    };
    let original = attempt(false)?;
    assert_eq!(attempt(true)?, original);
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}

#[test]
fn speculative_singletons_wait_to_write_cut_archives() -> Result<()> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/lean/IdProof.ndjson");
    let mut src = Source::new(&path)?;
    let units = units(&src, &Coverage::default())?;
    for rows in [13, 250] {
        let dir =
            std::env::temp_dir().join(format!("vlean-deferred-cut-{}-{rows}", std::process::id()));
        std::fs::create_dir(&dir)?;
        let cache = pipeline::Candidates::new(&dir)?;
        let ceiling = Budget {
            rows,
            memory_mib: 4096,
        };
        let selection = Selection {
            layout: LayoutPolicy::new(ceiling, Some(12), None)?,
            ..Selection::default()
        };
        let mut run = |whole_only| {
            record_with_replay(
                &mut src,
                0,
                &[0],
                ceiling,
                &selection,
                Some(&cache),
                Some(&dir),
                &units,
                Attempt {
                    extended: true,
                    whole_only,
                    machine_mib: Some(1),
                    ..Attempt::default()
                },
                |cert| {
                    assert!(whole_only || rows == 13, "staged recording was repeated");
                    Ok(vlean_refcheck::check(cert)?)
                },
            )
        };
        let early = run(true)?;
        assert!(!dir.join("jobs").exists());
        if rows == 13 {
            assert!(matches!(early.outcome, Outcome::Escalate));
        } else {
            assert!(matches!(early.outcome, Outcome::Recorded { .. }));
            let retry = run(true)?;
            assert!(retry.cached);
            assert!(matches!(retry.outcome, Outcome::Recorded { .. }));
            assert!(!dir.join("jobs").exists());
        }
        let placed = run(false)?;
        assert_eq!(placed.cached, rows == 250);
        assert!(matches!(placed.outcome, Outcome::Cut { .. }));
        std::fs::remove_dir_all(&dir)?;
    }
    Ok(())
}

fn mathlib_fixture() -> Result<(Source, Budget, LayoutPolicy)> {
    use sha2::{Digest, Sha256};
    let path = std::path::PathBuf::from(std::env::var_os("VLEAN_MATHLIB_EXPORT").unwrap());
    let mut sha = Sha256::new();
    io::copy(&mut std::fs::File::open(&path)?, &mut sha)?;
    assert_eq!(
        format!("{:x}", sha.finalize()),
        "77119e2e4cb020bfe04e838025f39635465b2efd4c1ef80dfc9b63306667ca68"
    );
    let ceiling = Budget {
        rows: 5_000_000,
        memory_mib: 131_072,
    };
    let policy = LayoutPolicy {
        version: LayoutPolicy::VERSION,
        ordinary: Budget {
            rows: 1_000_000,
            memory_mib: 32_768,
        },
    };
    Ok((Source::new(&path)?, ceiling, policy))
}

#[test]
#[ignore = "requires the Mathlib-03 export prefix and a large recording scope"]
fn regroup_mathlib_bridge() -> Result<()> {
    let (mut src, ceiling, policy) = mathlib_fixture()?;
    let indices = [74967, 74968, 74970, 74971, 74972, 74973, 74974, 74975];
    // Measure the full group used in the fixed-target trial without a probe cap.
    let cert = src.emit_recording(&indices, None, None)?;
    let checked = vlean_refcheck::check(&cert)?;
    src.check_exports(&indices, checked.exports.iter().map(core))?;
    let rows = cert.rules.len() as u64;
    let shape = src.costs().shape_owned(cert)?;
    assert_eq!(rows, 1_190_302);
    assert_eq!(shape.interaction_slots, 75_302_976);
    let error =
        choose_layout(indices.len(), false, rows, shape, ceiling, Some(policy)).unwrap_err();
    assert!(error.is::<BudgetLimit>(), "{error:#}");
    assert!(choose_layout(1, false, rows, shape, ceiling, Some(policy)).is_ok());
    Ok(())
}

#[test]
#[ignore = "requires the Mathlib-03 export prefix and a large recording scope"]
fn record_and_reuse_mathlib_outliers() -> Result<()> {
    let (mut src, ceiling, policy) = mathlib_fixture()?;
    let dir = std::env::temp_dir().join(format!("vlean-checked-outliers-{}", std::process::id()));
    std::fs::create_dir(&dir)?;
    let selection = Selection {
        layout: Some(policy),
        ..Selection::default()
    };
    let units = units(&src, &Coverage::default())?;
    for (index, expected) in [
        (68341, 847260),
        (75258, 1725551),
        (75262, 1057431),
        (76100, 1142582),
        (74966, 4295904),
    ] {
        let start = Instant::now();
        for restart in [false, true] {
            let cache = pipeline::Candidates::new(&dir)?;
            let reply = record_with_replay(
                &mut src,
                0,
                &[index],
                ceiling,
                &selection,
                Some(&cache),
                Some(&dir),
                &units,
                Attempt::new(true, None),
                |cert| {
                    assert!(!restart);
                    Ok(vlean_refcheck::check(cert)?)
                },
            )?;
            assert_eq!(reply.cached, restart);
            let Outcome::Recorded { rows, shape, .. } = reply.outcome else {
                eyre::bail!(
                    "expected whole recording of {}",
                    units[index].entries[0].name
                )
            };
            assert_eq!(rows, expected);
            let tier = choose_layout(1, false, rows, shape, ceiling, selection.layout)?;
            assert_eq!(
                tier,
                if index == 74966 {
                    LayoutTier::Ceiling
                } else {
                    LayoutTier::Intermediate
                }
            );
            eprintln!(
                "{} {rows} rows {tier:?} cached={restart} {shape:?} elapsed={:?}",
                units[index].entries[0].name,
                start.elapsed()
            );
        }
    }
    std::fs::remove_dir_all(&dir)?;
    Ok(())
}
