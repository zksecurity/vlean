use super::*;
use std::{
    fs::{self, File},
    path::Path,
};
use vlean_record::{Recorder, Registry};

/// Run on a planner stack with a registry of a fixture.
fn with_registry(name: &'static str, partition: usize, run: fn(&mut Registry) -> Result<()>) {
    let test = move || -> Result<()> {
        let export = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/lean")
            .join(name)
            .with_extension("ndjson");
        let file = format!("vlean-assemble-{name}-{partition}-{}", std::process::id());
        let path = std::env::temp_dir().join(file);
        let _ = fs::remove_file(&path);
        let (recorder, _) = Recorder::load(File::open(&export)?)?;
        recorder.export_partitioned(&path, 2, partition, u64::MAX)?;
        let registry = Registry::open(&path, 1 << 30);
        fs::remove_file(&path)?;
        run(&mut registry?)
    };
    thread::Builder::new()
        .stack_size(crate::STACK)
        .spawn(test)
        .unwrap()
        .join()
        .unwrap()
        .unwrap();
}

/// Nothing is renumbered in a unit on its own, so the registry's decoder gives the same
/// certificate, but for repeated rows.
fn single_units(registry: &mut Registry) -> Result<()> {
    for i in 0..registry.roots().len() {
        let unit = registry.read(i, UNIT_LIMIT)?;
        let mut expected = unit.certificate;
        let mut nodes = FxHashSet::default();
        let mut node = unit.nodes.iter();
        expected.rules.retain(|row| {
            let node = node.next().expect("one node for each row");
            row.fields.contains_key("first") || nodes.insert(node)
        });
        expected.imports.sort_by_key(|import| import.slot);
        assert!(assemble(registry, i..i + 1)? == expected, "unit {i}");
    }
    Ok(())
}

/// A longer batch only adds rows, and every batch is a valid certificate.
fn prefixes(registry: &mut Registry) -> Result<()> {
    let (size, units) = (registry.partition_size(), registry.roots().len());
    for start in (0..units).step_by(size) {
        let end = units.min(start + size);
        let whole = assemble(registry, start..end)?;
        for end in (start + 1..=end).rev().step_by(3) {
            let part = assemble(registry, start..end)?;
            assert!(whole.rules.starts_with(&part.rules));
            assert!(whole.exports.starts_with(&part.exports));
            let (whole, stores) = (&whole.stores, &part.stores);
            assert!(whole.axiom_sets.starts_with(&stores.axiom_sets));
            assert!(whole.levels.rows.starts_with(&stores.levels.rows));
            assert!((whole.level_arrays.rows).starts_with(&stores.level_arrays.rows));
            assert!(whole.expressions.rows.starts_with(&stores.expressions.rows));
            assert!((whole.expression_arrays.rows).starts_with(&stores.expression_arrays.rows));
            let checked = vlean_refcheck::check(&part)?;
            assert_eq!(checked.exports.len(), part.exports.len());
        }
    }
    Ok(())
}

#[test]
fn a_single_unit_is_decoded_as_recorded() {
    with_registry("PhaseA", usize::MAX, single_units);
    with_registry("NestedAdmission", 20, single_units);
}

#[test]
fn batches_extend_each_other_and_replay() {
    with_registry("PhaseA", 5, prefixes);
    with_registry("InitSelected", usize::MAX, prefixes);
}

#[test]
fn ranges_outside_one_partition_are_rejected() {
    with_registry("PhaseA", 3, |registry| {
        let units = registry.roots().len();
        for (range, message) in [
            (1..1, "empty unit range"),
            (2..4, "different registry partitions"),
            (units..units + 1, "outside registry"),
        ] {
            let error = assemble(registry, range).unwrap_err();
            assert!(format!("{error:#}").contains(message), "{error:#}");
        }
        Ok(())
    });
}

#[test]
fn ranks_stay_below_the_limit() {
    let last = u64::from(INTEGER_LIMIT) - 1;
    assert_eq!(shift(last, 0).unwrap(), last);
    for (rank, base) in [(last, 1), (last + 1, 0), (u64::MAX, 1)] {
        assert!(shift(rank, base).unwrap_err().is::<Oversize>());
    }
    let rank = Rank::new(Some(7), true);
    assert_eq!((rank.within(5), rank.stored()), (Some(12), Some(7)));
    assert_eq!(Rank::new(Some(7), false).within(5), Some(7));
    assert_eq!(Rank::new(None, true).within(5), None);
}

#[test]
fn parallel_results_and_errors_come_in_order() {
    let run = |fail: usize| {
        let mut seen = Vec::new();
        let result = pool::ordered(
            &mut [(); 7],
            1000,
            |_, i| {
                ensure!(i % 300 != fail, "item {i}");
                Ok(i)
            },
            |i| {
                seen.push(i);
                Ok(())
            },
        );
        (result.map_err(|error| error.to_string()), seen)
    };
    assert_eq!(run(300), (Ok(()), (0..1000).collect()));
    assert_eq!(run(250), (Err("item 250".into()), (0..250).collect()));
}
