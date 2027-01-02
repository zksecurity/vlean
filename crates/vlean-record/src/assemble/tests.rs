use super::*;
use crate::Recorder;
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

const STACK: usize = 256 << 20;

/// A registry file that is removed when it is open.
fn open(export: impl FnOnce(&Path) -> Result<()>) -> Result<Registry> {
    static FILES: AtomicUsize = AtomicUsize::new(0);
    let file = FILES.fetch_add(1, Ordering::Relaxed);
    let file = format!("vlean-lower-{}-{file}", std::process::id());
    let path = std::env::temp_dir().join(file);
    let _ = fs::remove_file(&path);
    export(&path)?;
    let registry = Registry::open(&path, 1 << 30);
    fs::remove_file(&path)?;
    registry
}

/// Run on a large stack with the recorder of a fixture and a registry of all its units.
fn with_registry(
    name: &'static str,
    partition: usize,
    run: fn(&Recorder, &mut Registry) -> Result<()>,
) {
    let test = move || -> Result<()> {
        let export: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/lean")
            .join(name)
            .with_extension("ndjson");
        let (recorder, _) = Recorder::load(File::open(export)?)?;
        let mut registry = open(|path| {
            recorder.export_partitioned(path, 2, partition, u64::MAX)?;
            Ok(())
        })?;
        run(&recorder, &mut registry)
    };
    let thread = thread::Builder::new().stack_size(STACK).spawn(test);
    thread.unwrap().join().unwrap().unwrap();
}

/// Nothing is renumbered in a unit on its own, so the registry's decoder gives the same
/// certificate, but for repeated rows.
fn single_units(_: &Recorder, registry: &mut Registry) -> Result<()> {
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
        assert!(assemble(registry, &[i], None)? == expected, "unit {i}");
    }
    Ok(())
}

#[test]
fn a_single_unit_is_decoded_as_recorded() {
    with_registry("PhaseA", usize::MAX, single_units);
    with_registry("NestedAdmission", 20, single_units);
}

/// Every second and every third unit of each partition, and the partition without its first unit.
fn groups(registry: &Registry) -> Vec<Vec<usize>> {
    let (size, units) = (registry.partition_size(), registry.roots().len());
    let partitions = (0..units).step_by(size).map(|start| {
        let all = start..units.min(start + size);
        [
            all.clone().step_by(2).collect(),
            all.clone().skip(1).step_by(3).collect(),
            all.skip(1).collect::<Vec<_>>(),
        ]
    });
    partitions.flatten().filter(|g| !g.is_empty()).collect()
}

/// A group with gaps is the same certificate as in a registry that has nothing else, where its
/// units are consecutive.
fn gaps(recorder: &Recorder, registry: &mut Registry) -> Result<()> {
    for group in groups(registry) {
        let certificate = assemble(registry, &group, None)?;
        let alone = open(|path| {
            recorder.export_selected(path, &group, 2, usize::MAX, u64::MAX)?;
            Ok(())
        })?;
        let all: Vec<_> = (0..group.len()).collect();
        assert!(
            certificate == assemble(&alone, &all, None)?,
            "units {group:?}"
        );
        let checked = vlean_refcheck::check(&certificate)?;
        let mut exports = Vec::new();
        for &unit in &group {
            let unit = registry.read(unit, UNIT_LIMIT)?;
            exports.extend(vlean_refcheck::check(&unit.certificate)?.exports);
        }
        assert!(checked.exports == exports, "units {group:?}");
    }
    Ok(())
}

#[test]
fn groups_with_gaps_replay_as_if_consecutive() {
    with_registry("PhaseA", usize::MAX, gaps);
    with_registry("PhaseA", 5, gaps);
    with_registry("NestedAdmission", 20, gaps);
    with_registry("InitSelected", usize::MAX, gaps);
}

#[test]
fn providers_in_the_group_are_not_imported() {
    with_registry("PhaseA", usize::MAX, |_, registry| {
        let all: Vec<_> = (0..registry.roots().len()).collect();
        let mut imports = 0;
        for &unit in &all {
            imports += assemble(registry, &[unit], None)?.imports.len();
        }
        assert!(imports > 0);
        let whole = assemble(registry, &all, None)?;
        assert!(whole.imports.is_empty());
        // Nodes that several units share are instantiated once.
        assert_eq!(whole.rules.len() as u64, registry.stats().unique_nodes);
        assert!(registry.stats().unique_nodes < registry.stats().occurrences);
        // A unit cannot be admitted before the one that it imports.
        let reversed: Vec<_> = all.iter().rev().copied().collect();
        let error = assemble(registry, &reversed, None).unwrap_err();
        assert!(format!("{error:#}").contains("incompatible declaration openings"));
        Ok(())
    });
}

#[test]
fn groups_outside_one_partition_are_rejected() {
    with_registry("PhaseA", 3, |_, registry| {
        let units = registry.roots().len();
        for (group, message) in [
            (&[][..], "empty registry selection"),
            (&[0, 1, 0], "duplicate registry unit"),
            (&[0, 3], "across recording partitions"),
            (&[4, 2], "across recording partitions"),
            (&[units.next_multiple_of(3)], "outside registry"),
        ] {
            let error = assemble(registry, group, None).unwrap_err();
            assert!(format!("{error:#}").contains(message), "{error:#}");
        }
        Ok(())
    });
}

#[test]
fn lowering_requires_a_derivation_for_each_selected_unit() {
    with_registry("PhaseA", usize::MAX, |recorder, _| {
        let registry = open(|path| {
            recorder.export_requested(path, &[0], None, 1)?;
            Ok(())
        })?;
        assemble(&registry, &[0], None)?;
        let error = assemble(&registry, &[0, 1], None).unwrap_err();
        assert!(format!("{error:#}").contains("no recorded derivation"));
        let dag = &registry.partitions()[0];
        let error = lower(dag, 1, &[0], None).unwrap_err();
        assert!(error.to_string().contains("outside recording partition"));
        Ok(())
    });
}

#[test]
fn the_row_limit_is_exact_and_typed() {
    with_registry("PhaseA", usize::MAX, |_, registry| {
        let group: Vec<_> = (0..registry.roots().len()).step_by(2).collect();
        let whole = assemble(registry, &group, None)?;
        let rows = whole.rules.len();
        assert!(assemble(registry, &group, Some(rows))? == whole);
        let limit = |units: &[usize], max| {
            let error = assemble(registry, units, Some(max)).unwrap_err();
            let limit = error.downcast_ref::<RowLimit>().expect("a row limit");
            (limit.unit, limit.max_rows)
        };
        assert_eq!(limit(&group, rows - 1), (None, rows - 1));
        // Repeated rows of one unit count, as they do when it is decoded.
        for &unit in &group {
            let recorded = registry.roots()[unit].rows as usize;
            assemble(registry, &[unit], Some(recorded))?;
            assert_eq!(limit(&[unit], recorded - 1), (Some(unit), recorded - 1));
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
