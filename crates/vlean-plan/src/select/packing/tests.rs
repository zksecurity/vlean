use super::super::{batches, core, graph, units, BudgetLimit, Source};
use super::*;
use crate::{plan_selected, Coverage, Mode, Plan, Selection};
use std::{
    fs,
    path::{Path, PathBuf},
};
use vlean_record::{assemble::assemble, Recorder};

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Result<Self> {
        let path =
            std::env::temp_dir().join(format!("vlean-packing-{name}-{}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }

    /// Record a registry on a thread with room for deep terms.
    fn registry(&self, input: &Path, name: &str, workers: usize) -> Result<PathBuf> {
        let path = self.0.join(name);
        super::super::on_planner_stack(|| {
            Recorder::load(fs::File::open(input)?)?
                .0
                .export(&path, workers)
        })?;
        Ok(path)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/lean")
        .join(name)
}

fn planned(input: &Path, budget: Budget, selection: &Selection) -> Result<Plan> {
    plan_selected(
        input,
        &Coverage::default(),
        budget,
        Mode::Strict,
        None,
        selection,
    )
}

fn random(state: &mut u64) -> usize {
    *state = state
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    (*state >> 33) as usize
}

/// Every unit once, providers first, and nothing over the limit but singletons.
fn check_groups(
    overlap: &Overlap,
    providers: &[Vec<usize>],
    present: &[bool],
    limit: u64,
    groups: &[Vec<usize>],
) {
    let mut place = vec![None; providers.len()];
    let mut union = Union::new(overlap);
    for (at, group) in groups.iter().enumerate() {
        assert!(!group.is_empty() && group.is_sorted());
        union.clear();
        for &unit in group {
            assert!(!present[unit] && place[unit].replace(at).is_none());
            union.add(unit, |_| {});
        }
        assert!(group.len() == 1 || union.rows() <= limit);
    }
    for (unit, providers) in providers.iter().enumerate() {
        assert_eq!(place[unit].is_none(), present[unit]);
        for &provider in providers.iter().filter(|&&p| !present[p]) {
            assert!(present[unit] || place[provider] <= place[unit]);
        }
    }
}

#[test]
fn interleaved_families_are_packed_together() {
    // Three families of ten units share 90 rows each. Export order mixes them.
    let units: Vec<Vec<u64>> = (0..30u64)
        .map(|i| {
            (0..90)
                .map(|r| 1000 * (i % 3) + r)
                .chain([9000 + i])
                .collect()
        })
        .collect();
    let overlap = Overlap::new(&units, 1);
    let (providers, present) = (vec![Vec::new(); 30], vec![false; 30]);
    let packed = pack(
        &overlap,
        &providers,
        &consumers(&providers, &present),
        &present,
        100,
        Direction::Providers,
    );
    check_groups(&overlap, &providers, &present, 100, &packed);
    let expected: Vec<Vec<usize>> = (0..3).map(|f| (f..30).step_by(3).collect()).collect();
    assert_eq!(packed, expected);
    let sized = contiguous(&overlap, &present, 100);
    check_groups(&overlap, &providers, &present, 100, &sized);
    let [packed, sized] = [packed, sized].map(|g| estimate(&overlap, g.into_iter(), 100));
    assert_eq!((packed.batches, packed.rows), (3, 300));
    assert!(packed.improves(sized) && !sized.improves(packed));
    let at = |batches, rows| Estimate { batches, rows };
    assert!(at(5, 98).improves(at(5, 100)));
    for (new, old) in [
        (at(4, 99), at(5, 100)),
        (at(6, 50), at(5, 100)),
        (at(0, 0), at(0, 0)),
    ] {
        assert!(!new.improves(old));
    }

    // A chain through all families leaves export order as the only one.
    let chain: Vec<_> = (0..30usize)
        .map(|i| i.checked_sub(1).into_iter().collect())
        .collect();
    let packed = pack(
        &overlap,
        &chain,
        &consumers(&chain, &present),
        &present,
        100,
        Direction::Providers,
    );
    check_groups(&overlap, &chain, &present, 100, &packed);
    assert!(packed.iter().flatten().is_sorted());
}

#[test]
fn packing_keeps_dependencies_and_limits_on_random_inputs() {
    let mut state = 7;
    for case in 0..200 {
        let count = 1 + random(&mut state) % 60;
        let units: Vec<Vec<u64>> = (0..count)
            .map(|_| {
                let rows: std::collections::BTreeSet<_> = (0..random(&mut state) % 40)
                    .map(|_| (random(&mut state) % 150) as u64)
                    .collect();
                rows.into_iter().collect()
            })
            .collect();
        let providers: Vec<Vec<usize>> = (0..count)
            .map(|unit| {
                (unit.saturating_sub(10)..unit)
                    .filter(|_| random(&mut state).is_multiple_of(8))
                    .collect()
            })
            .collect();
        let present: Vec<_> = (0..count)
            .map(|_| case % 2 == 1 && random(&mut state).is_multiple_of(5))
            .collect();
        let overlap = Overlap::new(&units, 1);
        let limit = 1 + random(&mut state) as u64 % 120;
        let users = consumers(&providers, &present);
        for direction in [Direction::Providers, Direction::Consumers] {
            let propose = || pack(&overlap, &providers, &users, &present, limit, direction);
            let packed = propose();
            assert_eq!(packed, propose());
            let moved = regroup(&overlap, &providers, &users, &packed, limit);
            assert_eq!(moved, regroup(&overlap, &providers, &users, &packed, limit));
            for groups in [&packed, &moved] {
                check_groups(&overlap, &providers, &present, limit, groups);
                for group in groups {
                    let rows: HashSet<_> = group.iter().flat_map(|&u| &units[u]).collect();
                    let measured = estimate(&overlap, std::iter::once(group.clone()), u64::MAX);
                    assert_eq!(measured.rows, rows.len() as u64);
                }
            }
        }
        check_groups(
            &overlap,
            &vec![Vec::new(); count],
            &present,
            limit,
            &contiguous(&overlap, &present, limit),
        );
    }
}

#[test]
fn shared_chain_moves_together_only_when_it_fits() {
    // Three units use the same three rows. The last two can fit together at
    // either limit. The larger limit also admits their shared provider.
    let overlap = Overlap::new(
        &[
            vec![1, 2, 3, 4],
            vec![1, 2, 3, 5],
            vec![6],
            vec![1, 2, 3, 7],
        ],
        2,
    );
    let groups = vec![vec![0, 2], vec![1], vec![3]];
    let run = |providers: &[Vec<usize>], limit| {
        let users = consumers(providers, &[false; 4]);
        let moved = regroup(&overlap, providers, &users, &groups, limit);
        check_groups(&overlap, providers, &[false; 4], limit, &moved);
        moved
    };
    let providers = [vec![], vec![0], vec![], vec![1, 2]];
    assert_eq!(run(&providers, 12), [vec![2], vec![0, 1, 3]]);
    assert_eq!(run(&providers, 10), [vec![0, 2], vec![1, 3]]);
}

#[test]
fn consumers_can_meet_before_their_providers_are_placed() {
    // The first two units fill the first group in export order. The second
    // unit also uses three rows of the third unit, which gives the reverse
    // traversal a chance to place that whole chain only once.
    let overlap = Overlap::new(&[vec![1, 2], vec![3, 4, 5], vec![3, 4, 5, 6, 7]], 1);
    let links = [vec![], vec![0], vec![1]];
    let present = [false; 3];
    let users = consumers(&links, &present);
    let group = |direction| pack(&overlap, &links, &users, &present, 5, direction);
    assert_eq!(group(Direction::Providers), [vec![0, 1], vec![2]]);
    assert_eq!(group(Direction::Consumers), [vec![0], vec![1, 2]]);
}

#[test]
fn isolation_splits_only_the_group_of_the_unit() {
    let isolated = HashSet::from([4, 7]);
    assert_eq!(
        separate(vec![1, 4, 5, 6], &isolated),
        [vec![1], vec![4], vec![5, 6]]
    );
    assert_eq!(separate(vec![4, 7], &isolated), [[4], [7]]);
    assert_eq!(separate(vec![2, 3], &isolated), [[2, 3]]);
    assert!(separate(Vec::new(), &isolated).is_empty());
}

#[test]
fn overlap_changes_batches_but_not_what_is_checked() -> Result<()> {
    let tmp = Scratch::new("plan")?;
    let input = fixture("VectorAttach.ndjson");
    let one = tmp.registry(&input, "one.vreg", 1)?;
    let many = tmp.registry(&input, "many.vreg", 3)?;
    let budget = Budget {
        rows: 12_000,
        memory_mib: 4096,
    };
    let with = |registry: Option<&Path>| {
        planned(
            &input,
            budget,
            &Selection {
                registry: registry.map(Into::into),
                ..Default::default()
            },
        )
    };
    // The planner records the same graph itself.
    let packed = with(Some(&one))?;
    for other in [Some(&*many), None] {
        assert_eq!(
            serde_json::to_vec(&packed)?,
            serde_json::to_vec(&with(other)?)?
        );
    }
    let all = units(&Source::new(&input)?, &Coverage::default())?;
    let ranges = Selection {
        proposal: Some(batches::ranges(&all, budget, &Selection::default())),
        ..Default::default()
    };
    let plain = planned(&input, budget, &ranges)?;
    let rows = |plan: &Plan| plan.batches.iter().map(|b| b.rows).sum::<u64>();
    assert!(
        rows(&packed) < rows(&plain),
        "{} {}",
        rows(&packed),
        rows(&plain)
    );
    assert!(packed.batches.len() <= plain.batches.len());
    assert_eq!(packed.inventory.covered, plain.inventory.covered);
    assert!(packed.inventory.excluded.is_empty() && packed.assumed.is_empty());

    // Reassemble each batch and compare the public exports with an
    // independent recording. The sets of intermediate rows can differ.
    let graph = Registry::open(&one, graph::DIRECTORY_LIMIT)?;
    let src = Source::new(&input)?;
    let mut recorder = Recorder::load(fs::File::open(&input)?)?.0;
    let mut available = HashSet::new();
    for (i, batch) in packed.batches.iter().enumerate() {
        assert!(batch.rows <= budget.rows);
        budget.check_shape(batch.kernel_shape.unwrap())?;
        let cert = assemble(&graph, &batch.indices, Some(budget.rows as usize))?;
        let native = super::super::on_planner_stack(|| Ok(recorder.emit(&batch.indices)?))?;
        let expected = vlean_refcheck::check(&native)?;
        let checked = vlean_refcheck::check(&cert)?;
        assert_eq!(cert.rules.len() as u64, batch.rows);
        let imports: Vec<_> = checked.imports.iter().map(core).collect();
        assert!(imports.iter().all(|core| available.contains(core)));
        assert!(imports.iter().eq(batch.imports.iter().map(|i| &i.core)));
        let exports = checked.exports.iter().map(core);
        assert!(exports.clone().eq(expected.exports.iter().map(core)));
        src.check_planned_exports(&packed, i)?;
        src.check_exports(&batch.indices, exports.clone())?;
        available.extend(exports);
    }
    Ok(())
}

#[test]
fn a_registry_of_another_export_is_an_error() -> Result<()> {
    let tmp = Scratch::new("binding")?;
    let input = fixture("PhaseA.ndjson");
    let good = tmp.registry(&input, "good.vreg", 1)?;
    let budget = Budget {
        rows: 80,
        memory_mib: 2048,
    };
    let refusal = |input: &Path, registry: &Path| {
        let selection = Selection {
            registry: Some(registry.into()),
            ..Default::default()
        };
        format!("{:#}", planned(input, budget, &selection).unwrap_err())
    };
    // The same declarations in other bytes are another input.
    let copy = tmp.0.join("copy.ndjson");
    let mut bytes = fs::read(&input)?;
    bytes.push(b'\n');
    fs::write(&copy, bytes)?;
    let error = refusal(&copy, &good);
    assert!(error.contains("recorded from another export"), "{error}");
    let other = tmp.registry(&fixture("PhaseBase.ndjson"), "other.vreg", 1)?;
    let error = refusal(&input, &other);
    assert!(error.contains("recorded from another export"), "{error}");

    let damaged = tmp.0.join("damaged.vreg");
    let mut bytes = fs::read(&good)?;
    let middle = bytes.len() / 2;
    bytes[middle] ^= 1;
    fs::write(&damaged, bytes)?;
    let error = refusal(&input, &damaged);
    assert!(error.contains("checksum"), "{error}");
    let changed = Selection {
        registry: Some(good),
        registry_checksum: Some([0; 32]),
        ..Default::default()
    };
    let error = format!("{:#}", planned(&input, budget, &changed).unwrap_err());
    assert!(error.contains("changed since"), "{error}");
    assert!(refusal(&input, &tmp.0.join("absent.vreg")).contains("open registry"));
    Ok(())
}

#[test]
fn groups_ahead_of_their_providers_still_cover_every_unit() -> Result<()> {
    let input = fixture("PhaseA.ndjson");
    let budget = Budget {
        rows: 80,
        memory_mib: 2048,
    };
    let plain = planned(&input, budget, &Selection::default())?;
    let count = Source::new(&input)?.unit_count();
    let reversed: Vec<_> = (0..count).rev().map(|unit| vec![unit]).collect();
    let interleaved = vec![
        (0..count).filter(|unit| unit % 2 == 1).collect(),
        (0..count).filter(|unit| unit % 2 == 0).collect(),
    ];
    for proposal in [reversed, interleaved] {
        for mode in [Mode::Strict, Mode::Assume] {
            let plan = plan_selected(
                &input,
                &Coverage::default(),
                budget,
                mode,
                None,
                &Selection {
                    proposal: Some(proposal.clone()),
                    ..Default::default()
                },
            )?;
            assert_eq!(plan.inventory.covered, plain.inventory.covered);
            assert!(plan.inventory.excluded.is_empty() && plan.assumed.is_empty());
            let mut available = HashSet::new();
            for (batch, exports) in plan.batches.iter().zip(&plan.manifest.batches) {
                assert!(batch.imports.iter().all(|i| available.contains(&i.core)));
                for entry in exports {
                    available.insert(h::to_u32s(&entry.core()?));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn shared_nodes_are_instantiated_once_and_imports_become_local() -> Result<()> {
    let tmp = Scratch::new("relocate")?;
    let input = fixture("PhaseA.ndjson");
    let path = tmp.registry(&input, "phase.vreg", 2)?;
    let mut graph = Registry::open(&path, graph::DIRECTORY_LIMIT)?;
    let all: Vec<_> = (0..graph.roots().len()).collect();
    let mut expected = Vec::new();
    let mut imports = 0;
    for &i in &all {
        let term = graph.read(i, TERM_LIMIT)?;
        let checked = vlean_refcheck::check(&term.certificate)?;
        expected.extend(checked.exports.iter().map(core));
        imports += checked.imports.len();
    }
    assert!(imports > 0);
    let count = graph.stats().unique_nodes;
    assert!(count < graph.stats().occurrences);
    let src = Source::recorded(&input)?;
    let error = src.assemble(&all, Some(count - 1)).unwrap_err();
    assert!(error.is::<BudgetLimit>(), "{error:#}");
    let cert = src.assemble(&all, Some(count))?;
    assert_eq!(cert.rules.len() as u64, count);
    let checked = vlean_refcheck::check(&cert)?;
    assert!(checked.imports.is_empty());
    assert!(checked.exports.iter().map(core).eq(expected));
    Ok(())
}

#[test]
fn nested_admission_intervals_survive_joint_lowering() -> Result<()> {
    let tmp = Scratch::new("nested")?;
    let input = fixture("NestedAdmission.ndjson");
    let path = tmp.registry(&input, "nested.vreg", 2)?;
    let mut src = Source::new(&input)?;
    src.graph = Some(graph::Graph::open(&path, None, &src)?);
    let all: Vec<_> = (0..src.unit_count()).collect();
    let joint = src.assemble(&all, None)?;
    assert!(joint.rules.iter().any(|row| row.rule == "np-seal-adm"));
    let checked = vlean_refcheck::check(&joint)?;
    assert!(checked.imports.is_empty());
    src.check_exports(&all, checked.exports.iter().map(core))?;
    Ok(())
}

#[test]
fn export_order_selections_still_use_the_pinned_graph() -> Result<()> {
    let tmp = Scratch::new("ordered")?;
    let input = fixture("PhaseA.ndjson");
    let path = tmp.registry(&input, "phase.vreg", 2)?;
    let budget = Budget {
        rows: 256,
        memory_mib: 2048,
    };
    for mut selection in [
        Selection {
            first: Some(3),
            ..Default::default()
        },
        Selection {
            names: HashSet::from(["useAxiom".to_owned()]),
            ..Default::default()
        },
        Selection {
            record_rows: Some(100),
            ..Default::default()
        },
    ] {
        let baseline = planned(&input, budget, &selection)?;
        selection.registry = Some(path.clone());
        let plan = planned(&input, budget, &selection)?;
        assert_eq!(plan.inventory.covered, baseline.inventory.covered);
        selection.registry_checksum = Some([0; 32]);
        let error = planned(&input, budget, &selection).unwrap_err();
        assert!(format!("{error:#}").contains("changed since"));
    }
    let limited = planned(
        &input,
        budget,
        &Selection {
            registry: Some(path),
            record_rows: Some(1),
            ..Default::default()
        },
    )?;
    assert!(!limited.inventory.excluded.is_empty());
    Ok(())
}

#[test]
fn proposals_and_refills_stay_in_one_partition() -> Result<()> {
    let tmp = Scratch::new("partition")?;
    let input = fixture("PhaseA.ndjson");
    let path = tmp.0.join("partition.vreg");
    let (recorder, _) = Recorder::load(fs::File::open(&input)?)?;
    let stats = recorder.export_partitioned(&path, 2, 2, u64::MAX)?;
    assert!(stats.units > 2);
    let graph = Registry::open(&path, graph::DIRECTORY_LIMIT)?;
    let budget = Budget {
        rows: 100_000,
        memory_mib: 4096,
    };
    for mut selection in [
        Selection::default(),
        Selection {
            first: Some(3),
            ..Default::default()
        },
        Selection {
            record_rows: Some(100),
            ..Default::default()
        },
    ] {
        let plain = planned(&input, budget, &selection)?;
        selection.registry = Some(path.clone());
        let plan = planned(&input, budget, &selection)?;
        // A prefix selection deliberately excludes the remaining units.
        assert_eq!(
            serde_json::to_value(&plan.inventory)?,
            serde_json::to_value(&plain.inventory)?
        );
        assert_eq!(plan.inventory.covered.len(), selection.first.unwrap_or(10));
        assert!(plan.batches.len() >= 2);
        for batch in &plan.batches {
            assert!(graph.same_partition(&batch.indices));
            let cert = assemble(&graph, &batch.indices, None)?;
            vlean_refcheck::check(&cert)?;
        }
    }
    let err = assemble(&graph, &[0, 2], None).unwrap_err();
    assert!(err.to_string().contains("across recording partitions"));
    Ok(())
}
