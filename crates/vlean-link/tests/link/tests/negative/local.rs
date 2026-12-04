//! Single-table checks for the link-specific AIRs in DESIGN section 10.6.
use super::*;
use openvm_stark_backend::interaction::debug::{
    generate_logical_interactions, LogicalInteractions,
};

// Check local AIR equalities without consulting the other tables. A stale hash
// or a second unbalanced bus cannot account for a rejection here.
#[test]
fn last_path_output_matches_context() {
    let mut f = Fixture::standard();
    f.check_row(2);
    for limb in 0..8 {
        f.row::<PathRow<F>>(2, 2).current[limb] += F::ONE;
        rejected(|| f.check_row(2), "PathAir");
        f.row::<PathRow<F>>(2, 2).current[limb] -= F::ONE;
    }
}

// Compression lookups of one row whose output is not the raw permutation half
// of their input, so that no stock Poseidon2 row can supply them.
fn unsupplied_compressions(f: &Fixture, table: usize, row: usize) -> Vec<Vec<F>> {
    let messages = row_messages(f, table, row).at_bus.remove(&HASH);
    messages
        .into_iter()
        .flatten()
        .map(|(m, _)| m)
        .filter(|m| hash::permute(m[..16].try_into().unwrap())[..8] != m[16..])
        .collect()
}

fn import_seed_lookup(total: F, acc: Digest) -> Vec<F> {
    [ZERO, header(tag::IMPORTS, total), acc].concat()
}

// The first row looks up its accumulator as the absorbed IMPORTS header; only
// the compression lookup binds it, so the row's equations still hold.
#[test]
fn first_import_accumulator_binds_tag_and_count() {
    let mut f = Fixture::standard();
    f.check_row(1);
    assert!(unsupplied_compressions(&f, 1, 0).is_empty());
    let honest = *f.row::<ImportRow<F>>(1, 0);
    assert_eq!(honest.first, F::ONE);
    assert_eq!(
        honest.acc,
        hash::hash_tagged(tag::IMPORTS, &[2], &[]).unwrap()
    );
    let mut starts: Vec<Digest> = (0..8)
        .map(|limb| {
            let mut acc = honest.acc;
            acc[limb] += F::ONE;
            acc
        })
        .collect();
    // A ZERO start omits the IMPORTS tag and count. The bare header was the
    // start state before headers were absorbed from ZERO.
    starts.extend([ZERO, header(tag::IMPORTS, honest.total)]);
    for acc in starts {
        let row = f.row::<ImportRow<F>>(1, 0);
        row.acc = acc;
        row.next_acc = hash::compress(&acc, &row.core);
        assert_eq!(
            unsupplied_compressions(&f, 1, 0),
            [import_seed_lookup(honest.total, acc)]
        );
    }
    let row = f.row::<ImportRow<F>>(1, 0);
    *row = honest;
    row.total += F::ONE;
    assert_eq!(
        unsupplied_compressions(&f, 1, 0),
        [import_seed_lookup(honest.total + F::ONE, honest.acc)]
    );
}

#[test]
fn empty_import_end_binds_the_complete_empty_fold() {
    let mut f = Fixture::new(0, &payloads(), export_root());
    let row = f.row::<ImportRow<F>>(1, 0);
    assert_eq!((row.end, row.first), (F::ONE, F::ONE));
    let empty = hash::import_fold(&[]).unwrap();
    assert_eq!(row.acc, empty);
    f.check_row(1);
    assert!(unsupplied_compressions(&f, 1, 0).is_empty());
    // The bare header, ZERO, and the empty fold without feed-forward or a ZERO
    // start (the previous encoding) are all unsupplied.
    let bare = hash::header(tag::IMPORTS, &[0]).unwrap();
    let previous: Digest = hash::permute([bare, ZERO].concat().try_into().unwrap())[..8]
        .try_into()
        .unwrap();
    for seed in [bare, ZERO, previous] {
        assert_ne!(seed, empty);
        f.row::<ImportRow<F>>(1, 0).acc = seed;
        f.check_row(1);
        assert_eq!(
            unsupplied_compressions(&f, 1, 0),
            [import_seed_lookup(F::ZERO, seed)]
        );
    }
}

fn short_import() -> Fixture {
    let core = hash::core(&ZERO, &ZERO, &ZERO);
    let (statement, traces, _) = vlean_prove::link::traces(&Boundary {
        before: hash::leaf(&core),
        anchor: hash::leaf(&core),
        anchor_path: &[],
        append: false,
        imports: &[Opening { core, path: vec![] }],
        export_payloads: &[],
    })
    .unwrap();
    Fixture {
        airs: tables(),
        traces: std::iter::once(statement).chain(traces).collect(),
    }
}

#[test]
fn empty_subject_is_tagged_empty() {
    let mut f = short_import();
    f.check_row(0);
    for limb in 0..8 {
        f.row::<Statement<F>>(0, 0).subtree[limb] += F::ONE;
        rejected(|| f.check_row(0), "StatementAir");
        f.row::<Statement<F>>(0, 0).subtree[limb] -= F::ONE;
    }
}

pub(super) fn row_messages(f: &Fixture, table: usize, row: usize) -> LogicalInteractions<F> {
    let trace = &f.traces[table];
    let builder = get_symbolic_builder(
        &*f.airs[table],
        &TraceWidth {
            common_main: trace.common_main.width,
            cached_mains: vec![],
            preprocessed: None,
        },
    );
    let mut messages = LogicalInteractions::default();
    let fields = trace.common_main.row_slice(row).unwrap();
    generate_logical_interactions(
        table,
        builder.all_interactions(),
        &None,
        &[p3_matrix::dense::RowMajorMatrixView::new_row(&fields)],
        &trace.public_values,
        &mut messages,
    );
    messages
}

// Read byte requests from the emitting row independently of provider data.
fn byte_requests(f: &Fixture, table: usize, row: usize, value: F) -> Vec<(usize, F)> {
    row_messages(f, table, row)
        .at_bus
        .get(&2)
        .and_then(|bytes| bytes.get(&vec![value, F::from_u32(8)]))
        .cloned()
        .unwrap_or_default()
}

#[test]
fn terminal_rank_is_zero() {
    let mut f = Fixture::standard();
    f.check_row(2);
    f.row::<PathRow<F>>(2, 2).r = F::TWO;
    rejected(|| f.check_row(2), "PathAir");
}

#[test]
fn leaf_flag_is_boolean() {
    let mut f = Fixture::standard();
    f.check_row(3);
    f.row::<LeafRow<F>>(3, 0).v = F::TWO;
    rejected(|| f.check_row(3), "LeafAir");
}

#[test]
fn statement_requires_one_active_row() {
    let mut f = short_import();
    let matrix = &mut f.traces[0].common_main;
    // An empty batch already has b = n = 0 on its statement row.
    matrix.values.extend_from_within(..);
    f.row::<Statement<F>>(0, 1).v = F::ZERO;
    f.check_row(0);
    f.row::<Statement<F>>(0, 0).v = F::ZERO;
    rejected(|| f.check_row(0), "StatementAir");
    f.row::<Statement<F>>(0, 0).v = F::ONE;
    f.row::<Statement<F>>(0, 1).v = F::ONE;
    rejected(|| f.check_row(0), "StatementAir");
}

#[test]
fn statement_export_count() {
    let mut f = Fixture::standard();
    f.check_row(0);
    f.row::<Statement<F>>(0, 0).n_inv = F::ZERO;
    rejected(|| f.check_row(0), "StatementAir");
    let mut f = short_import();
    f.row::<Statement<F>>(0, 0).n[0] = F::ONE;
    rejected(|| f.check_row(0), "StatementAir");
}

#[test]
fn empty_kernel_export_digest() {
    let mut f = short_import();
    f.check_row(0);
    for limb in 0..8 {
        f.row::<Statement<F>>(0, 0).exports[limb] += F::ONE;
        rejected(|| f.check_row(0), "StatementAir");
        f.row::<Statement<F>>(0, 0).exports[limb] -= F::ONE;
    }
}

#[test]
fn import_index_starts_at_zero() {
    let mut f = short_import();
    for i in 0..2 {
        f.row::<ImportRow<F>>(1, i).i += F::ONE;
    }
    rejected(|| f.check_row(1), "ImportAir");
}

#[test]
fn import_total_agrees_with_every_item_and_the_end_index() {
    let mut f = short_import();
    f.check_row(1);
    f.row::<ImportRow<F>>(1, 1).total += F::ONE;
    rejected(|| f.check_row(1), "ImportAir");
    f.row::<ImportRow<F>>(1, 0).total += F::ONE;
    f.row::<ImportRow<F>>(1, 0).acc[1] += F::ONE;
    rejected(|| f.check_row(1), "ImportAir");
}

#[test]
fn import_item_requires_next_row() {
    let mut f = short_import();
    let matrix = &mut f.traces[1].common_main;
    matrix.values.truncate(matrix.width);
    rejected(|| f.check_row(1), "ImportAir");
}

#[test]
fn path_direction_is_boolean() {
    let mut f = Fixture::standard();
    f.row::<PathRow<F>>(2, 0).dir = F::TWO;
    rejected(|| f.check_row(2), "PathAir");
}

#[test]
fn branch_flag_is_boolean() {
    let mut f = Fixture::standard();
    f.row::<BranchRow<F>>(4, 1).v = F::TWO;
    rejected(|| f.check_row(4), "BranchAir");
}

#[test]
fn branch_split_equations() {
    let mut f = Fixture::standard();
    f.check_row(4);
    f.row::<BranchRow<F>>(4, 1).gap[0] += F::ONE;
    rejected(|| f.check_row(4), "BranchAir");
    f.row::<BranchRow<F>>(4, 1).gap[0] -= F::ONE;
    f.row::<BranchRow<F>>(4, 1).slack[0] += F::ONE;
    rejected(|| f.check_row(4), "BranchAir");
}

#[test]
fn statement_export_flag_requires_active_row() {
    let mut f = short_import();
    f.traces[0].common_main.values.extend_from_within(..);
    f.row::<Statement<F>>(0, 1).v = F::ZERO;
    f.check_row(0);
    f.row::<Statement<F>>(0, 1).b = F::ONE;
    rejected(|| f.check_row(0), "StatementAir");
}

#[test]
fn signed_interactions_by_row_kind() {
    // Counts in the specification include each limb request. Keep opposite
    // directions separate when a row both sends and receives on the same bus.
    fn check(f: &Fixture, table: usize, row: usize, expected: &[(BusIndex, i32)]) {
        let mut expected_slots = vec![];
        for &(bus, count) in expected {
            expected_slots.extend(std::iter::repeat_n(
                (bus, count > 0),
                count.unsigned_abs() as usize,
            ));
        }
        let mut actual = vec![];
        for (bus, messages) in row_messages(f, table, row).at_bus {
            for (_, count) in messages.into_values().flatten() {
                assert!(count == F::ONE || count == -F::ONE);
                actual.push((bus, count == F::ONE));
            }
        }
        expected_slots.sort_unstable();
        actual.sort_unstable();
        assert_eq!(actual, expected_slots, "table {table}, row {row}");
    }
    let f = Fixture::standard();
    let short = short_import();
    check(
        &f,
        0,
        0,
        &[
            (0, 1),
            (PV, -16),
            (2, 3),
            (END, 1),
            (TREE, 1),
            (DOUBLE, 1),
            (HASH, 2),
        ],
    );
    check(
        &short,
        0,
        0,
        &[(0, 1), (PV, -16), (2, 3), (END, 1), (DOUBLE, 1)],
    );
    check(&short, 1, 0, &[(PATH, 1), (HASH, 3)]);
    check(&f, 1, 0, &[(HASH, 3), (PATH, 1)]);
    check(&f, 1, 1, &[(HASH, 2), (PATH, 1)]);
    check(&f, 1, 2, &[(END, -1)]);
    let empty = Fixture::new(0, &payloads(), export_root());
    check(&empty, 1, 0, &[(HASH, 1), (END, -1)]);
    check(&f, 1, 3, &[]);
    check(&f, 2, 0, &[(2, 1), (PATH, -1), (PATH, 1), (HASH, 2)]);
    check(&f, 2, 2, &[(PATH, -1)]);
    check(&f, 3, 0, &[(HASH, 4), (TREE, -1)]);
    check(&f, 3, 3, &[]);
    check(
        &f,
        4,
        1,
        &[(2, 10), (3, 1), (TREE, -1), (TREE, 2), (HASH, 4)],
    );
}

#[test]
fn import_item_requires_live_successor() {
    let mut f = short_import();
    f.row::<ImportRow<F>>(1, 1).end = F::ZERO;
    rejected(|| f.check_row(1), "ImportAir");
}

#[test]
fn byte_columns_request_eight_bits() {
    // A distinct out-of-range marker per column distinguishes requests even
    // when several columns have the same value in the generated trace.
    fn check(f: &Fixture, table: usize, row: usize, count: u32) {
        for i in 0..count {
            assert_eq!(
                byte_requests(f, table, row, F::from_u32(256 + i)),
                [(table, F::ONE)]
            );
        }
    }
    let mut f = Fixture::standard();
    let a = f.row::<Statement<F>>(0, 0);
    for (i, limb) in a.n.iter_mut().enumerate() {
        *limb = F::from_usize(256 + i);
    }
    check(&f, 0, 0, 3);
    let a = f.row::<BranchRow<F>>(4, 1);
    for (i, limb) in
        a.n.iter_mut()
            .chain(&mut a.gap)
            .chain(&mut a.slack)
            .enumerate()
    {
        *limb = F::from_usize(256 + i);
    }
    a.e = F::from_u32(23) - F::from_u32(265);
    check(&f, 4, 1, 10);
}
