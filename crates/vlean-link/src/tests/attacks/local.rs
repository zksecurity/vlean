//! Single-table checks for the link-specific AIRs in DESIGN section 10.5.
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
        f.row::<PathRow<F>>(2, 1).out[limb] += F::ONE;
        rejected(|| f.check_row(2), "PathAir");
        f.row::<PathRow<F>>(2, 1).out[limb] -= F::ONE;
    }
}

#[test]
fn first_import_accumulator_is_zero() {
    let mut f = Fixture::standard();
    f.check_row(1);
    for limb in 0..8 {
        f.row::<ImportRow<F>>(1, 0).acc[limb] = F::ONE;
        rejected(|| f.check_row(1), "ImportAir");
        f.row::<ImportRow<F>>(1, 0).acc[limb] = F::ZERO;
    }
}

fn short_import() -> Fixture {
    let core = hash::core(&ZERO, &ZERO, &ZERO);
    let (statement, traces, _) = trace::traces(&Boundary {
        stratum: 3,
        context: hash::leaf(&core, 2).unwrap(),
        imports: &[Opening {
            core,
            stratum: 2,
            path: vec![],
        }],
        export_payloads: &[],
    })
    .unwrap();
    Fixture {
        airs: tables(),
        traces: std::iter::once(statement).chain(traces).collect(),
    }
}

#[test]
fn depth_zero_leaf_matches_context() {
    let mut f = short_import();
    f.check_row(1);
    for limb in 0..8 {
        f.row::<ImportRow<F>>(1, 0).leaf[limb] += F::ONE;
        rejected(|| f.check_row(1), "ImportAir");
        f.row::<ImportRow<F>>(1, 0).leaf[limb] -= F::ONE;
    }
}

#[test]
fn empty_subject_is_tagged_empty() {
    let mut f = short_import();
    f.check_row(0);
    for limb in 0..8 {
        f.traces[0].public_values[limb] += F::ONE;
        rejected(|| f.check_row(0), "StatementAir");
        f.traces[0].public_values[limb] -= F::ONE;
    }
}

fn row_messages(f: &Fixture, table: usize, row: usize) -> LogicalInteractions<F> {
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
fn import_gap_requests_byte_check() {
    let mut f = short_import();
    let row = f.row::<ImportRow<F>>(1, 0);
    row.s = F::TWO;
    row.gap[0] = -F::ONE;
    f.row::<ImportRow<F>>(1, 1).s = F::TWO;
    f.check_row(1);
    assert_eq!(byte_requests(&f, 1, 0, -F::ONE), [(1, F::ONE)]);
}

#[test]
fn branch_slack_requests_byte_checks() {
    let mut f = Fixture::standard();
    for limb in 0..3 {
        let original = f.row::<BranchRow<F>>(4, 1).slack[limb];
        f.row::<BranchRow<F>>(4, 1).slack[limb] = -F::ONE;
        assert_eq!(byte_requests(&f, 4, 1, -F::ONE), [(4, F::ONE)]);
        f.row::<BranchRow<F>>(4, 1).slack[limb] = original;
    }
}

#[test]
fn continuing_rank_requests_byte_check() {
    let mut f = Fixture::standard();
    f.row::<PathRow<F>>(2, 0).r = F::ONE;
    f.check_row(2);
    assert_eq!(byte_requests(&f, 2, 0, -F::ONE), [(2, F::ONE)]);
}

#[test]
fn last_rank_is_one() {
    let mut f = Fixture::standard();
    f.check_row(2);
    f.row::<PathRow<F>>(2, 1).r = F::TWO;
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
fn link_air_inventory() {
    // Section 10.5, in table order. Slot counts include each digest limb on
    // the indexed PV bus and each individual byte on the range bus.
    let expected = [
        (23, [1, 16, 6, 0, 0, 1, 0, 1]),
        (43, [0, 0, 7, 0, 2, 1, 1, 0]),
        (13, [0, 0, 1, 0, 2, 0, 2, 0]),
        (1, [0, 0, 0, 0, 2, 0, 0, 1]),
        (3, [0, 0, 10, 1, 4, 0, 0, 3]),
    ];
    for (air, (equalities, slots)) in tables().into_iter().zip(expected) {
        let symbolic = get_symbolic_builder(
            &*air,
            &TraceWidth {
                common_main: BaseAir::<F>::width(&*air),
                cached_mains: vec![],
                preprocessed: None,
            },
        )
        .constraints();
        assert_eq!(symbolic.constraints.len(), equalities, "{}", air.name());
        let mut counts = [0; 8];
        for slot in symbolic.interactions {
            counts[usize::from(slot.bus_index)] += 1;
        }
        assert_eq!(counts, slots, "{}", air.name());
    }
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
fn import_item_requires_next_row() {
    let mut f = short_import();
    let matrix = &mut f.traces[1].common_main;
    matrix.values.truncate(matrix.width);
    rejected(|| f.check_row(1), "ImportAir");
}

#[test]
fn import_end_carries_index_stratum_fold_and_context() {
    let mut f = short_import();
    f.check_row(1);
    f.row::<ImportRow<F>>(1, 1).i += F::ONE;
    rejected(|| f.check_row(1), "ImportAir");
    f.row::<ImportRow<F>>(1, 1).i -= F::ONE;
    f.row::<ImportRow<F>>(1, 1).s += F::ONE;
    rejected(|| f.check_row(1), "ImportAir");
    f.row::<ImportRow<F>>(1, 1).s -= F::ONE;
    for limb in 0..8 {
        f.row::<ImportRow<F>>(1, 1).acc[limb] += F::ONE;
        rejected(|| f.check_row(1), "ImportAir");
        f.row::<ImportRow<F>>(1, 1).acc[limb] -= F::ONE;
        f.row::<ImportRow<F>>(1, 1).context[limb] += F::ONE;
        rejected(|| f.check_row(1), "ImportAir");
        f.row::<ImportRow<F>>(1, 1).context[limb] -= F::ONE;
    }
}

#[test]
fn import_gap_equation() {
    let mut f = short_import();
    f.row::<ImportRow<F>>(1, 0).gap[0] += F::ONE;
    rejected(|| f.check_row(1), "ImportAir");
}

#[test]
fn short_import_has_zero_depth() {
    let mut f = short_import();
    f.row::<ImportRow<F>>(1, 0).d = F::ONE;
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
fn import_row_kind() {
    let mut f = short_import();
    // Enumerate padding and all three live kinds, including overlapping flags
    // and non-boolean values whose sum could still encode a live row.
    for short in [-F::ONE, F::ZERO, F::ONE, F::TWO] {
        for long in [-F::ONE, F::ZERO, F::ONE, F::TWO] {
            for end in [-F::ONE, F::ZERO, F::ONE, F::TWO] {
                let row = f.row::<ImportRow<F>>(1, 0);
                (row.short, row.long, row.end) = (short, long, end);
                f.row::<ImportRow<F>>(1, 1).end = short + long;
                let flags = [short, long, end];
                if flags.iter().all(|&x| x == F::ZERO || x == F::ONE)
                    && flags.iter().filter(|&&x| x == F::ONE).count() <= 1
                {
                    f.check_row(1);
                } else {
                    rejected(|| f.check_row(1), "ImportAir");
                }
            }
        }
    }
}

#[test]
fn path_row_kind() {
    let mut f = Fixture::standard();
    // The final row already satisfies r=1 and out=C for any active last flag.
    for more in [-F::ONE, F::ZERO, F::ONE, F::TWO] {
        for last in [-F::ONE, F::ZERO, F::ONE, F::TWO] {
            let row = f.row::<PathRow<F>>(2, 1);
            (row.more, row.last) = (more, last);
            if (more, last) == (F::ZERO, F::ZERO)
                || (more, last) == (F::ONE, F::ZERO)
                || (more, last) == (F::ZERO, F::ONE)
            {
                f.check_row(2);
            } else {
                rejected(|| f.check_row(2), "PathAir");
            }
        }
    }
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
    check(&f, 0, 0, &[(0, 1), (PV, -16), (2, 6), (END, 1), (TREE, 1)]);
    check(&short, 0, 0, &[(0, 1), (PV, -16), (2, 6), (END, 1)]);
    check(&short, 1, 0, &[(2, 6), (HASH, 2)]);
    check(&f, 1, 0, &[(2, 7), (HASH, 2), (PATH, 1)]);
    check(&f, 1, 2, &[(END, -1)]);
    check(&f, 1, 3, &[]);
    check(&f, 2, 0, &[(2, 1), (PATH, -1), (PATH, 1), (HASH, 2)]);
    check(&f, 2, 1, &[(PATH, -1), (HASH, 2)]);
    check(&f, 3, 0, &[(HASH, 2), (TREE, -1)]);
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
    for (i, limb) in a.s.iter_mut().chain(&mut a.n).enumerate() {
        *limb = F::from_usize(256 + i);
    }
    check(&f, 0, 0, 6);
    let a = f.row::<ImportRow<F>>(1, 0);
    for (i, limb) in a.t.iter_mut().chain(&mut a.gap).enumerate() {
        *limb = F::from_usize(256 + i);
    }
    a.d = F::from_u32(263); // byte(d - 1) is the seventh request.
    check(&f, 1, 0, 7);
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
