# Concrete boundary negative tests after decision 98

Each entry identifies a scalar constraint index or interaction index in the
generated production K VK. Indices start at zero within their AIR and kind.
The table gives one concrete negative test for each observed residual. For
an equation it reports a nonzero evaluation on the submitted matrix. For a
port it reports a nonzero signed multiplicity on a message whose **global**
sum across all AIRs is nonzero. A failed bus can have multiple contributors.
If the matrix omits the only provider, the residual can be visible solely on
the requesting AIR. For the single-cell cases, start with a complete debugger-accepted fixture,
increment the indicated cell by one and keep every other field fixed. Only
that AIR's row and its predecessor can change a global signed message sum.
Evaluate their changes exactly, require the debugger to reject the full
matrix, then restore the cell. These are concrete trace mutations. They
demonstrate rejection of a changed witness, without establishing that a
single-constraint deletion would accept it. The dedicated source-deletion
results are recorded separately. For a remaining gated equation, the
auditor changes the cells referenced by that equation to field values
`7 + (row × width + column) mod 997`. It restores each original value
whenever its restoration preserves that equation's nonzero residual, then
submits the full trace and records the retained (row, column) pairs.
Original semantic fixtures take priority
in this table when both kinds of test cover an index.

The closed-leaf open-expression equation `fvb = 0` is redundant defence in
depth. The checked expression store already fixes that field for these tags.
Deleting the equation changes the inventory fingerprint. The surviving store
constraints still reject a closed leaf with nonzero `fvb`. See mutation M5
in the [G3 independent verification](g3-independent-verification.md).

The test harness also requires the real debugger to reject each submitted
trace and checks the expected AIR or bus. Some fixtures stop before trace
construction. Groups include inherited constraints unrelated to the judgment
boundary. “Unobserved” means these tests produced no such residual at the
listed indices. This records both the evidence and its gaps. Reproduction
uses the same sources as the acceptance run.

```sh
VLEAN_BOUNDARY_COVERAGE=1 VLEAN_BOUNDARY_CELL_PROBES=1 RUST_TEST_THREADS=1 RAYON_NUM_THREADS=4 \
  cargo test -p vlean-circuit judgment_boundary -- --nocapture
```

[G2 dispositions and independent single-deletion results](g2-dispositions.md).

| AIR | Kind | Indices | Negative test | Concrete trace |
|---|---|---|---|---|
| imports | equation | 0 | Identically zero | compiled constant zero |
| imports | equation | 1 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 0)] changed |
| imports | equation | 2–9, 19 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| imports | equation | 10, 23 | assumption_alone_cannot_supply_positive_provider | row 0 column 10 incremented |
| imports | equation | 11, 26 | assumption_alone_cannot_supply_positive_provider | row 0 column 11 incremented |
| imports | equation | 12, 29 | assumption_alone_cannot_supply_positive_provider | row 0 column 12 incremented |
| imports | equation | 13, 32 | assumption_alone_cannot_supply_positive_provider | row 0 column 13 incremented |
| imports | equation | 14, 35 | assumption_alone_cannot_supply_positive_provider | row 0 column 14 incremented |
| imports | equation | 15, 38 | assumption_alone_cannot_supply_positive_provider | row 0 column 15 incremented |
| imports | equation | 16, 41 | assumption_alone_cannot_supply_positive_provider | row 0 column 16 incremented |
| imports | equation | 17, 44 | assumption_alone_cannot_supply_positive_provider | row 0 column 17 incremented |
| imports | equation | 18, 21 | assumption_alone_cannot_supply_positive_provider | row 0 column 34 incremented |
| imports | equation | 20 | assumption_alone_cannot_supply_positive_provider | row 1 column 0 incremented |
| imports | equation | 22 | assumption_alone_cannot_supply_positive_provider | row 0 column 37 incremented |
| imports | equation | 24 | assumption_alone_cannot_supply_positive_provider | row 0 column 18 incremented |
| imports | equation | 25 | assumption_alone_cannot_supply_positive_provider | row 1 column 18 incremented |
| imports | equation | 27 | assumption_alone_cannot_supply_positive_provider | row 0 column 19 incremented |
| imports | equation | 28 | assumption_alone_cannot_supply_positive_provider | row 1 column 19 incremented |
| imports | equation | 30 | assumption_alone_cannot_supply_positive_provider | row 0 column 20 incremented |
| imports | equation | 31 | assumption_alone_cannot_supply_positive_provider | row 1 column 20 incremented |
| imports | equation | 33 | assumption_alone_cannot_supply_positive_provider | row 0 column 21 incremented |
| imports | equation | 34 | assumption_alone_cannot_supply_positive_provider | row 1 column 21 incremented |
| imports | equation | 36 | assumption_alone_cannot_supply_positive_provider | row 0 column 22 incremented |
| imports | equation | 37 | assumption_alone_cannot_supply_positive_provider | row 1 column 22 incremented |
| imports | equation | 39 | assumption_alone_cannot_supply_positive_provider | row 0 column 23 incremented |
| imports | equation | 40 | assumption_alone_cannot_supply_positive_provider | row 1 column 23 incremented |
| imports | equation | 42 | assumption_alone_cannot_supply_positive_provider | row 0 column 24 incremented |
| imports | equation | 43 | assumption_alone_cannot_supply_positive_provider | row 1 column 24 incremented |
| imports | equation | 45 | assumption_alone_cannot_supply_positive_provider | row 0 column 25 incremented |
| imports | equation | 46 | assumption_alone_cannot_supply_positive_provider | row 1 column 25 incremented |
| imports | equation | 47 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 0), (0, 39)] changed |
| imports | equation | 48, 50 | assumption_alone_cannot_supply_positive_provider | row 0 column 40 incremented |
| imports | equation | 49 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 40)] changed |
| imports | equation | 51 | assumption_alone_cannot_supply_positive_provider | row 0 column 41 incremented |
| imports | port | 0, 6 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| imports | port | 1 | assumption_alone_cannot_supply_positive_provider | row 0 column 35 incremented |
| imports | port | 2–3 | assumption_alone_cannot_supply_positive_provider | row 0 column 36 incremented |
| imports | port | 4 | rebuilt_openings | unused occurrence |
| imports | port | 5 | duplicate_declaration_occurrences | repeated declaration slot |
| imports | port | 7 | assumption_alone_cannot_supply_positive_provider | row 0 column 41 incremented |
| exports | equation | 0–1, 4, 17 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| exports | equation | 2 | assumption_alone_cannot_supply_positive_provider | row 1 column 0 incremented |
| exports | equation | 3 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| exports | equation | 5, 7 | assumption_alone_cannot_supply_positive_provider | row 0 column 3 incremented |
| exports | equation | 6, 8 | assumption_alone_cannot_supply_positive_provider | row 0 column 6 incremented |
| exports | equation | 9–16 | assumption_alone_cannot_supply_positive_provider | row 0 column 8 incremented |
| exports | port | 0 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| exports | port | 1–4 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| export-leaf | equation | 0, 3, 6 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| export-leaf | equation | 1 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| export-leaf | equation | 2 | assumption_alone_cannot_supply_positive_provider | row 0 column 5 incremented |
| export-leaf | equation | 4–5 | assumption_alone_cannot_supply_positive_provider | row 0 column 6 incremented |
| export-leaf | port | 0–2 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| export-leaf | port | 3 | duplicate_declaration_occurrences | repeated declaration slot |
| export-leaf | port | 4 | rebuilt_openings | closed digest |
| export-leaf | port | 5 | rebuilt_openings | wrong export position |
| export-leaf | port | 6 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| slot-store | equation | 0, 28, 42–43 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| slot-store | equation | 1 | assumption_alone_cannot_supply_positive_provider | row 0 column 2 incremented |
| slot-store | equation | 2–3 | assumption_alone_cannot_supply_positive_provider | row 1 column 2 incremented |
| slot-store | equation | 4 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| slot-store | equation | 5 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 2), (1, 1)] changed |
| slot-store | equation | 6 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 2)] changed |
| slot-store | equation | 7–8, 31, 35, 39 | assumption_alone_cannot_supply_positive_provider | row 0 column 7 incremented |
| slot-store | equation | 9, 14 | assumption_alone_cannot_supply_positive_provider | row 0 column 8 incremented |
| slot-store | equation | 10, 24 | assumption_alone_cannot_supply_positive_provider | row 0 column 13 incremented |
| slot-store | equation | 11 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 11)] changed |
| slot-store | equation | 12 | assumption_alone_cannot_supply_positive_provider | row 0 column 42 incremented |
| slot-store | equation | 13 | assumption_alone_cannot_supply_positive_provider | row 0 column 43 incremented |
| slot-store | equation | 15 | assumption_alone_cannot_supply_positive_provider | row 0 column 11 incremented |
| slot-store | equation | 16 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 48)] changed |
| slot-store | equation | 17 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 48), (0, 53)] changed |
| slot-store | equation | 18 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 48), (0, 54)] changed |
| slot-store | equation | 19 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 48), (0, 58)] changed |
| slot-store | equation | 20 | assumption_alone_cannot_supply_positive_provider | row 0 column 10 incremented |
| slot-store | equation | 21 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 48), (0, 60)] changed |
| slot-store | equation | 22 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 48), (0, 62)] changed |
| slot-store | equation | 23, 25 | assumption_alone_cannot_supply_positive_provider | row 0 column 63 incremented |
| slot-store | equation | 26 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 65)] changed |
| slot-store | equation | 27 | assumption_alone_cannot_supply_positive_provider | row 0 column 66 incremented |
| slot-store | equation | 29 | assumption_alone_cannot_supply_positive_provider | row 0 column 67 incremented |
| slot-store | equation | 30, 32 | assumption_alone_cannot_supply_positive_provider | row 0 column 68 incremented |
| slot-store | equation | 33 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 70)] changed |
| slot-store | equation | 34, 36 | assumption_alone_cannot_supply_positive_provider | row 0 column 71 incremented |
| slot-store | equation | 37 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 73)] changed |
| slot-store | equation | 38, 40 | assumption_alone_cannot_supply_positive_provider | row 0 column 74 incremented |
| slot-store | equation | 41 | assumption_alone_cannot_supply_positive_provider | equation inputs [(0, 76)] changed |
| slot-store | port | 0–2, 6–21, 38 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| slot-store | port | 3–5 | assumption_alone_cannot_supply_positive_provider | row 0 column 2 incremented |
| slot-store | port | 22–31 | assumption_alone_cannot_supply_positive_provider | row 0 column 48 incremented |
| slot-store | port | 32–33 | duplicate_declaration_occurrences | repeated declaration slot |
| slot-store | port | 34 | assumption_alone_cannot_supply_positive_provider | row 0 column 65 incremented |
| slot-store | port | 35–37 | both_boundary_directions_exclude_block_admissions | judgment boundary in an inductive block admission |
| slot-store | port | 39 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| open-expression-0 | equation | 0, 4 | cuts_in_polymorphic_and_theorem_statements | row 0 column 0 incremented |
| open-expression-0 | equation | 1 | cuts_in_polymorphic_and_theorem_statements | row 0 column 2 incremented |
| open-expression-0 | equation | 2 | cuts_in_polymorphic_and_theorem_statements | row 0 column 10 incremented |
| open-expression-0 | equation | 3 | cuts_in_polymorphic_and_theorem_statements | row 0 column 7 incremented |
| open-expression-0 | port | 0–4 | cuts_in_polymorphic_and_theorem_statements | row 0 column 0 incremented |
| open-expression-0 | port | 5 | cuts_in_polymorphic_and_theorem_statements | row 0 column 1 incremented |
| open-expression-1 | equation | 0, 4 | carried_type_through_a_second_local | row 0 column 0 incremented |
| open-expression-1 | equation | 1 | carried_type_through_a_second_local | row 0 column 2 incremented |
| open-expression-1 | equation | 2–3 | carried_type_through_a_second_local | row 0 column 10 incremented |
| open-expression-1 | port | 0–8 | carried_type_through_a_second_local | row 0 column 0 incremented |
| open-expression-1 | port | 9 | carried_type_through_a_second_local | row 0 column 1 incremented |
| open-expression-2 | equation | 0, 4 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| open-expression-2 | equation | 1 | assumption_alone_cannot_supply_positive_provider | row 0 column 2 incremented |
| open-expression-2 | equation | 2 | assumption_alone_cannot_supply_positive_provider | row 0 column 10 incremented |
| open-expression-2 | equation | 3 | assumption_alone_cannot_supply_positive_provider | row 0 column 7 incremented |
| open-expression-2 | port | 0–3 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| open-expression-2 | port | 4 | rebuilt_openings | closed digest |
| open-expression-2 | port | 5 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| open-expression-3 | equation | 0, 4 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| open-expression-3 | equation | 1 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 2 incremented |
| open-expression-3 | equation | 2–3 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 10 incremented |
| open-expression-3 | port | 0–6, 8–11 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| open-expression-3 | port | 7 | local_slot_rejected_with_zero_bounds | zero bounds above a local slot |
| open-expression-3 | port | 12 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 1 incremented |
| open-expression-4 | equation | 0, 5 | infer_round_trip | row 0 column 0 incremented |
| open-expression-4 | equation | 1 | infer_round_trip | row 0 column 2 incremented |
| open-expression-4 | equation | 2–4 | infer_round_trip | row 0 column 10 incremented |
| open-expression-4 | port | 0–13 | infer_round_trip | row 0 column 0 incremented |
| open-expression-4 | port | 14 | infer_round_trip | row 0 column 1 incremented |
| open-expression-5 | equation | 0, 5 | open_reduction_cut_in_recorded_eta_derivation | row 0 column 0 incremented |
| open-expression-5 | equation | 1 | open_reduction_cut_in_recorded_eta_derivation | row 0 column 2 incremented |
| open-expression-5 | equation | 2–4 | open_reduction_cut_in_recorded_eta_derivation | row 0 column 10 incremented |
| open-expression-5 | port | 0–13 | open_reduction_cut_in_recorded_eta_derivation | row 0 column 0 incremented |
| open-expression-5 | port | 14 | open_reduction_cut_in_recorded_eta_derivation | row 0 column 1 incremented |
| open-expression-6 | equation | 0, 5 | cuts_in_polymorphic_and_theorem_statements | row 0 column 0 incremented |
| open-expression-6 | equation | 1 | cuts_in_polymorphic_and_theorem_statements | row 0 column 2 incremented |
| open-expression-6 | equation | 2–4 | cuts_in_polymorphic_and_theorem_statements | row 0 column 10 incremented |
| open-expression-6 | port | 0–13 | cuts_in_polymorphic_and_theorem_statements | row 0 column 0 incremented |
| open-expression-6 | port | 14 | cuts_in_polymorphic_and_theorem_statements | row 0 column 1 incremented |
| open-expression-7 | equation | 0, 6 | reduction_and_equality_round_trip | row 0 column 0 incremented |
| open-expression-7 | equation | 1 | reduction_and_equality_round_trip | row 0 column 2 incremented |
| open-expression-7 | equation | 2–5 | reduction_and_equality_round_trip | row 0 column 10 incremented |
| open-expression-7 | port | 0–18 | reduction_and_equality_round_trip | row 0 column 0 incremented |
| open-expression-7 | port | 19 | reduction_and_equality_round_trip | row 0 column 1 incremented |
| open-expression-8 | equation | 0, 5 | missing_declaration_opening_for_projection_owner | row 0 column 0 incremented |
| open-expression-8 | equation | 1 | missing_declaration_opening_for_projection_owner | row 0 column 2 incremented |
| open-expression-8 | equation | 2–4 | missing_declaration_opening_for_projection_owner | row 0 column 10 incremented |
| open-expression-8 | port | 0–14 | missing_declaration_opening_for_projection_owner | row 0 column 0 incremented |
| open-expression-8 | port | 15 | missing_declaration_opening_for_projection_owner | row 0 column 1 incremented |
| open-expression-9 | equation | 0, 4 | closed_literal_bridges | row 0 column 0 incremented |
| open-expression-9 | equation | 1 | closed_literal_bridges | row 0 column 2 incremented |
| open-expression-9 | equation | 2 | closed_literal_bridges | row 0 column 10 incremented |
| open-expression-9 | equation | 3 | closed_literal_bridges | row 0 column 7 incremented |
| open-expression-9 | port | 0–4 | closed_literal_bridges | row 0 column 0 incremented |
| open-expression-9 | port | 5 | closed_literal_bridges | row 0 column 1 incremented |
| open-expression-10 | equation | 0, 4 | closed_literal_bridges | row 0 column 0 incremented |
| open-expression-10 | equation | 1 | closed_literal_bridges | row 0 column 2 incremented |
| open-expression-10 | equation | 2 | closed_literal_bridges | row 0 column 10 incremented |
| open-expression-10 | equation | 3 | closed_literal_bridges | row 0 column 7 incremented |
| open-expression-10 | port | 0–4 | closed_literal_bridges | row 0 column 0 incremented |
| open-expression-10 | port | 5 | closed_literal_bridges | row 0 column 1 incremented |
| judgment-import-1 | equation | 0 | carried_type_through_a_second_local | row 0 column 0 incremented |
| judgment-import-1 | equation | 1 | loose_check_import | loose Check import |
| judgment-import-1 | equation | 2 | carried_type_through_a_second_local | row 0 column 16 incremented |
| judgment-import-1 | equation | 3 | carried_type_through_a_second_local | row 0 column 20 incremented |
| judgment-import-1 | equation | 4 | carried_type_through_a_second_local | row 0 column 31 incremented |
| judgment-import-1 | equation | 5 | carried_type_through_a_second_local | row 1 column 90 incremented |
| judgment-import-1 | port | 0–1, 3–15 | carried_type_through_a_second_local | row 0 column 0 incremented |
| judgment-import-1 | port | 2 | rebuilt_openings | scope rank |
| judgment-import-1 | port | 16 | rebuilt_openings | mode |
| judgment-import-1 | port | 17 | rebuilt_openings | unlisted assumption |
| judgment-import-1 | port | 18 | carried_type_through_a_second_local | row 0 column 90 incremented |
| judgment-export-1 | equation | 0, 7 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| judgment-export-1 | equation | 1–2, 5–6 | assumption_alone_cannot_supply_positive_provider | row 0 column 2 incremented |
| judgment-export-1 | equation | 3 | loose_export_and_out_of_scope_carried_type | judgment expression has loose bound variables |
| judgment-export-1 | equation | 4 | assumption_alone_cannot_supply_positive_provider | row 0 column 21 incremented |
| judgment-export-1 | port | 0–4, 6–10, 12–14, 16–22 | assumption_alone_cannot_supply_positive_provider | row 0 column 0 incremented |
| judgment-export-1 | port | 5, 11, 15 | exact_provider_kind_operands_and_rank | judgment export requires a positive provider rank |
| judgment-export-1 | port | 23 | assumption_alone_cannot_supply_positive_provider | missing exact judgment export provider |
| judgment-export-1 | port | 24 | assumption_alone_cannot_supply_positive_provider | row 0 column 1 incremented |
| judgment-import-2 | equation | 0, 5 | infer_round_trip | row 0 column 0 incremented |
| judgment-import-2 | equation | 1 | infer_round_trip | row 0 column 8 incremented |
| judgment-import-2 | equation | 2 | infer_round_trip | row 0 column 16 incremented |
| judgment-import-2 | equation | 3 | infer_round_trip | row 0 column 20 incremented |
| judgment-import-2 | equation | 4 | infer_round_trip | row 0 column 31 incremented |
| judgment-import-2 | port | 0–16 | infer_round_trip | row 0 column 0 incremented |
| judgment-import-2 | port | 17 | rebuilt_openings | unselected fact |
| judgment-import-2 | port | 18 | infer_round_trip | row 0 column 2 incremented |
| judgment-export-2 | equation | 0, 7 | infer_from_underivable_conditional_check | row 0 column 0 incremented |
| judgment-export-2 | equation | 1–2, 5–6 | infer_from_underivable_conditional_check | row 0 column 2 incremented |
| judgment-export-2 | equation | 3 | infer_from_underivable_conditional_check | row 0 column 13 incremented |
| judgment-export-2 | equation | 4 | infer_from_underivable_conditional_check | row 0 column 21 incremented |
| judgment-export-2 | port | 0–22 | infer_from_underivable_conditional_check | row 0 column 0 incremented |
| judgment-export-2 | port | 23 | exact_provider_kind_operands_and_rank | missing exact judgment export provider |
| judgment-export-2 | port | 24 | infer_from_underivable_conditional_check | row 0 column 1 incremented |
| judgment-import-3 | equation | 0, 5 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-import-3 | equation | 1 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 8 incremented |
| judgment-import-3 | equation | 2 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 16 incremented |
| judgment-import-3 | equation | 3 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 20 incremented |
| judgment-import-3 | equation | 4 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 31 incremented |
| judgment-import-3 | port | 0–17 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-import-3 | port | 18 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 2 incremented |
| judgment-export-3 | equation | 0, 7 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-export-3 | equation | 1–2, 5–6 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 2 incremented |
| judgment-export-3 | equation | 3 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 13 incremented |
| judgment-export-3 | equation | 4 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 21 incremented |
| judgment-export-3 | port | 0–23 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-export-3 | port | 24 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 1 incremented |
| judgment-import-4 | equation | 0, 5 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-import-4 | equation | 1 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 8 incremented |
| judgment-import-4 | equation | 2 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 16 incremented |
| judgment-import-4 | equation | 3 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 20 incremented |
| judgment-import-4 | equation | 4 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 31 incremented |
| judgment-import-4 | port | 0–4, 6–8, 10–17 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-import-4 | port | 5, 9 | slot_in_carried_type_needs_strictly_prior_admission | judgment operand slot lacks a prior public declaration |
| judgment-import-4 | port | 18 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 2 incremented |
| judgment-export-4 | equation | 0, 7 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-export-4 | equation | 1–2, 5–6 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 2 incremented |
| judgment-export-4 | equation | 3 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 13 incremented |
| judgment-export-4 | equation | 4 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 21 incremented |
| judgment-export-4 | port | 0–23 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 0 incremented |
| judgment-export-4 | port | 24 | disjoint_delta_glues_without_producer_rows_in_the_consumer | row 0 column 1 incremented |
| judgment-import-5 | equation | 0, 3 | check_and_level_round_trip | row 0 column 0 incremented |
| judgment-import-5 | equation | 1 | check_and_level_round_trip | row 0 column 4 incremented |
| judgment-import-5 | equation | 2 | check_and_level_round_trip | row 0 column 5 incremented |
| judgment-import-5 | port | 0–15 | check_and_level_round_trip | row 0 column 0 incremented |
| judgment-import-5 | port | 16 | check_and_level_round_trip | row 0 column 2 incremented |
| judgment-export-5 | equation | 0, 5 | check_and_level_round_trip | row 0 column 0 incremented |
| judgment-export-5 | equation | 1–2 | check_and_level_round_trip | row 0 column 2 incremented |
| judgment-export-5 | equation | 3 | check_and_level_round_trip | row 0 column 9 incremented |
| judgment-export-5 | equation | 4 | check_and_level_round_trip | row 0 column 10 incremented |
| judgment-export-5 | port | 0–4, 6–20 | check_and_level_round_trip | row 0 column 0 incremented |
| judgment-export-5 | port | 5 | lvlleq_export_rank_must_be_positive | rank-zero LvlLeq re-export |
| judgment-export-5 | port | 21 | loose_index_and_level_offset | missing exact judgment export provider |
| judgment-export-5 | port | 22 | check_and_level_round_trip | row 0 column 1 incremented |
| group-admission | equation | 0, 6, 10–12, 15–16 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 0 incremented |
| group-admission | equation | 1 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1)] changed |
| group-admission | equation | 2 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2)] changed |
| group-admission | equation | 3 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 3)] changed |
| group-admission | equation | 4 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 4)] changed |
| group-admission | equation | 5 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 5)] changed |
| group-admission | equation | 7 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 415 incremented |
| group-admission | equation | 8 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 416 incremented |
| group-admission | equation | 9 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 417 incremented |
| group-admission | equation | 13 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 421 incremented |
| group-admission | equation | 14 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 422 incremented |
| group-admission | equation | 17 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 425 incremented |
| group-admission | equation | 18 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 426 incremented |
| group-admission | equation | 19 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 427 incremented |
| group-admission | equation | 20 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 428 incremented |
| group-admission | equation | 21 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 429 incremented |
| group-admission | equation | 22 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 430 incremented |
| group-admission | equation | 23 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 431 incremented |
| group-admission | equation | 24 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 432 incremented |
| group-admission | equation | 25 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 433 incremented |
| group-admission | equation | 26 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 434 incremented |
| group-admission | equation | 27 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 435 incremented |
| group-admission | equation | 28 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 436 incremented |
| group-admission | equation | 29 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 437 incremented |
| group-admission | equation | 30 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 438 incremented |
| group-admission | equation | 31 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 439 incremented |
| group-admission | equation | 32 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 440 incremented |
| group-admission | equation | 33 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 441 incremented |
| group-admission | equation | 34 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 442 incremented |
| group-admission | equation | 35 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 443 incremented |
| group-admission | equation | 36 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 444 incremented |
| group-admission | equation | 37 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 445 incremented |
| group-admission | equation | 38 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 446 incremented |
| group-admission | equation | 39 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 447 incremented |
| group-admission | equation | 40 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 448 incremented |
| group-admission | equation | 41 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 449 incremented |
| group-admission | equation | 42 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 450 incremented |
| group-admission | equation | 43 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 451 incremented |
| group-admission | equation | 44 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 452 incremented |
| group-admission | equation | 45 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 453 incremented |
| group-admission | equation | 46 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 454 incremented |
| group-admission | equation | 47 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 455 incremented |
| group-admission | equation | 48–49, 79, 97 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 54 incremented |
| group-admission | equation | 50 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 59 incremented |
| group-admission | equation | 51 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 82 incremented |
| group-admission | equation | 52, 58 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 60 incremented |
| group-admission | equation | 53 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 105 incremented |
| group-admission | equation | 54 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 113 incremented |
| group-admission | equation | 55 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 121 incremented |
| group-admission | equation | 56 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 129 incremented |
| group-admission | equation | 57 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 6 incremented |
| group-admission | equation | 59 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 142 incremented |
| group-admission | equation | 60 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 150 incremented |
| group-admission | equation | 61 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 151 incremented |
| group-admission | equation | 62 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 89 incremented |
| group-admission | equation | 63 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 90 incremented |
| group-admission | equation | 64 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 91 incremented |
| group-admission | equation | 65 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 92 incremented |
| group-admission | equation | 66 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 93 incremented |
| group-admission | equation | 67 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 94 incremented |
| group-admission | equation | 68 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 95 incremented |
| group-admission | equation | 69 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 96 incremented |
| group-admission | equation | 70 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 164 incremented |
| group-admission | equation | 71 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 122 incremented |
| group-admission | equation | 72 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 172 incremented |
| group-admission | equation | 73 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 180 incremented |
| group-admission | equation | 74 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 181 incremented |
| group-admission | equation | 75 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 188 incremented |
| group-admission | equation | 76 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 189 incremented |
| group-admission | equation | 77 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 252 incremented |
| group-admission | equation | 78 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 417 incremented |
| group-admission | equation | 80 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 63 incremented |
| group-admission | equation | 81 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 255 incremented |
| group-admission | equation | 82 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 256 incremented |
| group-admission | equation | 83 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 257 incremented |
| group-admission | equation | 84 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 258 incremented |
| group-admission | equation | 85 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 259 incremented |
| group-admission | equation | 86 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 260 incremented |
| group-admission | equation | 87 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 261 incremented |
| group-admission | equation | 88 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 262 incremented |
| group-admission | equation | 89 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 74 incremented |
| group-admission | equation | 90 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 75 incremented |
| group-admission | equation | 91 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 76 incremented |
| group-admission | equation | 92 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 77 incremented |
| group-admission | equation | 93 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 78 incremented |
| group-admission | equation | 94 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 79 incremented |
| group-admission | equation | 95 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 80 incremented |
| group-admission | equation | 96 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 81 incremented |
| group-admission | equation | 98 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 86 incremented |
| group-admission | equation | 99 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 307 incremented |
| group-admission | equation | 100 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 308 incremented |
| group-admission | equation | 101 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 309 incremented |
| group-admission | equation | 102 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 310 incremented |
| group-admission | equation | 103 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 311 incremented |
| group-admission | equation | 104 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 312 incremented |
| group-admission | equation | 105 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 313 incremented |
| group-admission | equation | 106 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 314 incremented |
| group-admission | equation | 107 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 97 incremented |
| group-admission | equation | 108 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 98 incremented |
| group-admission | equation | 109 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 99 incremented |
| group-admission | equation | 110 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 100 incremented |
| group-admission | equation | 111 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 101 incremented |
| group-admission | equation | 112 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 102 incremented |
| group-admission | equation | 113 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 103 incremented |
| group-admission | equation | 114 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 104 incremented |
| group-admission | equation | 115–123, 125–129, 131–152, 154–155, 161–173, 184–185 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 1 incremented |
| group-admission | equation | 124 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 1 incremented |
| group-admission | equation | 130 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 194)] changed |
| group-admission | equation | 153 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 428)] changed |
| group-admission | equation | 156 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 320)] changed |
| group-admission | equation | 157 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 321)] changed |
| group-admission | equation | 158 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 322)] changed |
| group-admission | equation | 159 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 323)] changed |
| group-admission | equation | 160 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 324)] changed |
| group-admission | equation | 174 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 372)] changed |
| group-admission | equation | 175 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 373)] changed |
| group-admission | equation | 176 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 374)] changed |
| group-admission | equation | 177 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 375)] changed |
| group-admission | equation | 178 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 376)] changed |
| group-admission | equation | 179 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 377)] changed |
| group-admission | equation | 180 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 378)] changed |
| group-admission | equation | 181 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 379)] changed |
| group-admission | equation | 182 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 380)] changed |
| group-admission | equation | 183 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 381)] changed |
| group-admission | equation | 186 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 384)] changed |
| group-admission | equation | 187 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 385)] changed |
| group-admission | equation | 188 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 386)] changed |
| group-admission | equation | 189 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 1), (0, 387)] changed |
| group-admission | equation | 190–202, 204–223, 225–230, 232, 236–250, 260–261, 266–267 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 2 incremented |
| group-admission | equation | 203 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 175)] changed |
| group-admission | equation | 224 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 252)] changed |
| group-admission | equation | 231 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 440)] changed |
| group-admission | equation | 233 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 108)] changed |
| group-admission | equation | 234 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 323)] changed |
| group-admission | equation | 235 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 324)] changed |
| group-admission | equation | 251 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 131)] changed |
| group-admission | equation | 252 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 375)] changed |
| group-admission | equation | 253 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 376)] changed |
| group-admission | equation | 254 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 377)] changed |
| group-admission | equation | 255 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 378)] changed |
| group-admission | equation | 256 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 379)] changed |
| group-admission | equation | 257 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 380)] changed |
| group-admission | equation | 258 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 381)] changed |
| group-admission | equation | 259 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 382)] changed |
| group-admission | equation | 262 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 385)] changed |
| group-admission | equation | 263 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 386)] changed |
| group-admission | equation | 264 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 387)] changed |
| group-admission | equation | 265 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 388)] changed |
| group-admission | equation | 268–275, 278–282 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 3 incremented |
| group-admission | equation | 276 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 3), (0, 109)] changed |
| group-admission | equation | 277 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 3), (0, 111)] changed |
| group-admission | equation | 283–284 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 3), (0, 125)] changed |
| group-admission | equation | 285–291, 293–301, 303–305, 307–308 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 4 incremented |
| group-admission | equation | 292 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 4), (0, 141)] changed |
| group-admission | equation | 302 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 4), (0, 170)] changed |
| group-admission | equation | 306 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 4), (0, 119)] changed |
| group-admission | equation | 309 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 4), (0, 177)] changed |
| group-admission | equation | 310–311 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 4), (0, 178)] changed |
| group-admission | equation | 312–315 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 5 incremented |
| group-admission | port | 0–30, 34–36, 38–40, 44–46, 48–50 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 0 incremented |
| group-admission | port | 31 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 415 incremented |
| group-admission | port | 32 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 416 incremented |
| group-admission | port | 33 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 417 incremented |
| group-admission | port | 37, 41–42 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 6 incremented |
| group-admission | port | 43 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 421 incremented |
| group-admission | port | 47 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 422 incremented |
| group-admission | port | 51–52 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 30 incremented |
| group-admission | port | 53 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 425 incremented |
| group-admission | port | 54–97, 101–103, 105–107, 111–113, 115–117 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 1 incremented |
| group-admission | port | 98 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 426 incremented |
| group-admission | port | 99 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 427 incremented |
| group-admission | port | 100 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 428 incremented |
| group-admission | port | 104 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 429 incremented |
| group-admission | port | 108 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 430 incremented |
| group-admission | port | 109 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 431 incremented |
| group-admission | port | 110 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 432 incremented |
| group-admission | port | 114 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 433 incremented |
| group-admission | port | 118 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 434 incremented |
| group-admission | port | 119 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 435 incremented |
| group-admission | port | 120 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 436 incremented |
| group-admission | port | 121 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 437 incremented |
| group-admission | port | 122–165, 169–171, 173–175, 179–181, 183–185 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 2 incremented |
| group-admission | port | 166 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 438 incremented |
| group-admission | port | 167 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 439 incremented |
| group-admission | port | 168 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 440 incremented |
| group-admission | port | 172 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 441 incremented |
| group-admission | port | 176 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 442 incremented |
| group-admission | port | 177 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 443 incremented |
| group-admission | port | 178 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 444 incremented |
| group-admission | port | 182 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 445 incremented |
| group-admission | port | 186 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 446 incremented |
| group-admission | port | 187 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 447 incremented |
| group-admission | port | 188 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 448 incremented |
| group-admission | port | 189 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 449 incremented |
| group-admission | port | 190–218 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 3 incremented |
| group-admission | port | 219–222 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 125 incremented |
| group-admission | port | 223 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 450 incremented |
| group-admission | port | 224 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 451 incremented |
| group-admission | port | 225 | empty_family_and_nested_seals_exclude_judgment_occurrences | judgment boundary in an inductive block admission |
| group-admission | port | 226–267 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 4 incremented |
| group-admission | port | 268 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 452 incremented |
| group-admission | port | 269 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 453 incremented |
| group-admission | port | 270 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 454 incremented |
| group-admission | port | 271–282 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 5 incremented |
| group-admission | port | 283 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 455 incremented |
| group-nested-seal | equation | 0, 3–4 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 0 incremented |
| group-nested-seal | equation | 1 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 1 incremented |
| group-nested-seal | equation | 2 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 2 column 2 incremented |
| group-nested-seal | equation | 5 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 507 incremented |
| group-nested-seal | equation | 6 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 508 incremented |
| group-nested-seal | equation | 7 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 509 incremented |
| group-nested-seal | equation | 8 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 510 incremented |
| group-nested-seal | equation | 9 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 511 incremented |
| group-nested-seal | equation | 10 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 512 incremented |
| group-nested-seal | equation | 11 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 513 incremented |
| group-nested-seal | equation | 12 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 514 incremented |
| group-nested-seal | equation | 13 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 515 incremented |
| group-nested-seal | equation | 14 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 516 incremented |
| group-nested-seal | equation | 15 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 517 incremented |
| group-nested-seal | equation | 16 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 518 incremented |
| group-nested-seal | equation | 17 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 519 incremented |
| group-nested-seal | equation | 18 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 520 incremented |
| group-nested-seal | equation | 19 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 521 incremented |
| group-nested-seal | equation | 20 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 42 incremented |
| group-nested-seal | equation | 21, 30, 32 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 59 incremented |
| group-nested-seal | equation | 22 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 69 incremented |
| group-nested-seal | equation | 23 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 72 incremented |
| group-nested-seal | equation | 24 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 81 incremented |
| group-nested-seal | equation | 25 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 84 incremented |
| group-nested-seal | equation | 26 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 87 incremented |
| group-nested-seal | equation | 27 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 152 incremented |
| group-nested-seal | equation | 28–29, 31, 33–34 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 155 incremented |
| group-nested-seal | equation | 35 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 184 incremented |
| group-nested-seal | equation | 36 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 185 incremented |
| group-nested-seal | equation | 37 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 186 incremented |
| group-nested-seal | equation | 38 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 187 incremented |
| group-nested-seal | equation | 39 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 188 incremented |
| group-nested-seal | equation | 40 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 189 incremented |
| group-nested-seal | equation | 41 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 190 incremented |
| group-nested-seal | equation | 42 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 191 incremented |
| group-nested-seal | equation | 43 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 160 incremented |
| group-nested-seal | equation | 44 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 161 incremented |
| group-nested-seal | equation | 45 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 162 incremented |
| group-nested-seal | equation | 46 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 163 incremented |
| group-nested-seal | equation | 47 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 164 incremented |
| group-nested-seal | equation | 48 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 165 incremented |
| group-nested-seal | equation | 49 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 166 incremented |
| group-nested-seal | equation | 50 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 167 incremented |
| group-nested-seal | equation | 51–63, 65–68, 70–71, 98 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 1 incremented |
| group-nested-seal | equation | 64, 80, 100 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 227 incremented |
| group-nested-seal | equation | 69 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 259 incremented |
| group-nested-seal | equation | 72 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 299 incremented |
| group-nested-seal | equation | 73 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 300 incremented |
| group-nested-seal | equation | 74 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 301 incremented |
| group-nested-seal | equation | 75 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 302 incremented |
| group-nested-seal | equation | 76 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 303 incremented |
| group-nested-seal | equation | 77 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 304 incremented |
| group-nested-seal | equation | 78 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 305 incremented |
| group-nested-seal | equation | 79 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 306 incremented |
| group-nested-seal | equation | 81 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 296 incremented |
| group-nested-seal | equation | 82 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 380 incremented |
| group-nested-seal | equation | 83 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 381 incremented |
| group-nested-seal | equation | 84 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 382 incremented |
| group-nested-seal | equation | 85 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 383 incremented |
| group-nested-seal | equation | 86 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 384 incremented |
| group-nested-seal | equation | 87 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 385 incremented |
| group-nested-seal | equation | 88 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 386 incremented |
| group-nested-seal | equation | 89 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 387 incremented |
| group-nested-seal | equation | 90 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 307 incremented |
| group-nested-seal | equation | 91 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 308 incremented |
| group-nested-seal | equation | 92 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 309 incremented |
| group-nested-seal | equation | 93 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 310 incremented |
| group-nested-seal | equation | 94 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 311 incremented |
| group-nested-seal | equation | 95 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 312 incremented |
| group-nested-seal | equation | 96 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 313 incremented |
| group-nested-seal | equation | 97 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 314 incremented |
| group-nested-seal | equation | 99 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 224 incremented |
| group-nested-seal | equation | 101 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 343 incremented |
| group-nested-seal | equation | 102 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 456 incremented |
| group-nested-seal | equation | 103 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 457 incremented |
| group-nested-seal | equation | 104 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 458 incremented |
| group-nested-seal | equation | 105 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 459 incremented |
| group-nested-seal | equation | 106 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 460 incremented |
| group-nested-seal | equation | 107 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 461 incremented |
| group-nested-seal | equation | 108 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 462 incremented |
| group-nested-seal | equation | 109 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 463 incremented |
| group-nested-seal | equation | 110 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 354 incremented |
| group-nested-seal | equation | 111 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 355 incremented |
| group-nested-seal | equation | 112 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 356 incremented |
| group-nested-seal | equation | 113 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 357 incremented |
| group-nested-seal | equation | 114 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 358 incremented |
| group-nested-seal | equation | 115 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 359 incremented |
| group-nested-seal | equation | 116 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 360 incremented |
| group-nested-seal | equation | 117 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 361 incremented |
| group-nested-seal | equation | 118–130, 132, 134–135, 137, 141 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 2 incremented |
| group-nested-seal | equation | 131 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 2 column 227 incremented |
| group-nested-seal | equation | 133, 140, 142–169 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 2 incremented |
| group-nested-seal | equation | 136 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 2 column 259 incremented |
| group-nested-seal | equation | 138 | empty_family_and_nested_seals_exclude_judgment_occurrences | equation inputs [(0, 2), (0, 342)] changed |
| group-nested-seal | equation | 139 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 2 column 343 incremented |
| group-nested-seal | port | 0 | empty_family_and_nested_seals_exclude_judgment_occurrences | judgment boundary in an inductive block admission |
| group-nested-seal | port | 1–48, 50–51, 53–55, 57–58, 60–62, 64–66, 68–72 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 0 incremented |
| group-nested-seal | port | 49, 52, 56, 59, 63, 67, 73–74 | seal_without_admitted_slot_data | judgment boundary in an inductive block admission |
| group-nested-seal | port | 75 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 35 incremented |
| group-nested-seal | port | 76–162, 165–166, 168–173, 175–177, 181–184, 186–191, 193–195 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 1 incremented |
| group-nested-seal | port | 163–164 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 1 incremented |
| group-nested-seal | port | 167 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 507 incremented |
| group-nested-seal | port | 174 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 508 incremented |
| group-nested-seal | port | 178 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 509 incremented |
| group-nested-seal | port | 179 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 510 incremented |
| group-nested-seal | port | 180 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 511 incremented |
| group-nested-seal | port | 185 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 512 incremented |
| group-nested-seal | port | 192 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 513 incremented |
| group-nested-seal | port | 196 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 514 incremented |
| group-nested-seal | port | 197 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 515 incremented |
| group-nested-seal | port | 198 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 516 incremented |
| group-nested-seal | port | 199–280, 283–289, 291–296, 298–300 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 2 incremented |
| group-nested-seal | port | 281–282 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 1 column 2 incremented |
| group-nested-seal | port | 290 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 517 incremented |
| group-nested-seal | port | 297 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 518 incremented |
| group-nested-seal | port | 301 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 519 incremented |
| group-nested-seal | port | 302 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 520 incremented |
| group-nested-seal | port | 303 | empty_family_and_nested_seals_exclude_judgment_occurrences | row 0 column 521 incremented |

The table covers 734 equation indices and 992 port indices. 733 equation indices and 992 port indices had an observed residual. The frozen random-window inventory separately checks registered counts and fingerprints.
