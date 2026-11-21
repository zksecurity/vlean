# Concrete boundary negative tests after decision 98

Each entry identifies a scalar constraint index or interaction index in the
generated production K VK. Indices start at zero within their AIR and kind.
The table gives one concrete negative test for each observed residual. For
an equation it reports a nonzero evaluation on the submitted matrix. For a
port it reports a nonzero signed multiplicity on a message whose **global**
sum across all AIRs is nonzero. A failed bus can have multiple contributors.
If the matrix omits the only provider, the residual can be visible solely on
the requesting AIR. A passing positive fixture exercises additional paths.

The test harness also requires the real debugger to reject each submitted
trace and checks the expected AIR or bus. Some fixtures stop before trace
construction. Groups include inherited constraints unrelated to the judgment
boundary. “Unobserved” means these tests produced no such residual at the
listed indices. This records both the evidence and its gaps. Reproduction
uses the same sources as the acceptance run.

```sh
VLEAN_BOUNDARY_COVERAGE=1 RUST_TEST_THREADS=1 RAYON_NUM_THREADS=8 \
  cargo test -p vlean-circuit judgment_boundary -- --nocapture
```

[G2 dispositions and independent single-deletion results](g2-dispositions.md).

| AIR | Kind | Indices | Negative test | Concrete trace |
|---|---|---|---|---|
| imports | equation | 0–51 | Unobserved | — |
| imports | port | 0–3, 6–7 | Unobserved | — |
| imports | port | 4 | rebuilt_openings | unused occurrence |
| imports | port | 5 | duplicate_declaration_occurrences | repeated declaration slot |
| exports | equation | 0–17 | Unobserved | — |
| exports | port | 0–4 | Unobserved | — |
| export-leaf | equation | 0–6 | Unobserved | — |
| export-leaf | port | 0–2, 6 | Unobserved | — |
| export-leaf | port | 3 | duplicate_declaration_occurrences | repeated declaration slot |
| export-leaf | port | 4 | rebuilt_openings | closed digest |
| export-leaf | port | 5 | rebuilt_openings | wrong export position |
| slot-store | equation | 0–43 | Unobserved | — |
| slot-store | port | 0–31, 34, 38–39 | Unobserved | — |
| slot-store | port | 32–33 | duplicate_declaration_occurrences | repeated declaration slot |
| slot-store | port | 35–37 | both_boundary_directions_exclude_block_admissions | judgment boundary in an inductive block admission |
| open-expression-0 | equation | 0–4 | Unobserved | — |
| open-expression-0 | port | 0–5 | Unobserved | — |
| open-expression-1 | equation | 0–4 | Unobserved | — |
| open-expression-1 | port | 0–9 | Unobserved | — |
| open-expression-2 | equation | 0–4 | Unobserved | — |
| open-expression-2 | port | 0–3, 5 | Unobserved | — |
| open-expression-2 | port | 4 | rebuilt_openings | closed digest |
| open-expression-3 | equation | 0–4 | Unobserved | — |
| open-expression-3 | port | 0–6, 8–12 | Unobserved | — |
| open-expression-3 | port | 7 | local_slot_rejected_with_zero_bounds | zero bounds above a local slot |
| open-expression-4 | equation | 0–5 | Unobserved | — |
| open-expression-4 | port | 0–14 | Unobserved | — |
| open-expression-5 | equation | 0–5 | Unobserved | — |
| open-expression-5 | port | 0–14 | Unobserved | — |
| open-expression-6 | equation | 0–5 | Unobserved | — |
| open-expression-6 | port | 0–14 | Unobserved | — |
| open-expression-7 | equation | 0–6 | Unobserved | — |
| open-expression-7 | port | 0–19 | Unobserved | — |
| open-expression-8 | equation | 0–5 | Unobserved | — |
| open-expression-8 | port | 0–15 | Unobserved | — |
| open-expression-9 | equation | 0–4 | Unobserved | — |
| open-expression-9 | port | 0–5 | Unobserved | — |
| open-expression-10 | equation | 0–4 | Unobserved | — |
| open-expression-10 | port | 0–5 | Unobserved | — |
| judgment-import-1 | equation | 0, 2–5 | Unobserved | — |
| judgment-import-1 | equation | 1 | loose_check_import | loose Check import |
| judgment-import-1 | port | 0–1, 3–15, 18 | Unobserved | — |
| judgment-import-1 | port | 2 | rebuilt_openings | scope rank |
| judgment-import-1 | port | 16 | rebuilt_openings | mode |
| judgment-import-1 | port | 17 | rebuilt_openings | unlisted assumption |
| judgment-export-1 | equation | 0–2, 4–7 | Unobserved | — |
| judgment-export-1 | equation | 3 | loose_export_and_out_of_scope_carried_type | judgment expression has loose bound variables |
| judgment-export-1 | port | 0–4, 6–10, 12–14, 16–22, 24 | Unobserved | — |
| judgment-export-1 | port | 5, 11, 15 | exact_provider_kind_operands_and_rank | judgment export requires a positive provider rank |
| judgment-export-1 | port | 23 | assumption_alone_cannot_supply_positive_provider | missing exact judgment export provider |
| judgment-import-2 | equation | 0–5 | Unobserved | — |
| judgment-import-2 | port | 0–16, 18 | Unobserved | — |
| judgment-import-2 | port | 17 | rebuilt_openings | unselected fact |
| judgment-export-2 | equation | 0–7 | Unobserved | — |
| judgment-export-2 | port | 0–22, 24 | Unobserved | — |
| judgment-export-2 | port | 23 | exact_provider_kind_operands_and_rank | missing exact judgment export provider |
| judgment-import-3 | equation | 0–5 | Unobserved | — |
| judgment-import-3 | port | 0–18 | Unobserved | — |
| judgment-export-3 | equation | 0–7 | Unobserved | — |
| judgment-export-3 | port | 0–24 | Unobserved | — |
| judgment-import-4 | equation | 0–5 | Unobserved | — |
| judgment-import-4 | port | 0–4, 6–8, 10–18 | Unobserved | — |
| judgment-import-4 | port | 5, 9 | slot_in_carried_type_needs_strictly_prior_admission | judgment operand slot lacks a prior public declaration |
| judgment-export-4 | equation | 0–7 | Unobserved | — |
| judgment-export-4 | port | 0–24 | Unobserved | — |
| judgment-import-5 | equation | 0–3 | Unobserved | — |
| judgment-import-5 | port | 0–16 | Unobserved | — |
| judgment-export-5 | equation | 0–5 | Unobserved | — |
| judgment-export-5 | port | 0–4, 6–20, 22 | Unobserved | — |
| judgment-export-5 | port | 5 | lvlleq_export_rank_must_be_positive | rank-zero LvlLeq re-export |
| judgment-export-5 | port | 21 | loose_index_and_level_offset | missing exact judgment export provider |
| group-admission | equation | 0–315 | Unobserved | — |
| group-admission | port | 0–224, 226–283 | Unobserved | — |
| group-admission | port | 225 | empty_family_and_nested_seals_exclude_judgment_occurrences | judgment boundary in an inductive block admission |
| group-nested-seal | equation | 0–169 | Unobserved | — |
| group-nested-seal | port | 0 | empty_family_and_nested_seals_exclude_judgment_occurrences | judgment boundary in an inductive block admission |
| group-nested-seal | port | 1–48, 50–51, 53–55, 57–58, 60–62, 64–66, 68–72, 75–303 | Unobserved | — |
| group-nested-seal | port | 49, 52, 56, 59, 63, 67, 73–74 | seal_without_admitted_slot_data | judgment boundary in an inductive block admission |

The table covers 734 equation indices and 992 port indices. 2 equation indices and 35 port indices had an observed residual. The frozen random-window inventory separately checks registered counts and fingerprints.
