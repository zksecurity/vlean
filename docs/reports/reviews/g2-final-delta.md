I found no soundness defect and no change to K's public layout in `ade46c7..8c1204b`. The one real gap is that no test exercises the new occurrence checks from `8636618`; two docs items from the earlier review are also still open. The full report follows, as requested.

# Delta review: G2 kernel judgment boundary, `ade46c7..HEAD`

**Commit reviewed.** HEAD = `8c1204b850e12240dbe5c003e32b482ce84d3929`, on branch `review-g2-kernel-circuit`. The delta is 7 commits: `7e3b128`, `8636618`, `191e8ee`, `f23be82`, `dc79996`, `66952da` and `8c1204b`.

**What I compared against.**
- DESIGN §8.14 (and .1–.4) and §12.
- Native `vlean-refcheck/src/boundary.rs`.
- The prior reviews `docs/reports/reviews/g2-committed-code.md` and `g2-design-review.md`.

As instructed, I ran no builds or tests, made no tracked edits and started no delegates. Every claim comes from reading the source.

## Verdict

- **Soundness:** I found no defect. `8636618` only tightens K so it matches native replay. It does not weaken any check.
- **K public layout:** unchanged.
  - The public values are still the 8-limb import fold (`imports`) and the 8-limb export root (`exports`).
  - `lib.rs` is untouched, so `IMPORTS_AIR` and `EXPORTS_AIR` keep their indices.
  - The two new buses are added at the end of `Bus`, so existing bus indices don't move.
  - The new `exported` column on `slot-store` is created after the `Slot` message fields are collected, so the `Slot` message is unchanged.
- **Accepted positive pieces:** I found no regression by reading. Each new constraint matches a condition native already enforces.
- **Findings:** one Medium (test coverage of `8636618`), two Low (documentation), two Nits.

## `8636618`: per-slot fixed import and selected export occurrences

**Import side.** In `slot-store`, every valid row with rank 0 calls `provide_once(DeclarationImportOccurrence, [seq], im)`.
- In `imports`, after `g` is reassigned to `g − j`, every declaration row looks up `DeclarationImportOccurrence(slot)` with count `g − j`.
- Judgment rows (`j`) take no part.
- Slot `seq` values are unique. `sequence()` and `next_valid()` force valid rows to be a prefix and strictly increasing, so no id can repeat across a padding gap.
- Because the provider is fixed with weight 1, LogUp then enforces three things:
  - every declaration import row names an imported (rank 0) slot;
  - no slot has two declaration import rows;
  - every imported slot has exactly one declaration import row.
- Before this commit only "at least one" was enforced. `Imported → import-opening → ImportCore` gave that, and the free-multiplicity `ImportCore` and `VerifiedImport` providers let one opening serve duplicate rows.

**Export side.** In `slot-store`, `selected = adm · exported` uses a flag that is boolean under `adm`, and the product is zero on rows that are invalid or imported.
- `provide_once(DeclarationExportOccurrence, [seq], selected)` pairs with the export leaf's lookup, which has count `g − j`.
- The result: each declaration leaf names a distinct admitted slot, and each slot the prover marks selected has exactly one leaf.
- The prover chooses `exported`, but any mismatch leaves LogUp unbalanced.
- Judgment leaves take no part.

**Parity.** These are exactly the four checks in native `Boundary::new`:
- "import row names a non-imported slot";
- "duplicate import opening for slot";
- "imported slot lacks a boundary opening";
- "export row names a non-admitted slot" together with "duplicate export slot".

So this closes design-review F9 (soundness-neutral parity) in K. A repeated declaration hypothesis was never a soundness problem, so this is parity, not a soundness fix.

**Multiplicity hygiene.**
- `im` is boolean: `is_zero` is exact under `v`, and the product with `v` is zero on padding rows.
- `adm = v − im` is boolean, and `selected` is a product of booleans.
- `g − j` is boolean because `j = g·judgment` with `judgment` constrained boolean under `g`.
- `slot-store` is a standalone AIR, so §12 item 15 (group padding) does not apply.

**Completeness.**
- The witness sets `exported` from `cert.declaration_exports()`, which covers both the legacy `exports` and the declaration `ExportEntry`s, using the normalized ids of the same certificate whose `row.seq` it iterates.
- Imports need no witness change, since the fixed provider takes its multiplicity from the slot's rank.

**Other changes in the delta.**
- The DESIGN text "whether or not selected for export" (near line 2000) is consistent with the circuit. The export operand's `Admitted(id, rank)` lookup does not depend on `exported`, and native uses `facts.admitted` the same way.
- In `judgment.rs`, `position` is part of the `JudgmentExport` message. The leaf pins it to its `index`, so the earlier F8 ("free position") was only cosmetic. The "wrong export position" mutation is a genuine rejection.

## Tests and regression gates since `ade46c7`

**`judgment_boundary.rs`.** This file runs every replay fixture in `vlean-refcheck/tests/replay/judgment_boundary{,_projection}.rs` through `check()`.
- If both native and K accept, it runs the debug prover and checks both public digests against native.
- If native refuses and the witness succeeds, the AIR must refuse (`reject_trace`).
- If both refuse at the witness, it counts as parity.
- `f23be82` replaced the placeholder `core: [0;8]` values with recomputed cores. Those negatives now get past the witness core check and reach the AIRs. This improves on prior F1/F3.

**`judgment_boundary_rebuilt_openings`.** This test applies 11 trace mutations through `build_with` (the edit happens after witness generation):
- unlisted assumption;
- unused occurrence;
- position;
- scope rank (bound);
- mode;
- unselected kind;
- open and closed digest, with the core rebuilt through the public fold;
- wrong export rank;
- wrong export position;
- a leaf switched from judgment to slot.

The design-review F5 requirement (failures must come from constraints, not the filler) is met for these.

**`judgment_boundary_single_deletions` and `judgment-field-probes.txt`.** These pin, per AIR, the count of constraints and interactions and the field sums, and check that deleting any single constraint or interaction is detectable. They cover `imports`, `exports`, `export-leaf` and `slot-store` (44 constraints and 40 interactions, including the new ones).

**Gates.**
- `AIR_TARGET` goes from 203 to 224, which equals the 224 entries in `g2-keys.json` under `K_inventory`.
- `g2-keys.json` records K, L, J0 and J pins, checked by `judgment_boundary_production_key_pins`. Its `K_bits.total` is 100.0898 and `L_bits.total` is 100.0117, both at least 100.
- The Link audit row changes from (56,78,99) to (57,78,100), with totals (1992,637,2667).
- A codec test was added for an absent boundary after the prefix.
- `check.py` now refuses an fvar in a closed expression.
- No AIR changed after `8636618`: `dc79996` only touched the witness (`build_with`) and tests, and `66952da` and `8c1204b` only touched pins and tests. So the pins are consistent with HEAD, assuming they were generated at `66952da` as committed.

## Findings

**D1. Medium (test coverage of `8636618`): no test can fail if the new occurrence buses are removed.**
- **Problem:** the filler refuses both duplicates before any constraint runs:
  - `hash_witness.rs:87–92` gives "duplicate import slot";
  - `witness.rs:1116` gives "duplicate export slot".
  So certificate-level duplicate fixtures stop at the witness. None of the 11 trace mutations adds a duplicate declaration import row or leaf, or flips `slot-store.exported`.
- The deletion probe only shows that each interaction is present in the DAG. It does not show that a duplicate is rejected.
- **Failure case:** revert `8636618`'s two `provide_once` calls and their lookups. Every current test except the probe golden file still passes, and a K that accepts a doubled declaration import row (native: "duplicate import opening for slot") would not be caught.
- **Smallest fix:** add three mutations to `judgment_boundary_rebuilt_openings`:
  - **"duplicate declaration import":** on a certificate with one declaration import row, clone that row, recompute `remaining`, `previous`/`accumulator` and the `imports` public fold. Expect a LogUp failure.
  - **"unexported selection":** set `exported = 1` on an admitted, unexported slot row in the producer.
  - **"dropped selection":** set `exported = 0` on the exported slot.

  Optionally also add a duplicated declaration leaf, with the export tree rebuilt.

**D2. Low (unrecorded gate change and stale inventory).**
- **Problem:** `AIR_TARGET` was raised from 203 to 224, which is exactly the measured K count, leaving no headroom. Both prior reviews said that changing this target is the owner's decision. No Appendix A row records it.
- **Stale text:**
  - DESIGN §8.13 still reads "K has 203 AIRs (173 standalone, 30 groups …) … K meets the local 203-AIR test bound".
  - DESIGN line 105 still cites 203 AIRs.
- **Smallest fix:**
  - add an Appendix A row (raised target, 224 = 203 + 11 open-expression + 10 judgment-opening AIRs, awaiting owner confirmation);
  - update the §8.13 inventory paragraph from `g2-keys.json` (224 AIRs; K 100.0898 bits; L 100.0117 bits);
  - note the remaining headroom of 32 below `RECURSION_AIR_LIMIT = 256`.

**D3. Low (documentation drift carried over from prior F4/F5).**
- **Stale statement:** §8.14.4 still says circuit intake "refuses judgment occurrences explicitly; G2 owns the AIRs". This has been false since `83c202c`.
- **Not recorded anywhere in DESIGN:**
  - the `BatchMode` mechanism;
  - the declaration occurrence buses added here;
  - the open and closed hash split;
  - support sets as AXSET-hashed sets of `EXPR_FVAR` digests;
  - the binding assumption that support sets rely on (prior F5; §12 item 10 has no entry).
- **Smallest fix:** add a §8.14.5 "G2 kernel AIRs" paragraph covering those points and the AXSET-binding assumption, and add the assumption to §12 item 10.

**D4. Nit.** `tests.rs:4199` (`judgment_boundary_kernel_intake`) was weakened to `assert!(…is_err())`.
- **Problem:** this is a filler refusal and no longer pins which check fires.
- **Fix:** assert `"judgment import core mismatch"` for the import half and the missing-provider message for the export half, or delete this half as superseded by `judgment_boundary.rs`.

**D5. Nit.** When native and the K witness both refuse a fixture, `check()` counts it as parity. It does not report whether the AIRs ever saw it.
- **Problem:** the ROADMAP G2 clause "refuses … exactly when reference replay does" is only witness-level for those fixtures, and nothing records which negatives reached `reject_trace`. `reject_trace` also accepts any LogUp or constraint failure, so a mutation could be rejected for a reason other than the one it targets.
- **Fix:** have `check()` count or log witness-level refusals. Optionally match `reject_trace` on the expected AIR name (it is in the "nonzero value on air …" message) for the constraint-type mutations.

## Not verified

- I built and ran nothing. That covers whether the probe golden file, the key pins, the `AIR_TARGET` inventory test and the Link audit totals reproduce at HEAD, and whether every mutation in `judgment_boundary_rebuilt_openings` fails for the intended reason rather than an incidental one.
- Which certificate-level negatives in the included replay fixtures reach the AIRs, as opposed to stopping at the witness (see D5).
- G2's remaining ROADMAP items are still unchecked: `judgment_piece_proof` (marked `#[ignore]`), recursive fit measurement, and the full list of trace mutations from prior F3. These include:
  - LvlLeq offsets;
  - a support violation at trace level;
  - a carried-type mutation;
  - an export operand slot at or above the provider rank at trace level;
  - a batch with block mode set to 1.

  Some of these may already be covered by certificate-level fixtures that reach the AIR (see D5).
