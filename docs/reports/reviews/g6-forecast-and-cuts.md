# Review of the G4 verification dispositions at 98e7e12 (range 4c7db6f..98e7e12)

**Verdict.** None of these changes affects soundness. They touch the untrusted planner, the forecast driver and test code; the only trusted-crate edit is a test-only stderr change in `vlean-verify` (c6bb242). But the main F1 disposition calibrates in the wrong coordinates, so the corrected forecast is pessimistic. The driver also no longer reproduces its archived output. And f0f832f changes how the two large G4 targets are cut, while DESIGN still describes the old cutter.

I only read source and committed files. The one thing I ran was small read-only Python queries over committed JSON (`prefix.json`, `init-units.ndjson.gz`, `count.json`, `unit-*.json`). I ran no builds, tests, scans, proofs or the driver.

## 1. High: the packing calibration doesn't match how the forecast uses the model

**Where:** `scripts/judgment-split-demo.py:951–958` (98e7e12), applied through `packing(...)` at `:650`, `:688` and `:702`.

**What the code does:**
- `prefix_ratios` divides each prefix batch's measured padded cells by `model(actual trace rows, actual trace terms)`. That is the batch's own trace size after interning, `measured.unsplit.cost.rows` and `.terms`.
- `pack_ordinary` evaluates the same model on summed per-unit inputs. Those are `units[i]["rule_rows"]` and `store_rows.expressions` (or `pieces[0]` for native units), added up across the batch.
- Shared subterms are interned once per batch, so the summed inputs are much larger than the actual trace size.

**What I measured on the 17 measured batches in `prefix.json`:**

| Quantity | Value |
|---|---|
| Summed rows per batch | ≈250,000 (the batches were packed to the row cap with summed rows) |
| Actual trace rows | 130,009–171,860 |
| Summed expressions | 116k–146k |
| Actual terms | 64k–90k |
| Measured cells / model(actual), median | **1.333** (1.08–1.49), so `packed_percent = 133` |
| Measured cells / model(summed), median | **0.830** (0.54–0.95) |

**Consequences:**
- Measured in the coordinates the forecast actually uses, the unscaled model already over-predicts packed batches by about 17% at the median. The row cap is also conservative: batches at 250k summed rows have at most 172k real rows.
- Applying ×1.33 on top makes the default `projected_cost` and `repacked_measured_scenario` pessimistic.
- Inferring from the G4 verifier's scale table (I did not run it), the default moves from 1,538 batches / 5,303 proofs / 62 proof-hours / 86 h to roughly 1,840+ batches / 6,200+ proofs / 74 proof-hours / 99 h.
- This also undercuts the premise of the verifier's F1 (`g4-independent-verification.md` §D and "Findings"). That comparison was made in the same actual-size coordinates. On the summed inputs, the prefix data doesn't show "packs them too densely".
- Singletons go the other way: the verifier found the model under-predicts them by a median of 1.15, up to 1.42, because there is no deduplication. One global factor is wrong in both directions.

**Suggested fix:**
- Calibrate against `model(Σ per-unit rows, Σ per-unit expressions)`, the inputs `pack_ordinary` uses.
- Treat packed batches and singletons separately. For example, keep 1.00 or the summed-coordinate median for packed batches, and apply about 1.15 only to batches of one non-native unit.
- Caveat: the 17 prefix batches are early, heavily shared first-pass units. That limits how far either factor carries over to the forecast's batches.

**Also in this area:**
- The comment at `:1011–1012` says "measured singleton and split piece cells stay exact". That holds only for isolated units. A measured singleton that goes through `pack_ordinary` is charged `max(cells, scaled model)`, which can exceed its measured cells.
- A unit with no native record (only a first-pass recording) whose scaled model exceeds `cell_limit` would hit `ValueError("no fitting ready unit")` at `:686`. `baseline` is filtered with the unscaled model. Today no such unit exists at any of 100–145% (I checked `init-units`), so this is latent only.

## 2. Medium: the driver no longer reproduces its archived output, and the forecast changes aren't reflected in the docs

**`--count-strict --check` now fails.** 98e7e12 changed `count_strict`, but neither `count.json` nor any new output file was committed. The verifier's byte-for-byte reproduction no longer holds at HEAD. The check at `:1122–1123` will raise "archived count differs from recomputation" because of:
- the new `uniform_prior_sensitivity` key;
- `classes` now going through `outcome_class` (the N-b fix);
- the 133% scale in `projected_cost` and `repacked_measured_scenario`;
- the new `packed_model_*` keys.

`count.json` still shows `classes` with "other failure", 1,538 batches and 5,303 proofs, and has no uniform key.

**`--calibrate-g4 --check` cannot pass.** `docs/reports/recorder-search/g4-recalibration.json` was never committed, so `dest.read_bytes()` at `:1049` raises `FileNotFoundError`.

**The two modes are mixed up.** The `historical` branch (`:1040–1052`) says only the calibration and the alternate prior are "new observations". But the default `--count-strict` path now also applies the calibration. Regenerating it would silently overwrite the archived G4 `projected_cost` in `count.json`, and `count.json` is the file whose input hashes and reproduction G4 relied on.
- **Recommendation:** keep the default path at 100% so the G4 archive still reproduces. Put the calibration and the prior comparison only in `--calibrate-g4`. Commit its output, or regenerate `count.json` and say so.

**DESIGN and ROADMAP are unchanged.** DESIGN §10.23 still gives 5,303 proofs, about 62 proof-hours and about 86 h (`DESIGN.md:7066–7077`), with no calibration or range. DESIGN is the source of truth, so F1 is fixed in code only. Given finding 1, the right text probably isn't the verifier's 6,200–6,900 either.

**What does hold:**
- The random number sequence is preserved. `predictive(rng, .5)` (`:927–938`) consumes `rng` in the same order as the old loop. The uniform prior uses a fresh `Random(seed+1)` (`:939`). So the 50,694 projection and its 46,304–52,149 interval, the packed donors, the imputed donors and the namespace draws are all unchanged.
- The `scale=100` sensitivity entry reproduces the archived 1,538 / 5,303 / 85.99 h. That's a useful built-in consistency check.

**Smaller points:**
- DESIGN and ROADMAP quote the verifier's uniform figure, 49,488 (45,337–51,881), not the script's. When the script's own figure is published it may differ slightly. Say which one is quoted.
- In `predictive`, the parameter name `prior` shadows the outer `prior` (the `prefix.json` list). It isn't a bug, but `for batch in prior` sits a few lines below.

## 3. Medium: f0f832f changes how 26605 and 13263 are cut, with no measurement and stale DESIGN text

**Where:** `crates/vlean-plan/src/cut.rs:366–395`, `:403`, `:433`, `:465`.

**Change A: the whole remaining region is now built only when it can fit.** Before f0f832f the loop called `materialize(admitted, &remaining)` (repack plus refcheck) on every iteration, even when `remaining` was above the row limit. Now it happens only when `remaining ≤ rows`, or in the failure path (`:466`). The value is the same (deterministic), and the final-piece `ensure!` on exports is unchanged. This is a pure cost saving and correct. The only waste is a duplicate materialize in the rare case where the remaining region is within rows but doesn't fit and no candidate fits.

**Change B: runners-up are tried only if no top candidate fits.**
- `shortlist` now holds only the top candidate at each of four scales. The second-ranked candidates go to `runners_up`.
- The loop `break`s after the first group that yields any `best` (`:458–460`). So the runners-up are measured only when none of the top four fits.
- Before, all eight were measured, and every one that left a fitting final admission was scored on combined padded cells (`final_cells`).

**Effects on selection and cost:**
- This path runs only for sources above 250k rows with more than 4,096 providers. 22756 has 204,256 rows and is unaffected. **26605 (439,733 rows) and 13263 (387,588 rows) qualify.**
- Per iteration, up to 4 fewer candidate measurements plus their residual measurements. Each of those can rebuild the whole consumer, so this is cheaper.
- But if a top candidate fits as a piece without leaving a fitting final admission (`final_cells = None`), a runner-up that *would* finish the cut is no longer considered. That can add a piece (+K, +Link, +Join) or more padded cells.
- No before/after measurement exists. `26605-cut-comparison.json` and the 7-piece / 268,937,064-cell result predate the change. So do the G6 cut outcomes in `results.md`: a3cf72f is at 09:50 and f0f832f at 09:53.

**Evidence and docs:**
- The verifier's "the cutter is deterministic: pieces … field-for-field identical to `unit-*.json`" (§B) was established at e5f66f1. It is unverified at HEAD for 26605 and 13263.
- No test receipt covers `vlean-plan` after f0f832f. `regression.txt` covers trace, refcheck, circuit and the join pins only. The `saved_init_piece_reassembly` assertions are lower bounds (≥145 pieces), so they wouldn't catch a selection change anyway.
- `DESIGN.md:6860–6868` still says it "tries the two largest exclusive subtrees" at each of four sizes, and that the pair with the fewest total cells is chosen. That no longer describes the code.
- **Recommendation:** re-cut 26605 and 13263 at HEAD and record pieces, cells and seconds against the archived cuts. Then update §10.23.

## 4. Low: `direct.rs` refinements (7e36d89, b9b1f11)

**Improved:**
- `lookup_port` (`:48–54`) picks the target port from an honest probe row before the negative is evaluated.
- `assert_lookup_rejects` now also requires every polynomial constraint to be zero on the negative row, and the failing set to equal exactly `[port]`. That fixes the "selected from the failure itself" part of g6-committed finding 5.
- `assert_equation_rejects` (`:132–151`) selects the equation from an independent probe: kind 17 for the open-hash tables, an ordinary second row for exports. Then it shows that exactly that equation is non-zero on the negative. This is not tautological.
- The Address and LevelsHash fixtures now use real digests (`hash::axiom(...).address`, `hash::level_list(&[])`).
- By my reading, without running anything: deleting D1 (`judgment.rs:18`) would now fail the kind-17 probe, because no equation would be non-zero. Deleting D2 (`:20`) would fail `lookup_port` in the new `judgment_boundary_open_expression_bound_reaches_the_range_table` (`direct.rs:262–285`). D4 is covered by `level_offsets_reach_the_range_table`. So verifier finding F2 is addressed by behavioural tests, not just the inventory fingerprint.

**Still open:**
- **The lookup deletion control is still tautological** (`direct.rs:73–75`). Once `failed_lookups == [port]` is asserted, removing interaction `port` must leave no failures. The evidence comes from the probe selection, not from this step. g5-dispositions ("Omitting that relation … removed its residual") overstates it.
- **The new bound test has no run receipt.** The focused circuit receipt in `regression.txt` is at 7e36d89, which predates b9b1f11. g6-dispositions item 6 reads as if the current tests are covered.
- **The unsealed-family-stage test** (`:287–332`) was renamed to `…has_a_missing_completion_lookup`, and the module doc was softened (`:1–3`). The body is unchanged: it still doesn't assert the exact set of unbalanced buses, which g6-committed finding 4 suggested. The new name and doc are accurate, and the disposition says the span premise also fails, so this is acceptable as disclosed.
- **Nit:** when the probe matches zero ports, `lookup_port` reports "ambiguous reference packet", which is misleading. It's also the message a D2 deletion would produce.

## 5. Low: other dispositions

- **c6e0971 (`audit_publications`, `:577–587`).** The `owners` mapping by `recorder.name` is correct. I checked the three `unit-*.json` names against the `verified-again.json` keys. However, `verified-again.json` was edited by hand: only the keys moved, and timings and logs are byte-identical, so the script was not re-run. N-d also named `proof-summary.json`, which is unchanged.
- **c6bb242 (`vlean-verify/src/export.rs:670`).** Writing directly to `std::io::stderr()` bypasses libtest's capture, so the skip is now visible. Test-only, correct. The test still passes without checking anything in fresh worktrees, as N-a said.
- **71ca6d2 (DESIGN and ROADMAP).** F3 (prior sensitivity), F4 ("conditional predictive interval"), F5 (padding cause) and F6 (the 50-unit sample and the 0.5% sensitivity) are carried over accurately from the verifier's report. 80d1c46 only prespecifies a second 50-unit sample; it hasn't been run.

## Summary table

| # | Severity | Commit | Location | Issue |
|---|---|---|---|---|
| 1 | High | 98e7e12 | `judgment-split-demo.py:951–958`, `:650` | Calibrated on actual trace size (1.33) but applied to summed inputs, where the measured ratio is 0.83. The forecast becomes pessimistic and F1's premise is undercut. |
| 2 | Medium | 98e7e12 | `:1040–1052`, `:1122`; `DESIGN.md:7066–7077` | `--count-strict --check` and `--calibrate-g4 --check` fail at HEAD. The default path silently recalibrates the archived G4 output. DESIGN is not updated. |
| 3 | Medium | f0f832f | `cut.rs:366–403`, `:458`; `DESIGN.md:6860–6868` | Runners-up are tried only if no top candidate fits. This changes cuts for 26605 and 13263, with no measurement or test receipt, and DESIGN is stale. The skipped whole-region rebuild is correct and saves cost. |
| 4 | Low | 7e36d89, b9b1f11 | `direct.rs:73–75`, `:262–285`, `:287` | The lookup deletion control is tautological. The new bound test has no receipt. The unsealed test is renamed only. |
| 5 | Low | c6e0971, 98e7e12 | `verified-again.json`; `demo.py:1011`, `:686`, `:927` | Hand-restructured receipt. The "stays exact" comment is inaccurate. A latent `ValueError`. `prior` shadowing. |
