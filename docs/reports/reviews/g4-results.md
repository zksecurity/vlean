# G4 recorded-results review (frozen `437297e`, base `c377fb6`)

**Verdict: G4's recorded results hold up, with required changes to provenance, deadline handling and reporting.** Every quantitative claim in §10.23 that I checked comes from the saved raw records. Nothing is called proved that was only replayed, fitted or projected. The 1,683 proved names, the 4,051 floor and the projection all reproduce independently.

Nothing found affects soundness or the proved count. Two findings (1 and 2) change how firm the evidence and the projection look and need edits before G4 closes. Four are low-severity gaps in reporting or checking. Two are nits. Residual statistical uncertainty and owner decisions are listed separately at the end.

Scope: I read ROADMAP G4, DESIGN §§10.19–10.23 (mainly 10.23), §14 question 19, the G4 design review and dispositions, and the G3 independent verification and dispositions. I read every file in `docs/reports/judgment-split/` and the raw scratch under `/root/vlean/target/g-run/g4`. I did no builds, no Cargo runs, no proofs and no edits to tracked files. The only command I ran from the repository was the pure-Python `--count-strict`, in the isolated worktree. Everything else was my own read-only Python in the scratchpad. My `__pycache__` was removed afterwards and `git status` is clean.

## Independently derived results

| Claim | My derivation | Result |
|---|---|---|
| `--count-strict` reproduces | Ran it in the worktree (Python 3.14.4, 6 s). `git status` and `git diff` afterwards were empty, so `count.json` and `evidence-index.ndjson.gz` are byte-identical. All 14 entries in `input_sha256` match the files on disk. | ✓ |
| Proof and manifest hashes | `final.proof` SHA-256: `f881858e…` (22756) and `b2cfbf60…` (shared). Raw `manifest.json`: `0f7d60f9…` and `9b027712…`. All equal the recorded values and the gunzipped archives. The small run gives `01765bb9…`. | ✓ |
| Strict verifier outcomes | `verify.log`, `verify-7-0.log` and `verify-8-0.log` all show `conditional:false`, `before_basis:empty` and the root equal to `after_root`. Axiom bounds are {propext} and {propext, Quot.sound}. The policies have `before: []` and target the right theorems. Times are 26.21, 25.48 and 25.67 s. | ✓ |
| Root name sets | Taken from the manifests directly: 37 and 1,674 entries, all names and addresses distinct. 28 names are shared and the union is **1,683**, covering 1,485 units. Every unit has all its members present (no partial blocks). | ✓ |
| Graph closure | Each manifest's unit set is exactly the closure of its targets on the syntactic graph plus replayed edges: 20 units for 22756, 1,478 for the shared plan. Neither has extra or missing units, both sets are closed and the batch order is topological. `outside_syntactic_closure` is empty for all 85 native records. | ✓ |
| **4,051** floor | Separate fixpoint that pairs each core with its address. Sources are the two plans, 17 prefix batches and 85 native fits. An import counts only if an accepted export has the same (address, core), and every syntactic or replayed dependency must be accepted. Result: 3,588 units, **4,051** names, of which 4,026 come from prefix ∪ plans and 25 from native fits. 56 local fits have unconfirmed prerequisites. No core occurs at more than one address (4,647 cores). | ✓ |
| Projection | Separate closure Monte Carlo with 2,000 draws and a different seed: median **50,738**, 95% **46,179–52,190**. Recorded: 50,694 and 46,304–52,149. The differences (44, 125 and 41 names) are within Monte Carlo error. All-untried-fail gives 40,794 and all-untried-fit 54,515. Recorder deadlines alone block 5,382, cut deadlines 213, and 131 are in both. | ✓ |
| Sampling frame | `choose_sample()` from the script at `5e3f519` (05:33, before the sample started at 05:35) reproduces `sampling.json` exactly. The current script also does. Strata: 2,705, 24, 1,127 and 157 units. | ✓ pre-registered |
| Measured-units table | Rebuilt from the raw records. Row by row (units / fit whole / split / recorder deadline / cut deadline): union 58/46/6/3/3; whole 12/12/0/0/0; large 12/0/9/3/0; short failure 12/4/1/7/0; long failure 8/4/0/4/0; targets 3/0/3/0/0. Totals 105/66/19/17/3. The deadline index lists and the remaining-row figures match. | ✓ |
| Proof table | Rebuilt from raw `run.log`, with topology checked against the nodes of both `plan.json` files. Results: 22756 2/2/2, 94.57/62.27/75.47 s, 7.30 GiB; 26605 7/7/8, 342.54/239.63/321.57 s, 8.12 GiB; 13263 3/3/4, 167.37/102.52/152.06 s, 8.12 GiB. Totals are 17 K, 17 L and 23 J; 3/3/5 for 22756. The largest worker is 8.78 GiB (K batch 1). Pipelines took 494.23 s and 2,993.29 s. 22756's K peaks are 7.60, 2.29 and 7.30 GiB; the piece workers used 2,345 and 7,470 MiB against predictions of 3,276 and 7,230. | ✓ |
| Cut costs | All columns of the whole → split table reproduce, along with the 0.77×, 2.25× and 1.53× ratios, the Poseidon2 cells, small-table padding (8,578, 62,657, 37,927), and the 26605 comparison (−222,508 cells, 0.08%). All pieces are within 250,000 rows and 79,953,920 cells. | ✓ |
| Prune fits | Planned items/path rows/cells: 3/5/564 (22756), 3/6/564 (26605) and 7/14/1,128 (13263). Main cells: 15,031,244 and 15,031,808. The median Rearrange is 27.43 s (24.53, 27.43, 27.89). | ✓ (see nit 7) |
| Cost model | 5,303 proofs, 62.05 proof hours and 85.99 h in total, recomputed from `count.json`. | ✓ arithmetic (but see finding 5) |
| PhaseA fixtures | useAxiom: 4 fresh K out of 5 K jobs, 5 L, 8 J and 2 `prune_fit`, with mixed imports in batches [2, 4] and bound {baseP, baseProof}. idProof verified from E with an empty bound. | ✓ |
| Importer table | 59,979 rows with 59,979 distinct names and 59,979 distinct addresses. | ✓ |

## Findings: defects requiring a fix

**1. (Medium) Four of the 240 s "recorder failures" had historical successful recordings longer than 240 s. The projection still treats them, and their stratum, as failures.**

The deadline was known in advance to be too short for these units:

| Unit | Prior successful recording | G4 outcome |
|---|---|---|
| 3564 | 1,460.7 s | timed out at 240.1 s |
| 7993 | 1,325.0 s | timed out at 240.1 s |
| 4321 | 320.3 s | timed out at 240.1 s |
| 3566 | 269.8 s | timed out at 240.1 s |

- All three recorder failures in the "large" stratum (3564, 3566, 4321) are in this group. That stratum's posterior uses 9/12 when those outcomes are really censored.
- If every other unit fits, these four alone block **5,183** of the 5,382 names attributed to recorder deadlines. 4321 alone blocks 3,673.
- In `count_strict` they get mask −1, so every draw treats them as failed.
- Sensitivity, 400 draws each with seed 7:
  - baseline: median 50,409, 95% 46,433–52,223;
  - the four counted as fits: 51,139 and 46,604–53,192;
  - additionally treating the large stratum as 12/12: 51,529 and 46,241–53,248.
- The floor is barely affected: in the all-untried-fail scenario, recovering them adds only 5 names.
- Design-review finding 7 asked for a deadline of max(240 s, 2 × prior wall) and for timeouts to be recorded as "untried at deadline D". Disposition 7 neither adopts nor declines the 2× rule.

Fix: in §10.23, next to the median and interval, say that the projection is conditional on the 240 s recorder and 120 s cut deadlines. State that four deadline units have recorded historical successes longer than 240 s, and either justify their failure label or retry them. 4321 and 3566 need about 540–640 s each.

**2. (Medium) The key-record "binding" was added after the measurements, so the count's provenance check cannot fail. The measuring binaries are not identified, and three sample groups ran from dirty checkouts.**

- Commit `01384cc` (07:26) added `expected_key_record_sha256` to the saved records: 0 → 102 sample units and 0 → 17 prefix records. The sample had finished at 06:59.
- `native()` and `publish_planned()` stamp the SHA-256 of the current `docs/reports/g3-keys.json` file. That is not a value the measuring binary reported. The `count_strict` check at `scripts/judgment-split-demo.py:640–642` therefore compares that file's hash with itself. Its error message ("missing matching key provenance") overstates what it checks.
- The nine sample groups carry eight different commit stamps. Groups 0, 12 and 24 were at `5e3f519` and `32fd46e` with dirty trees, and the target recordings were at `2285705` (dirty).
- No binary SHA-256 was recorded for any G4 binary. `inputs.json` has one only for the historical first pass.
- Five of the 25 native fits in the 4,051 floor come from dirty groups: 1529, 1579, 1712, 2493 and 5140.
- Mitigation: no commit in `c377fb6..HEAD` touches vlean-circuit, join, trace, refcheck, hash, cert, verify or link, so the committed K and refcheck code was identical throughout. The remaining risk is limited to uncommitted edits.

Fix:
- Reword the commit/disposition claim as "labelled with the current key record", not "bound".
- Record binary hashes (and the build commit) in each scope record from now on.
- Treat the final HEAD-binary re-verification of both `final.proof` files as the actual key binding.
- Optionally rerun `--native` on the five dirty-group units.

**3. (Low–medium) Several archived records were produced by a script that is not in the repository, and that script also edits the unit records.**

- `target/g-run/g4/summarize-verified.py` (07:43) generated `proof-summary.json`. It also wrote `publication_status: "strictly verified from empty"` and the key stamp into `unit-*.json` and the publication file.
- The original three-target command printed `22756 splits and fits K None`, so its status field was filled in afterwards. The underlying evidence is still in the raw `verify.log`, which I checked.
- No committed code produces `proof-topology`, `proof-summary`, `small-table-padding`, `hard-cut-costs`, `26605-cut-comparison`, `target-recording`, `initial-cut-deadlines` or `id-proof` (a grep of the driver returns 0 matches for each).
- G5 requires reproduction from saved inputs. I found no numerical error in these files.

Fix: commit the helper(s), for example as a driver mode, or document them as one-off derivations together with their inputs.

**4. (Low) §10.23 reports only 22756's K memory overshoot. The shared plan's overshoots, already in the publication record, are larger.**

The planner's `estimate_mib` is in `publication-26605-13263.json.gz` under `physical_batches`. Comparing it with the scope peaks:

| Batch | Estimate (MiB) | Scope peak (MiB) | Difference |
|---|---:|---:|---:|
| 0 | 7,579 | 8,365 | +786 |
| 8 | 7,596 | 8,211 | +615 |
| 14 | 7,335 | 7,945 | +610 |
| 13 | 2,754 | 3,313 | +559 |
| 4 | 7,897 | 8,267 | +370 |
| 7 | 7,907 | 8,211 | +305 |
| 22756, batch 0 | 9,443 | 7,782 | −1,661 |

- DESIGN gives only "+240 MiB".
- The planner admits a batch whenever its estimate is at most 10,240 MiB. A batch near that limit with batch 0's error would exceed the 10,240 MiB worker scope.
- No measured job exceeded 8,993 MiB, so there was no failure. The margin at the ceiling is simply unmeasured.

Fix: report the error range (−1,661 to +786 MiB) and say the margin at the ceiling is unmeasured. Disposition 9's rerun rule then applies.

**5. (Low) The planning-time model was not checked against the one at-scale plan, and DESIGN does not mention contention for these timings.**

- Applying the model to the 1,478-unit shared plan predicts about 536 s. This is a lower bound: it uses first-pass rows plus the piece rows and adds the measured 268.7 s of cut and glue. The measured time is 1,092 s.
- That plan ran 05:51:40–06:09:52. It overlapped the whole 22756 pipeline (05:57:49–06:06:03) and its verification (06:06).
- The target recordings started at load averages of 28/22/14 on 16 cores.
- §10.23 quotes 1,092 s, 494.23 s and the 22756 stage times without these caveats; the dispositions mention the overlap only in general terms. No load average was recorded for the 22756 plan, run or verification.

Fix: annotate those timings and state that the "about 86 h" planning allowance has an unvalidated, possibly about 2×, error.

**6. (Low) `count_strict` checks less than the text claims. The current numbers are unaffected; these are missing negative tests.**

- (a) Prefix import availability tests `tuple(c) in cores` without the address (line 669 and following). My address-paired check gives the same result, but a mutation that swaps an address would not be caught.
- (b) `successes` does not check the classification or the piece limits. The prune gate is vacuous: at most 396 path rows against 2^19.
- (c) Prefix batches are not asserted to be single pieces within the limits. In fact all 17 are, with at most 72,451,788 cells and 171,860 rows.
- (d) Prefix exports are compared only by address against the S3 manifest, never against the pinned importer. The 1,372 prefix units that are also in the verified plans are cross-checked through `interfaces`. The 2,078 prefix-only units (2,343 names) have no current comparison of the info and axiom parts of their cores. DESIGN's wording ("address matches") is accurate.
- (e) `--count-strict` overwrites the archived `count.json` and evidence index instead of checking them.

Fix:
- Compare prefix export cores with the importer's cores.
- Add asserts for (a)–(c).
- Add negative tests: a mutated core or address in a copy of `prefix.json` or `sample.json.gz` must make the count fail.
- Add a `--check` mode for G5.

**7. (Nit) "Items" in the Rearrange wording.** §10.23 says the Rearranges used 3, 3 and 7 items. The worker `prune_fit` records show `retained_items` 2, 2 and 4. Say "planned postorder items" or give both numbers.

**8. (Nit) Reproduction details.**
- `predictions[500]` of 1,000 is the upper median, and `clustered[250]` of 500 likewise.
- Byte identity holds only on Python 3.14.4, as recorded.
- Cost donors for the nine packed-only units are drawn from all successes, including 7-piece splits. This inflates the repacked-scenario cost.

## Residual statistical uncertainty

These are not defects.

- The interval rests on several conditions: first-pass successes fit, the syntactic graph plus measured edges is complete, outcomes are independent Bernoulli draws within each stratum under a Jeffreys prior, and the deadlines hold (finding 1).
- The namespace variant reuses posteriors fitted under independence, so effective sample sizes are overstated.
- Monte Carlo error on the endpoints is about ±150 names.
- The "whole" stratum (2,693 unsampled units, 12/12 observed) drives the lower tail.
- The floor's "fit" means refcheck replay, witness trace generation and padded sizing. There is no AIR debugger run and no K proof for the 2,368 names in the floor that were not proved. They are labelled correctly.

## Owner decisions

- **Re-record the "whole" stratum exhaustively?** The design review estimated 1.5–2 h; disposition 2 declined it. This would remove most of the interval width.
- **Retry the deadline units?**
  - The three cut deadlines (7302, 18394, 24423) at the 360 s target deadline would settle 213 names; 26605 needed 181.88 s.
  - The four prior-success recorder deadlines at 2 × prior wall would settle up to 5,183 names.
  - ROADMAP's "choose further retries by how many dependents they unblock" was carried out only as 18394's second screen.
- **The literal three-target command:** `--indices 22756,26605,13263 --strict` has not been rerun at HEAD. The recorded 26605/13263 success came from a two-index run with `--recording` reuse and `--resume`. The final reruns are the primary worker's. For 22756 the shortlist does not apply (204,256 rows is under the 250,000 budget), so `fa982a5` should not change its cut.
- **T2 coverage:** it is exercised only through the demo driver, not by any committed test, even an ignored one.

## Dispositions

**G3 independent review:** all addressed.
- T1: `cut.rs:549–700` asserts all five boundary kinds, at least 4 pieces at 726 rows, at least 145 pieces (which implies a case with three or more), at least 11 open cases and at least 12 polymorphic cases.
- T2: run via `--small` (the alternative the review accepted).
- N1: recorded in the behaviour table.
- N2: `export.rs:660–666`.
- N3: DESIGN line 6585.
- N4: `planning-300.json`.
- W1: row 98 now says "awaiting owner acknowledgment".
- W2: the dispositions now also compare §7.3 with 3c49b83.

**G4 design review:**
- Fully met: 1, 2 (pre-registered via `5e3f519`), 3, 4, 5 (86,911,386 cells is above 79,953,920) and 11.
- Partly met: 6 (finding 2), 7 (finding 1), 9 (finding 4) and 10 (finding 5).
