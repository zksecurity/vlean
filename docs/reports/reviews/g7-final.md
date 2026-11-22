# Final independent G7 review: f543221..adccc81 (`review-g7-gate`)

## Scope and method

This review is read-only and covers base `f543221` through committed head `adccc81`. I compared the recorder diff (`crates/vlean-trace/src/emission/*`, `tc.rs`, `expr.rs`) line by line with `third_party/lean4-kernel/kernel/type_checker.cpp`, specifically `whnf_core` (464–535), `reduce_recursor` (389–402), `reduce_nat` (668–700), `whnf` (702–740), `try_unfold_proj_app`, `lazy_delta_reduction_step` (946–1015), `is_def_eq_offset`, `lazy_delta_reduction`, `lazy_delta_proj_reduction` (1039–1100), `is_def_eq_core` (1128–1203) and `inductive.h:89–97`.

I also read:
- the replay boundary in `crates/vlean-coverage/src/main.rs`;
- `census_cost.rs`;
- `scripts/coverage.py`, `count_census` in `scripts/judgment-split-demo.py`, `analyze-g7.py`, `rerun.py`, `test-row-counts.py` and `time-largest.py`;
- `report.md`, every file under `g7/`, the three G7 review files, the DESIGN.md and ROADMAP.md diffs, and the logs in `/root/vlean/target/g7`.

I recomputed the following from `g7/units.ndjson.gz`, `summary.json`, `count.json` and `largest-layouts.ndjson.gz` with small scripts in the scratchpad, and they all reproduced exactly:

- Unit, local-name and closure-name counts: 58,546 units, 59,978 local names, 59,977 closure names.
- Extremes: maximum 4411 at 1,885,335 rows and 485,083,524 cells, which gives 53,513 MiB (52.26 GiB, 56.11 GB). Largest stacked width 29, tallest table 2^20 rows, 170,898,800 lifted interactions, no ceiling failures.
- All five distribution percentiles for rows, cells and rows per call.
- Local thresholds 5,298, 13,459 and 53,513 MiB. Closed thresholds 53,513 MiB at all three quantiles. 3,284 names sit at the top threshold.
- The 30 GB table: 58,539 units, 59,971 local names, 56,421 closed names, and the seven units above 30 GB.
- Rows per call: 19,642 recordings in the 4–8 band, 784 units at or above 100,000 rows (median 4.38, 651 in band), log correlation 0.979.
- Paired totals 611,290,833 → 400,241,550 with 16,017 smaller, 40,409 equal and 2,013 larger, and 409,875,699 rows in total.
- 22756 rule shares (84% instantiation) and the 6476 counts.
- RAM calibration figures 14,206.5 MiB measured against 15,634.7 MiB predicted, a difference of 1,428.2 MiB.
- Proof counts K + L + binary + unary = 4,531, 155 and 143.
- Run peaks 14.88 GiB and 12.59 GiB. The sizing phase finished at 02:29:24, 1 h 51 min 35 s after the original start.
- Native timings exist for all 32 ranked units, each a median of seven runs.

The worker binary hash `135419…` matches the file in `target/g7/bin`. The suite log `verified-suite.log` was written at 01:02 from the b4f87b8 source and shows 362 passed, 1 ignored. The standalone pin run in `target/g7/standalone-pins`, using the b4f87b8 binary, matched all six pinned rows.

## Verdict

I found no correctness defect in the recorder changes. Every new emission path still ends in an existing catalogue rule that replay checks. The replay boundary is sound for this census. Every headline measurement reproduces from the archived ledger.

The gate is not yet closable for process reasons, not measurement reasons:
- This final review still needs to be archived with dispositions.
- The design review's regression-test plan was never disposed of.
- Kernel-order exceptions that both reviewers marked as the owner's decision are recorded under a coordinator decision row.
- The ROADMAP follow-ups are stale.

## Recorder against the vendored kernel (checked and consistent)

- **Reduction modes** (`emission/mod.rs` `Reduction`, `typing.rs:403–556`):
  - `From<bool>` maps false to `whnf_core(false,true)` and true to `whnf`. `FULL_PROJ` is `whnf_core(false,false)`.
  - Projection subjects use the mode when `cheap_proj` is set and `Whnf` otherwise, matching kernel `reduce_proj`.
  - Iota majors use the mode when `cheap_rec` is set and `Whnf` otherwise, including the string major. This matches `reduce_recursor:396` and `inductive.h:91–95`.
  - Quotient majors always use `Whnf` (`iota.rs:201–208`), matching `reduce_recursor:391`.
  - The memo and stuck-cache keys carry the mode (`typing.rs:376–394`, `tc.rs:215–224`).
- **Whnf path** (`typing.rs:410–432`): it runs `FULL_PROJ`, then `reduce_nat_value` without an fvar gate, then one head delta, and repeats. This matches `whnf:723–738`, whose `reduce_nat` has no `has_fvar` gate. The deleted projection-head unfold (old `typing.rs`) was the 3679 blow-up.
- **Constant-headed spine** (`typing.rs:461–472`): the full spine goes to iota, matching `whnf_core:506–531`, where `whnf_core` of a `Const` head is the identity. Quotients deviate on purpose; see finding 2.
- **`is_def_eq_core` order** (`equality.rs`):
  - quick sort and binder checks, then literal universe congruence (a documented deviation), then Bool reflection at `:182`;
  - cheap core reduction, then proof irrelevance;
  - offset: successor against successor at `:220–227`, literal against constructor with the zero/successor mismatch refusal at `:233`;
  - string literal (a documented deviation), then closed `reduce_nat` with the kernel's fvar/eager gate at `:274` (`tc.rs:1894`);
  - the regular equal-head arguments-first decision through the port's failure cache at `:293` (`tc.rs:1778`), which matches `lazy_delta_reduction_step:994–1007`;
  - the one-sided projection-application preference at `:302`, which matches `try_unfold_proj_app` with `whnf_core(e,false,false)`;
  - the delta step by hints, then projection against projection through the port's lazy step at `:344` (`tc.rs:1927`);
  - full-projection core reduction, then application congruence (heads once, arguments left to right, arity checked) at `:704`, matching `is_def_eq_app`;
  - finally eta, structure eta in both directions, and unit-like.
- **Removing `try_nat_operation` from `delta_step_uncached`** is covered by the two new gated call sites.
- **Replay boundary** (`vlean-coverage/src/main.rs:283–300`): it compares the export root, compares the ordered exports field by field against all three importer core fields, and requires every import's (address, info, axioms) triple to be an Init core. Imports are checked by set membership, not bound to a particular provider. `analyze-g7.py:103` asserts after the fact that every dependency index is earlier than its dependant, so closure acyclicity is checked.

## Findings

### 1. Medium (test coverage): the G7 recorder changes have no Rust regression tests

- **Where:** `git diff --stat f543221..HEAD -- 'crates/*/tests'` is empty. The design review's "Regression cases" section (`docs/reports/reviews/g7-design.md:95–104`) proposes seven synthetic unit tests: the anomaly shape, F1, F2, F3 (two cases), F4, refusal parity, and the mode hook with `cheap_proj = false`. `g7-dispositions.md` never mentions them.
- **What protects G7 today:** only `docs/reports/init-row-census/test-row-counts.py`. It needs the 93b61a… Init export, systemd scopes and minutes of wall time, and it is not part of `cargo test`.
- **Failure scenario:** a later change brings back full projection reduction in `Whnf`, or drops the one-sided `try_unfold_proj_app` preference. All 362 cargo tests still pass, because they are the same tests as before G7. The 20–700× inflation returns unnoticed until someone reruns the Python pins or a census.

### 2. Medium (decision log): kernel-order exceptions marked as the owner's call are recorded under a coordinator row

- **Where:** `DESIGN.md:9740` (row 102) says "follow the kernel's order", decided by the Coordinator. §11.3 (`DESIGN.md:7487–7511`) then records several deviations from that order:
  - the explicit string literal against `String.ofList` tried before delta;
  - saturated quotient witnesses carrying surplus arguments through red-app;
  - literal universe congruence before delta;
  - Bool reflection tried in both orientations (only the dispositions mention this one, at F7).
- **Why it matters:** `g7-pre-census.md:64` says "either document both as deliberate deviations in §11.3 and the decision log … This is the owner's call". `g7-design.md:111–112` asks the owner to confirm the level-congruence deviation. Disposition 7 records them "under decision 102". Row 102 neither lists these exceptions nor shows owner confirmation.
- **Fix:** ask the owner, then add a decision row that lists each exception, or revise row 102 to include them.

### 3. Medium-low (reporting semantics): 92% of the paired "before" baseline is reused first-pass rows, not first-census recordings

- **Where:** `DESIGN.md:7282` says "On units with recordings in both censuses, rule rows declined from 611,290,833 to 400,241,550". `report.md:347` makes the same claim. The baseline is `docs/reports/init-row-census/units.ndjson.gz`, read by `analyze-g7.py:84`.
- **What the baseline contains:** 53,876 of the 58,439 paired baselines have `rows_source = "reused first pass"`. Only 4,563 were recorded at 8ebaed1. The largest-increase example (6476, 631 → 9,031) is a reused row.
- **How the two subsets behave:**

  | Baseline source | Units | Before rows | G7 rows | Change |
  |---|---:|---:|---:|---:|
  | Reused first pass | 53,876 | 118,876,765 | 106,777,327 | −10.2% |
  | Measured at 8ebaed1 | 4,563 | 492,414,068 | 293,464,223 | −40.4% |

- The first census validated reuse on 698 re-recordings with zero mismatches (`report.md:532–533`), so the substitution is defensible. It is not disclosed in either paired-population sentence, and the 34.5% headline blends two very different populations.

### 4. Low-medium (forecast semantics): the RAM formula's safety margin comes almost entirely from its intercept

- **Where:** `DESIGN.md:7271`, the `report.md` thresholds, and `count.json` `decimal_192gb_cost.maximum_estimated_mib = 183105`.
- **The calibration points:** the two measured proofs (3679 at 30.2M cells and 3601 MiB, 3949 at 130.5M cells and 14,206.5 MiB) imply a marginal cost of 110.9 B/cell, against the formula's 112.
- **What that means at scale:**
  - Extending that line to 4411 gives 51,721 MiB against the formula's 53,513 MiB, a 3.4% margin. 4411 is 3.7× beyond the largest proof.
  - At the 1.70-billion-cell batch of the 192 GB scenario the margin is 1.7%.
  - The 192 GB scenario fills batches to exactly the limit, 183,105 of 183,105 MiB, with no reserve.
- **Consequence:** any superlinear memory term at larger heights (4411's tallest table is 2^20 rows) would remove the margin. The "192 GB is enough for every single unit" answer has 3.4× headroom and is robust. The 53,513 MiB threshold and the RAM-filled batch plan are not shown to be upper bounds.
- **Fix:** state this in the report, or model a reserve.

### 5. Low (missing evidence and provenance)

1. **Sizing-phase memory was never measured.** The gate requires 20 GB. Only the recording peaks are archived (15.98 GB and 13.52 GB, `run.json`). The sizing phase is evidenced only by its scope limits (≤ 18,432 MiB, which is 19.33 GB, in `rerun.py`). No measured `memory.peak` was archived for the trace-sizing scopes.
2. **`run.json` commit fields name the driver checkout, not the recorder.** `recording_passes.*.commit` records a28cfa8 and a836c27, the driver's HEADs. The recorder identity rests on the binary's name and its SHA-256 in `verification.json`, and on `target/g7/binary-identities.json`, which is not committed. I confirmed that b4f87b8..a836c27 differs only by `cargo fmt` (4648b62). The report should say this explicitly.
3. **The standalone pin run is not archived in the repo.** Its output (b4f87b8 binary, six pins matched, summary `dirty: true` at 7af4a13) is only in `target/g7/standalone-pins`. The census ledger corroborates the same rows.
4. **`completion_utc_from_remaining_file` is a file mtime** (`analyze-g7.py:309`). That is weak timing evidence for the three-hour condition, even though the margin is large (1 h 51 min of 3 h).

### 6. Low (stale gate bookkeeping)

- **Where:** `ROADMAP.md:416–417` still lists "Measure the remaining 3,920 untried capped units", which G7 superseded because all units except 48690 are now recorded, and "the cutter's memory use on 3679", which now fits whole in one K proof.
- **Missing follow-ups:**
  - the 48690 emission memory limit;
  - DESIGN §14 item 25, the multi-binder rule proposal;
  - the regression tests from finding 1.
- G7 has no completion paragraph yet, which is expected before closure.

### 7. Low (incomplete disposition): the design review's population-wide invariant checks

- **Where:** `g7-design.md:107–109`.
- **The unfold-subset check:** that the constants in red-delta rows are a subset of the port's unfolded constants. It was done for three units only (`projection-check.json`). The ledger keeps per-rule counts, not constant names, so the archived data cannot extend it to the population.
- **The iota bound:** "red-iota ≤ k × port iota" is not reported.
- **The outlier flag:** "flag rows per step above about 20" applies to 69 units. They are covered only by the general outside-the-4–8-band explanation.
- **Fix:** each of these should get a disposition, even if the disposition is "deferred".

### 8. Low (unchecked model assumption): key ceilings for packed batches

- **Where:** `report.md:418` says "The model assumes packed layouts also satisfy the keys' height and interaction bounds." No check is coded in `judgment-split-demo.py`.
- **My computation:** across the ranked layouts, the tallest table holds at most 0.00247 rows per cell. That is about 4.5M rows at 1.82 billion cells, padded to 2^23, against the 2^24 limit. The largest interactions-to-cells ratio across all 58,546 units is 0.61, which gives at most 1.11 billion against the bound of 2,013,265,921.
- **Conclusion:** the assumption holds with about 1.8× margin. An assert or a sentence would make that explicit.

### 9. Nit (calibration provenance)

- **Where:** `report.md` "G7 unsplit K calibration", and `proofs.json` for 3949.
- **What it shows:** the 130.46M-cell calibration used the first-census (8ebaed1) certificate. G7's own certificate for 3949 has 280,308 rows and 67.7M cells. This is disclosed and it satisfies the gate.
- **Option:** G7 certificates already in range exist (42372 at 140.2M cells, 17750 at 135.7M) if a calibration from the same recorder is wanted.

### 10. Nit (ambiguous field): `verification.json` `same_as_original_k_sample`

The field is `false` for 210, 2715 and 22756. Yet `report.md` states that the 22756 before and after certificates are byte-identical (e3b66eb…). The field evidently means "is one of the original seven, unchanged". Rename it or use `null` for units outside the original sample.

### 11. Nit (code): `application_congruence` can return rank 0 without emitting a row

- **Where:** `crates/vlean-trace/src/emission/equality.rs:704–737`.
- If every prefix is identical, the function returns `Ok(0)`, a real row index, without pushing a row. This is unreachable today because the quick check handles `a == b` first.
- A `debug_assert!(a != b)` or an `unsupported` return would remove the latent hazard of a bogus premise rank.

### 12. Nit (documentation): Bool reflection deviates in two ways that §11.3 omits

- **Where:** `equality.rs:182–201`, against kernel `is_def_eq_core:1138–1142`.
- The kernel tries reflection only when `s` is `Bool.true`, and only at the top of `is_def_eq_core`.
- Emission tries both orientations and re-tries at every `reduced_equality` re-entry. The cost is bounded by the oracle's whnf cache, and the result is sound.
- `DESIGN.md:7488` ("tries the closed Bool reflection shortcut") should mention both orientations, as disposition F7 already does.

## Remaining G7 gate conditions

| Condition | Status |
|---|---|
| Audit against the kernel; recorder-only corrections | Met (see above). Keys are byte-identical (`keys.json`). |
| Pin 3679, 4055 and a formerly memory-exhausting unit | Met through `test-row-counts.py` (3657, 3679, 4055, plus 210, 2715, 22756) and the archived run in target. There are no cargo tests (finding 1). |
| Explain outliers with port counters and native timings | Met. |
| Replay every certificate and match all three core fields | Met: 58,546 of 58,546 `matched importer cores`. |
| Recorder, replay and K suites | Met: 362 passed, 1 ignored (`verified-suite.log`, b4f87b8 source). |
| K constraints on the requested sample | Met: 10 units, and the SHA-256 digests match the final census. |
| Unsplit 3679 within 10,240 MiB and 15 min | Met: 32.66 s, 3.52 GiB RSS. |
| Eight key files byte for byte; three G4 proofs retained | Met. |
| Two-pass census within 3 h and 20 GB | Met for recording (measured). Sizing is bounded by its limit only (finding 5.1). |
| Exact remaining indices | Met: none remained; 48690 is a memory failure, not a timeout. |
| One unsplit proof of 120–150M cells under 20 GiB | Met: 3949, 14.2 GiB, but with a first-census certificate (finding 9). |
| Before/after distributions, top-30 native timings, ceilings, RAM thresholds, blockers | Met. The baseline needs a disclosure (finding 3). |
| Calibrated strict counts and cost models including 192 GB | Met. Extrapolation caveats are partly disclosed (findings 4 and 8). |
| Design and audit recorded; both reviews archived; every finding disposed of | **Open.** Findings 1, 2 and 7 are not disposed of, and this review still needs archiving with dispositions. |
| ROADMAP completion | **Open** (finding 6). |
